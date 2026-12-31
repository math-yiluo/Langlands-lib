import Langlands.Representation.CuspidalInduction.CoverCuspidal
import Langlands.GroupScheme.Rational.LeviSubgroup
import Langlands.Covering.KaplanSzpruch.LocalSplittings

/-! Actual parabolics and radicals, in the same point groups in the
ordinary and genuine assertions. Properness is tested on schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Covering.KaplanSzpruch
open Cover
universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

def ProperPair (G : GroupScheme (Spec (CommRingCat.of F)))
    (P U : Subgroup (rationalPoints G)) : Prop :=
  ∃ (Q N : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ G) (n : N ⟶ Q),
    IsParabolicSubgroup p ∧ ¬ IsIso p ∧ LeviSubgroup.IsGeometricUnipotentRadical n ∧
    P = (rationalPoints.map p).range ∧ U = (rationalPoints.map (n ≫ p)).range

theorem ProperPair.ks {P U : Subgroup (rationalPoints G)} (h : ProperPair G P U) :
    IsParabolicPair (G := G) P U := by
  obtain ⟨Q,N,p,n,hp,_,hn,rfl,rfl⟩ := h
  exact ⟨Q,N,p,n,hp,hn.1,rfl,rfl⟩

variable {κ V E : Type*} [Field κ] [AddCommGroup V] [Module κ V]
    [Group E] [TopologicalSpace E] {q : E →* rationalPoints G}

theorem downstairs_tests (π : Representation κ (rationalPoints G) V) :
    Vanishes π (radicals (ProperPair G)) ↔
      ∀ (Q N : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ G) (n : N ⟶ Q),
        IsParabolicSubgroup p → ¬ IsIso p → LeviSubgroup.IsGeometricUnipotentRadical n →
          Subsingleton (Jacquet.Coinvariants π (rationalPoints.map (n ≫ p)).range) := by
  constructor
  · exact fun h Q N p n hp ne hn =>
      h _ ⟨_,Q,N,p,n,hp,ne,hn,rfl,rfl⟩
  rintro h _ ⟨_,Q,N,p,n,hp,ne,hn,_,rfl⟩
  exact h Q N p n hp ne hn

variable [TopologicalSpace (rationalPoints G)]

/-- The test includes an actual equivariant lift for every proper
parabolic. The chosen homomorphism is uniquely specified before testing
the quotient, even when the kernel order vanishes in F. -/
def LiftedTests (q : E →* rationalPoints G) (π : Representation κ E V) : Prop :=
  ∀ (Q N : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ G) (n : N ⟶ Q),
    IsParabolicSubgroup p → ¬ IsIso p → LeviSubgroup.IsGeometricUnipotentRadical n →
    let U := (rationalPoints.map (n ≫ p)).range
    let P := (rationalPoints.map p).range
    ∃ s : U →* E, IsEquivariantLift q P U s ∧
      (∀ t : U →* E, IsEquivariantLift q P U t → t = s) ∧
      Subsingleton (Jacquet.Coinvariants π s.range)

theorem upstairs_tests
    (can : ∀ P U, ProperPair G P U → ∃! s : U →* E, EquivariantLift q P U s)
    (π : Representation κ E V) :
    Vanishes π (canonicalRadicals (ProperPair G) q) ↔ LiftedTests q π := by
  constructor
  · intro h Q N p n hp ne hn
    obtain ⟨s,hs,uniq⟩ := can _ _ ⟨Q,N,p,n,hp,ne,hn,rfl,rfl⟩
    exact ⟨s,hs,uniq,h _ ⟨_,_,⟨Q,N,p,n,hp,ne,hn,rfl,rfl⟩,s,hs,rfl⟩⟩
  rintro h _ ⟨_,_,⟨Q,N,p,n,hp,ne,hn,rfl,rfl⟩,s,hs,rfl⟩
  obtain ⟨t,_,uniq,van⟩ := h Q N p n hp ne hn
  rw [uniq s hs]
  exact van

end CuspidalInduction
