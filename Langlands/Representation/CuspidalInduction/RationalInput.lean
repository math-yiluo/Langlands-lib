import Langlands.Representation.CuspidalInduction.UnionRealization
import Langlands.Representation.CuspidalInduction.KSAdapter
import Langlands.Representation.CuspidalInduction.OrdinaryCarriers

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Cover
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe k u v t w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [TopologicalSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E] {q : E →* rationalPoints G}

/-- Vanishing on every actual proper rational parabolic. -/
def Cuspidal (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (A : SmoothRep κ (rationalPoints G)) : Prop :=
  A.IsIrreducible ∧
  ∀ (Q N : GroupScheme (Spec (CommRingCat.of F))) (i : Q ⟶ G) (n : N ⟶ Q),
    IsParabolicSubgroup i → ¬ IsIso i → LeviSubgroup.IsGeometricUnipotentRadical n →
      Subsingleton (Jacquet.Coinvariants A.representation (rationalPoints.map (n ≫ i)).range)

theorem cuspidal_iff (A : SmoothRep κ (rationalPoints G)) :
    Cuspidal G A ↔ CuspidalInput (ProperPair G) A :=
  and_congr_right fun _ => (downstairs_tests A.representation).symm

/-- This property is proved before introducing the representation.
It applies also to the parabolic equal to the group. -/
def Canonical (q : E →* rationalPoints G) : Prop :=
  ∀ P U, IsParabolicPair (G := G) P U → HasCanonicalLift q P U

namespace Canonical
variable (C : Canonical q)

def lift {P U : Subgroup (rationalPoints G)} (h : IsParabolicPair (G := G) P U) : U →* E :=
  (C P U h).1.exists.choose

theorem spec {P U : Subgroup (rationalPoints G)} (h : IsParabolicPair (G := G) P U) :
    IsEquivariantLift q P U (C.lift h) := (C P U h).1.exists.choose_spec

theorem unique {P U : Subgroup (rationalPoints G)} {s : U →* E}
    (h : IsParabolicPair (G := G) P U) (hs : IsEquivariantLift q P U s) :
    s = C.lift h := (C P U h).1.unique hs (C.spec h)

def ZeroJacquet (C : Canonical q) (A : SmoothRep κ E) : Prop :=
  ∀ (Q N : GroupScheme (Spec (CommRingCat.of F))) (i : Q ⟶ G) (n : N ⟶ Q)
    (hp : IsParabolicSubgroup i), ¬ IsIso i →
    ∀ hn : LeviSubgroup.IsGeometricUnipotentRadical n,
      Subsingleton (Jacquet.Coinvariants A.representation
        (C.lift (P := (rationalPoints.map i).range) (U := (rationalPoints.map (n ≫ i)).range)
          ⟨Q,N,i,n,hp,hn.1,rfl,rfl⟩).range)

theorem zero_iff (A : SmoothRep κ E) :
    C.ZeroJacquet A ↔ Vanishes A.representation (canonicalRadicals (ProperPair G) q) := by
  constructor
  · rintro van _ ⟨P,U,⟨Q,N,i,n,hp,ne,hn,rfl,rfl⟩,s,hs,rfl⟩
    rw [C.unique ⟨Q,N,i,n,hp,hn.1,rfl,rfl⟩ hs]
    exact van Q N i n hp ne hn
  intro van Q N i n hp ne hn
  have h : ProperPair G (rationalPoints.map i).range (rationalPoints.map (n ≫ i)).range :=
    ⟨Q,N,i,n,hp,ne,hn,rfl,rfl⟩
  exact van _ ⟨_,_,h,_,C.spec h.ks,rfl⟩

def GenuineInput {Cyc : Subgroup κˣ} (C : Canonical q) (e : q.ker ≃* Cyc) (A : SmoothRep κ E) : Prop :=
  A.IsIrreducible ∧
    (∀ ζ : Cyc, ∀ v : A, A.representation (e.symm ζ).val v = (ζ.val : κ) • v) ∧
    C.ZeroJacquet A

theorem genuine_input_iff {Cyc : Subgroup κˣ} (e : q.ker ≃* Cyc) (A : SmoothRep κ E) :
    C.GenuineInput e A ↔ GenuineCuspidal (ProperPair G) (character e) A :=
  and_congr_right fun _ => and_congr (genuine_iff e A.representation).symm (C.zero_iff A)

end Canonical

end CuspidalInduction
