import Langlands.Endoscopy.Classification.LocalPrincipalNormIncidence
import Langlands.Endoscopy.SimultaneousTransfer.LeviChamberProof

/-! # From the pinned norm comparison to rational incidence -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u g r v

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    (L : LeviCoordinates α β) (C : Set (rationalPoints (geometricGroup M)))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType M.X.hom] in
private theorem enters_conj_iff {p q : rationalPoints (geometricGroup G)}
    (h : (rationalTwist (geometricTwist α)).IsConjugate ⊤ p q) :
    L.enters C p ↔ L.enters C q := by
  obtain ⟨x, _, rfl⟩ := h
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨x⁻¹ * y, ?_⟩
    rw [← TwistedSpace.conj_mul, mul_inv_cancel_left]
    exact hy
  · rintro ⟨y, hy⟩
    refine ⟨x * y, ?_⟩
    rw [TwistedSpace.conj_mul]
    exact hy

private theorem hits_iff_enters [CharZero F] (hC : L.GeometricChamber C)
    {A : LocalGroup.{g}} {θ : MulAut A.X} (e : OrbitModel A θ α) (x : Orbit A θ) :
    x.Intersects (e.e ⁻¹' (L.chart.j '' LeviCoordinates.rationalPart C)) ↔
      L.enters C (baseChangeBasePoint (toAlgebraicClosure F) G (e.e x.point)) := by
  refine Iff.trans ?_ ((leviChamber L C hC).1 (e.e x.point))
  simp only [Orbit.Intersects, Set.mem_preimage, e.action]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨e.e t, ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, rfl⟩ := e.e.surjective t
    exact ⟨u, ht⟩
end

theorem normIncidence : NormIncidenceStatement.{u,g,r,v} := by
  intro F _ _ _ _ _ I G H M _ _ _ _ _ _ _ _ α β U _ _ N P Q S T A B θ R e f δ
    hR hS hT hsep hnorm
  obtain ⟨hδ, hs, ht⟩ := hR
  let d := baseChangeBasePoint (toAlgebraicClosure F) H δ
  let E := fun i => (Q i).enters (T i) d
  have source : ∀ x ∈ R.source,
      x.Intersects (e.e ⁻¹' (P.chart.j '' LeviCoordinates.rationalPart S)) ↔ ∃ i, E i := by
    intro x hx
    obtain ⟨t, a, b, ha, hb⟩ := hs x hx
    have hq : (rationalTwist (geometricTwist (Iso.refl H))).IsConjugate ⊤
        (N.chart.targetT (N.chart.ξPoints t) * N.chart.e') d := ⟨b, trivial, hb⟩
    refine (hits_iff_enters P S hS e x).trans ?_
    refine (enters_conj_iff P S ⟨a, trivial, ha⟩).symm.trans ?_
    refine (hnorm t δ hδ hq).trans ?_
    exact exists_congr fun i => enters_conj_iff (Q i) (T i) hq
  have target : ∀ i, ∀ y ∈ R.target,
      y.Intersects (f.e ⁻¹' ((Q i).chart.j '' LeviCoordinates.rationalPart (T i))) ↔ E i := by
    intro i y hy
    exact (hits_iff_enters (Q i) (T i) (hT i) f y).trans
      (enters_conj_iff (Q i) (T i) (ht y hy)).symm
  by_cases h : ∃ i, E i
  · obtain ⟨j, hj⟩ := h
    refine ⟨some j, fun x hx => (source x hx).trans ?_, fun i y hy => (target i y hy).trans ?_⟩
    · exact iff_of_true ⟨j, hj⟩ (Option.some_ne_none j)
    · exact ⟨fun hi => congrArg some (hsep j i d hj hi), fun he => (Option.some.inj he) ▸ hj⟩
  · refine ⟨none, fun x hx => (source x hx).trans ?_, fun i y hy => (target i y hy).trans ?_⟩
    · exact iff_of_false h (fun hn => hn rfl)
    · exact iff_of_false (fun hi => h ⟨i, hi⟩) (Ne.symm (Option.some_ne_none i))

end Langlands.Endoscopy.Classification.PrincipalCuts
