import Langlands.Endoscopy.MW.MatrixDescent
import Langlands.Endoscopy.MW.MatrixOuterProof
import Langlands.Endoscopy.MW.QuasiSplitDualProof
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.FiniteSection
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixGroup
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction

/-! # Descent of the pinned action of a matrix extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.MW
open Generic Parameter

private theorem pinnedDescent {F : Type} [Field F] [CharZero F]
    {W : Type} [Group W] [TopologicalSpace W] (ρ : W →ₜ* Gal(AlgebraicClosure F/F))
    (hρ : FiniteWeilDescent ρ) (L : MatrixLGroup W) (s : W →* ComplexGL L.n)
    (hc : Continuous s) (hs : ∀ w, (s w, w) ∈ L.group)
    {A : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom A.X.hom]
    (p : SplitPinning A) (R : MatrixRepresentation A (Fin L.n)) (hR : IsClosedSubgroup R)
    (hr : R.rationalMatrix.range = L.dual) : PinnedMatrixDescent ρ L p R := by
  obtain ⟨π, hfin, ho, hk, hp⟩ := matrixOuter p R hR
  let N := Subgroup.normalizer (R.rationalMatrix.range : Set (ComplexGL L.n))
  have hn {g : ComplexGL L.n} {w : W} (hg : (g, w) ∈ L.group) : g ∈ N := by
    unfold N
    rw [hr]
    exact mem_normalizer_dual hg
  let u : W →* N := s.codRestrict _ (fun w => hn (hs w))
  have hu : Continuous u := hc.subtype_mk _
  have hf : Finite (π.comp u).range := by
    apply Set.finite_coe_iff.mpr
    refine (Set.finite_coe_iff.mp hfin).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨u w, rfl⟩
  obtain ⟨K, t, ht⟩ := hρ (π.comp u) hf (ho.preimage hu)
  refine ⟨K, t, ?_, quasiSplitDual K.toIntermediateField p t⟩
  intro w g hg a
  let x : N := ⟨g, hn hg⟩
  have he : π x = π (u w) := by
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul]
    apply hk
    change g * (s w)⁻¹ ∈ R.rationalMatrix.range
    rw [hr]
    change (g * (s w)⁻¹, (1 : W)) ∈ L.group
    simpa using L.group.mul_mem hg (L.group.inv_mem (hs w))
  rw [ht, MonoidHom.comp_apply, ← he]
  exact hp x a

/-- A continuous section computes the pinned action on the entire extension. -/
theorem matrixDescent : MatrixDescentStatement := by
  rintro F _ _ W _ _ ρ hρ L ⟨c, hc, hs⟩
  let s := (MonoidHom.fst (ComplexGL L.n) W).comp c
  have h : ∀ w, (s w, w) ∈ L.group := by
    intro w
    have hm : (s w, (c w).2) ∈ L.group := (hs w).1
    rwa [(hs w).2] at hm
  have hd := @pinnedDescent F _ _ W _ _ ρ hρ L s hc.fst h
  refine ⟨hd, ?_⟩
  intro ha hu
  obtain ⟨A, R, hA, hR, hr⟩ := exists_matrixGroup L ha hu
  have := hA.isAffineHom
  have := hA.smooth
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed A
  obtain ⟨p⟩ := splitPinningExistence ℂ A hA T hT i hi
  exact ⟨A, inferInstance, p, R, hR, hr, hd p R hR hr⟩

end Langlands.Endoscopy.MW
