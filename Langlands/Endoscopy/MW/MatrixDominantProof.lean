import Langlands.Endoscopy.MW.MatrixDominant
import Langlands.Endoscopy.MW.DualDominantProof
import Langlands.GroupScheme.Reductive.StarActionContinuityProof
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixConjugation

/-! # A pinned matrix model adapted to a given cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.MW
open Generic Parameter Ngo LocalDuality

namespace MatrixDominant

local notation "𝕊" => Spec (CommRingCat.of ℂ)

variable {W : Type} [Group W] {L : MatrixLGroup W}
  {G : GroupScheme 𝕊} [IsAffineHom G.X.hom] (R : MatrixRepresentation G (Fin L.n))

omit [IsAffineHom G.X.hom] in
private theorem through (hR : IsClosedSubgroup R) (hr : R.rationalMatrix.range = L.dual)
    (i : MatrixRepresentation (Gm 𝕊).toGrp (Fin L.n)) (hi : i.rationalMatrix.range ≤ L.dual) :
    ∃ j : (Gm 𝕊).toGrp ⟶ G, R.restrict j = i := by
  have : Smooth (Gm 𝕊).X.hom := isSplitTorus_gm.smooth
  have : IsReduced (Gm 𝕊).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ (Gm 𝕊).X.hom
  rw [← hr] at hi
  have h := range_le_of_matrix_le i R hR hi
  exact SubgroupFunctor.exists_factor_of_algClosed_points hR (h _)

private theorem stable (hR : IsClosedSubgroup R) (hr : R.rationalMatrix.range = L.dual)
    (j : (Gm 𝕊).toGrp ⟶ G) (a : CategoryTheory.Aut G)
    {g k : ComplexGL L.n} {w : W} (hg : (g, w) ∈ L.group) (hk : (k, w) ∈ L.group)
    (hg' : Implements R g a)
    (hk' : k ∈ Subgroup.centralizer (Set.range (R.restrict j).rationalMatrix)) :
    HomConjugate j (j ≫ a.asIso.hom) := by
  have : IsClosedImmersion R.hom.hom.left := hR
  have : Mono R.hom.hom := Over.mono_of_mono_left _
  have hm : g * k⁻¹ ∈ R.rationalMatrix.range := by
    rw [hr]
    change (g * k⁻¹, (1 : W)) ∈ L.group
    simpa only [Prod.mk_mul_mk, Prod.inv_mk, mul_inv_cancel] using
      L.group.mul_mem hg (L.group.inv_mem hk)
  obtain ⟨u, hu⟩ := hm
  have : Smooth (Gm 𝕊).X.hom := isSplitTorus_gm.smooth
  have : IsReduced (Gm 𝕊).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ (Gm 𝕊).X.hom
  refine ⟨u, ?_⟩
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro t
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  apply R.rationalMatrix_injective
  have hc := Subgroup.mem_centralizer_iff.mp hk' _ ⟨t, rfl⟩
  rw [MatrixRepresentation.rationalMatrix_restrict] at hc
  rw [comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv, hu, hg']
  have hi : k⁻¹ * R.rationalMatrix (t ≫ j.hom.hom) * k = R.rationalMatrix (t ≫ j.hom.hom) := by
    rw [mul_assoc, hc, inv_mul_cancel_left]
  rw [mul_inv_rev, inv_inv, mul_assoc g, mul_assoc g, ← mul_assoc _ k, hi, mul_assoc g]

omit [IsAffineHom G.X.hom] in
private theorem change_model (hR : IsClosedSubgroup R) (hr : R.rationalMatrix.range = L.dual)
    (b : W → CategoryTheory.Aut G)
    (hl : ∀ w, ∃ g, (g, w) ∈ L.group ∧ Implements R g (b w)) (u : rationalPoints G) :
    let S := R.restrict (G.innerIso u).hom
    IsClosedSubgroup S ∧ S.rationalMatrix.range = L.dual ∧
      ∀ w, ∃ g, (g, w) ∈ L.group ∧ Implements S g (b w) := by
  intro S
  refine ⟨IsClosedSubgroup.iso_comp _ hR, ?_, ?_⟩
  · rw [← hr]
    ext g
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (MatrixRepresentation.rationalMatrix_restrict R _ t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t ≫ (G.innerIso u).inv.hom.hom, ?_⟩
      dsimp only [S]
      rw [MatrixRepresentation.rationalMatrix_restrict, Category.assoc, ← Grp.comp_hom_hom,
        Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  · intro w
    obtain ⟨g, hg, he⟩ := hl w
    have hu : R.rationalMatrix u ∈ L.dual := by rw [← hr]; exact ⟨_, rfl⟩
    change (R.rationalMatrix u, (1 : W)) ∈ L.group at hu
    refine ⟨R.rationalMatrix u * g * (R.rationalMatrix u)⁻¹, ?_, ?_⟩
    · simpa only [Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one, mul_one] using
        L.group.mul_mem (L.group.mul_mem hu hg) (L.group.inv_mem hu)
    · intro y
      have ev (v : rationalPoints G) :
          S.rationalMatrix v = R.rationalMatrix u * R.rationalMatrix v * (R.rationalMatrix u)⁻¹ :=
        (MatrixRepresentation.rationalMatrix_restrict R _ v).trans (implements_inner R u v)
      rw [ev, ev, he]
      group

omit [Group W] in
private theorem dense_star {F : Type} [Field F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) H)
    {q : W → Gal(AlgebraicClosure F/F)} (hq : DenseRange q) (σ : Gal(AlgebraicClosure F/F)) :
    ∃ w, pinningStar d σ = pinningStar d (q w) := by
  obtain ⟨K, hK, h⟩ := starActionContinuity F (AlgebraicClosure F) H d
  have ho := K.fixingSubgroup_isOpen.preimage
    (show Continuous (fun δ : Gal(AlgebraicClosure F/F) => σ * δ⁻¹) from
      continuous_const.mul continuous_inv)
  obtain ⟨w, hw⟩ := hq.exists_mem_open ho ⟨σ, by simp⟩
  have he : pinningStar d (σ * (q w)⁻¹) = 1 :=
    (h _ fun x hx => (IntermediateField.mem_fixingSubgroup_iff K _).mp hw x hx).2
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  exact ⟨w, he⟩

end MatrixDominant

open MatrixDominant

/-- Transfer the cocharacter into the dual and change the representation
so that its dominant representative maps to the original cocharacter. -/
theorem matrixDominant : MatrixDominantStatement := by
  intro F _ _ H _ _ d W _ q hq L hL i hi hc D
  obtain ⟨R, hR, hr, hl⟩ := hL
  obtain ⟨j, hj⟩ := through (L := L) R hR hr i hi
  obtain ⟨x, ⟨u, hu⟩, hd, -, hs⟩ := dualDominant D j
  let b := fun w => dualPinnedAction D (pinningStar d (q w))
  obtain ⟨hS, he, hl'⟩ := change_model (L := L) R hR hr b hl u⁻¹
  refine ⟨R.restrict ((complexDual D).innerIso u⁻¹).hom, x, hS, he, ?_, hd, ?_, hl'⟩
  · unfold MatrixRepresentation.restrict at hj ⊢
    rw [← hu, innerIso_inv_hom, Category.assoc, Iso.hom_inv_id_assoc, hj]
  · intro σ
    obtain ⟨w, hw⟩ := dense_star d hq σ
    rw [hw]
    apply (hs _).mp
    obtain ⟨g, hg, hg'⟩ := hl w
    obtain ⟨k, hk, hk'⟩ := hc w
    rw [← hj] at hk'
    exact stable (L := L) R hR hr j _ hg hk hg' hk'

end Langlands.Endoscopy.MW
