import Langlands.Representation.RealReductive.CartanWeylSubgroup

/-! # The Weyl denominator on a Cartan subgroup -/

noncomputable section

open Langlands.LinearLieGroup LieAlgebra LinearMap Module

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private mem_of_commute_cartanSubalgebra from Langlands.Representation.RealReductive.CartanSubgroupNormalizer
open private eq_zero_of_lieAlgebraTraceForm_eq_zero from Langlands.Representation.RealReductive.CartanTraceForm

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

variable {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Inclusion of the zero Lie algebra induces an equivalence on the quotients by the Cartan.
The Lie algebra of the split component lies in the Cartan and accounts for the missing directions. -/
def cartanLieQuotientEquiv (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h) :
    (R.zeroGroupLieAlgebra ⧸ R.cartanLieSubmoduleInZeroGroup h) ≃ₗ[ℝ]
      (R.lieAlgebra ⧸ h.toSubmodule) := by
  let W := R.cartanLieSubmoduleInZeroGroup h
  have hW : W ≤ h.toSubmodule.comap R.zeroLieAlgebraInclusion := fun _ hY => hY
  refine LinearEquiv.ofBijective (W.mapQ h.toSubmodule R.zeroLieAlgebraInclusion hW) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H X =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
      exact fun hX => hX
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | H X =>
      obtain ⟨Z, hZ, hXZ⟩ := R.exists_sub_mem_lieZeroGroup hI X
      have hZh : Z ∈ h := mem_of_commute_cartanSubalgebra R hh
        (fun Y _ => R.commute_of_mem_lieSplitComponent hZ Y)
      rw [← R.range_zeroLieAlgebraInclusion] at hXZ
      obtain ⟨Y, hY⟩ := hXZ
      refine ⟨Submodule.Quotient.mk Y, ?_⟩
      rw [Submodule.mapQ_apply, hY]
      change h.toSubmodule.mkQ (X - Z) = h.toSubmodule.mkQ X
      have hqZ : h.toSubmodule.mkQ Z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hZh
      rw [map_sub, hqZ, sub_zero]

@[simp] theorem cartanLieQuotientEquiv_mk (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    (X : R.zeroGroupLieAlgebra) :
    R.cartanLieQuotientEquiv hI hh (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (R.zeroLieAlgebraInclusion X) :=
  rfl

private theorem adjoint_zeroGroup_commutes_inclusion (g : R.zeroGroup) (X : R.zeroGroupLieAlgebra) :
    R.zeroLieAlgebraInclusion
        (R.isExpLieAlgebra_zeroGroupUnits.adjoint (R.zeroGroupUnitsEquiv g) X) =
      R.adjoint (g : G) (R.zeroLieAlgebraInclusion X) :=
  Subtype.ext rfl

private theorem lieAlgebraTraceForm_symmetric (X Y : R.lieAlgebra) :
    R.lieAlgebraTraceForm X Y = R.lieAlgebraTraceForm Y X := by
  rw [R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply]
  exact Langlands.Algebra.regularTrace_mul_comm ℝ A _ _

private theorem lieAlgebraTraceForm_nondegenerate : R.lieAlgebraTraceForm.Nondegenerate := by
  refine ⟨fun X hX => eq_zero_of_lieAlgebraTraceForm_eq_zero R hX, fun X hX => ?_⟩
  exact eq_zero_of_lieAlgebraTraceForm_eq_zero R
    (fun Y => (R.lieAlgebraTraceForm_symmetric X Y).trans (hX Y))

private theorem lieAlgebraTraceForm_adjoint (g : G) (X Y : R.lieAlgebra) :
    R.lieAlgebraTraceForm (R.adjoint g X) (R.adjoint g Y) = R.lieAlgebraTraceForm X Y := by
  rw [R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply, R.coe_adjoint_apply, R.coe_adjoint_apply]
  let a := R.toUnits g
  let tr := Langlands.Algebra.regularTrace ℝ A
  change tr (((a : A) * (X : A) * (↑a⁻¹ : A)) * ((a : A) * (Y : A) * (↑a⁻¹ : A))) =
    tr ((X : A) * (Y : A))
  calc
    _ = tr (((a : A) * ((X : A) * (Y : A))) * (↑a⁻¹ : A)) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = _ := by
      rw [Langlands.Algebra.regularTrace_mul_comm ℝ A _ (↑a⁻¹ : A), ← mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem charpoly_adjointDifference_inv (g : G) :
    (R.adjointDifference g⁻¹).charpoly = (R.adjointDifference g).charpoly := by
  let B := R.lieAlgebraTraceForm
  let e := B.toDual R.lieAlgebraTraceForm_nondegenerate
  let T := R.adjointDifference g
  let U := R.adjointDifference g⁻¹
  have hB (X Y : R.lieAlgebra) : B (R.adjoint g⁻¹ X) Y = B X (R.adjoint g Y) := by
    have he := R.lieAlgebraTraceForm_adjoint g (R.adjoint g⁻¹ X) Y
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at he
    exact he.symm
  have he : e.conj U = T.dualMap := by
    ext z : 1
    obtain ⟨X, rfl⟩ := e.surjective z
    ext Y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change B (U X) Y = B X (T Y)
    simp only [U, T, R.adjointDifference_apply, LinearMap.sub_apply, map_sub, hB]
  have hd : T.dualMap.charpoly = T.charpoly := by
    let b := Module.finBasis ℝ R.lieAlgebra
    rw [← LinearMap.charpoly_toMatrix T b, ← LinearMap.charpoly_toMatrix T.dualMap b.dualBasis]
    simp [LinearMap.dualMap_def, LinearMap.toMatrix_transpose, Matrix.charpoly_transpose]
  exact (e.charpoly_conj U).symm.trans (he ▸ hd)

/-- The Weyl discriminant is invariant under conjugation. -/
theorem weylDiscriminant_conj (hR : R.IsConnectedRealPoints) (g x : G) :
    R.weylDiscriminant (g * x * g⁻¹) = R.weylDiscriminant x := by
  rw [R.weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank hR,
    R.weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank hR]
  have he : (R.adjoint g).conj (R.adjointDifference x) = R.adjointDifference (g * x * g⁻¹) := by
    apply LinearMap.ext
    intro X
    simp only [LinearEquiv.conj_apply_apply, R.adjointDifference_apply, map_sub, map_mul, map_inv,
      LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [← he, LinearEquiv.charpoly_conj]

private theorem transverseDet_full_eq_coeff (hh : R.IsCartanSubalgebra h) (g : R.cartanSubgroup h) :
    transverseDet h.toSubmodule (-(R.adjointDifference (g : G))) =
      (R.adjointDifference (g : G)).charpoly.coeff (finrank ℝ h) := by
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty hh
  let P := h.toSubmodule
  let E := LinearMap.range (LieAlgebra.ad ℝ R.lieAlgebra X)
  let T := R.adjointDifference (g : G)
  have hP (Y : R.lieAlgebra) (hY : Y ∈ P) : T Y = 0 :=
    sub_eq_zero.mpr (R.mem_cartanSubgroup.mp g.property Y hY)
  have hE : ∀ Y ∈ E, T Y ∈ E := by
    rintro _ ⟨Y, rfl⟩
    have hXg := R.mem_cartanSubgroup.mp g.property X hX.1
    refine ⟨R.adjoint (g : G) Y - Y, ?_⟩
    simp only [T, R.adjointDifference_apply, map_sub, LieAlgebra.ad_apply, R.adjoint_lie, hXg]
  let U : Module.End ℝ E := T.restrict hE
  have hc : IsCompl P E := (R.isCompl_range_ad_of_mem_cartanRegularElements hh hX).symm
  let b := P.prodEquivOfIsCompl E hc
  let q := P.quotientEquivOfIsCompl E hc
  have hmap : P ≤ P.comap (-T) := by
    intro Y hY
    change -T Y ∈ P
    rw [hP Y hY, neg_zero]
    exact P.zero_mem
  have hprod : b.conj ((0 : Module.End ℝ P).prodMap U) = T := by
    apply LinearMap.ext
    intro Y
    obtain ⟨⟨Y₁, Y₂⟩, rfl⟩ := b.surjective Y
    rw [LinearEquiv.conj_apply_apply, b.symm_apply_apply]
    change 0 + T (Y₂ : R.lieAlgebra) = T ((Y₁ : R.lieAlgebra) + (Y₂ : R.lieAlgebra))
    rw [map_add, hP Y₁ Y₁.property]
  have hq : q.conj (P.mapQ P (-T) hmap) = -U := by
    apply LinearMap.ext
    intro Y
    rw [LinearEquiv.conj_apply_apply]
    change q (P.mapQ P (-T) hmap (Submodule.Quotient.mk (Y : R.lieAlgebra))) = (-U) Y
    rw [Submodule.mapQ_apply]
    exact P.quotientEquivOfIsCompl_apply_mk_right hc ((-U) Y)
  change transverseDet P (-T) = T.charpoly.coeff (finrank ℝ P)
  have hdet : (P.mapQ P (-T) hmap).det = (q.conj (P.mapQ P (-T) hmap)).det :=
    (LinearMap.det_conj _ q).symm
  rw [transverseDet_eq P (-T) hmap, hdet, hq]
  have hp := b.charpoly_conj ((0 : Module.End ℝ P).prodMap U)
  rw [hprod, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero] at hp
  have hcoeff : (Polynomial.X ^ finrank ℝ P * U.charpoly).coeff (finrank ℝ P) =
      U.charpoly.coeff 0 := by
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul U.charpoly (finrank ℝ P) 0
  rw [hp, hcoeff,
    Polynomial.coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub]

/-- The determinant on the quotient of the zero Lie algebra is the rank discriminant. -/
theorem weylDenominator_cartanRangeEquiv (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (g : R.cartanSubgroup h) :
    R.isExpLieAlgebra_zeroGroupUnits.weylDenominator (R.cartanLieSubmoduleInZeroGroup h)
      (R.cartanRangeEquiv h g) = R.weylDiscriminant (g : G) := by
  let W := R.cartanLieSubmoduleInZeroGroup h
  let P := h.toSubmodule
  let k := R.isExpLieAlgebra_zeroGroupUnits
  let e := R.cartanLieQuotientEquiv (connectedRealPointsInnerType A G R hR) hh
  let z := R.zeroGroupUnitsEquiv (g : R.zeroGroup)
  let T₀ : Module.End ℝ R.zeroGroupLieAlgebra := LinearMap.id - (k.adjoint z⁻¹).toLinearMap
  let T : Module.End ℝ R.lieAlgebra := -R.adjointDifference ((g⁻¹ : R.cartanSubgroup h) : G)
  have hT₀ : W ≤ W.comap T₀ := k.le_comap_of_mem (R.isAbelianLieSubgroup_cartanRange hR hh)
    (R.cartanRangeEquiv h g).property
  have hTp : P ≤ P.comap T := by
    intro Y hY
    change -(R.adjointDifference ((g⁻¹ : R.cartanSubgroup h) : G) Y) ∈ P
    rw [R.adjointDifference_apply, R.mem_cartanSubgroup.mp g⁻¹.property Y hY, sub_self, neg_zero]
    exact P.zero_mem
  have hcomm (X : R.zeroGroupLieAlgebra) :
      R.zeroLieAlgebraInclusion (T₀ X) = T (R.zeroLieAlgebraInclusion X) := by
    change R.zeroLieAlgebraInclusion (X - k.adjoint z⁻¹ X) =
      -(R.adjoint ((g⁻¹ : R.cartanSubgroup h) : G) (R.zeroLieAlgebraInclusion X) -
        R.zeroLieAlgebraInclusion X)
    rw [map_sub, ← map_inv R.zeroGroupUnitsEquiv, R.adjoint_zeroGroup_commutes_inclusion, neg_sub]
    rfl
  have hQ : e.conj (W.mapQ W T₀ hT₀) = P.mapQ P T hTp := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    induction y using Submodule.Quotient.induction_on with
    | H Y =>
      simp only [e, Submodule.mapQ_apply, R.cartanLieQuotientEquiv_mk, hcomm]
  calc
    _ = (W.mapQ W T₀ hT₀).det := transverseDet_eq W T₀ hT₀
    _ = transverseDet P T := by
      rw [transverseDet_eq P T hTp, ← hQ]
      exact (LinearMap.det_conj (W.mapQ W T₀ hT₀) e).symm
    _ = (R.adjointDifference ((g⁻¹ : R.cartanSubgroup h) : G)).charpoly.coeff (finrank ℝ h) :=
      R.transverseDet_full_eq_coeff hh g⁻¹
    _ = _ := by
      change (R.adjointDifference (g : G)⁻¹).charpoly.coeff (finrank ℝ h) = _
      rw [R.charpoly_adjointDifference_inv,
        R.weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank hR, R.finrank_cartan_eq_rank hh]

end Langlands.RealReductive.RealReductiveGroup
