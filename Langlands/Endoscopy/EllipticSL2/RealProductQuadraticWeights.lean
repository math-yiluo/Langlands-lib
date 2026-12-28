import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticHecke
import Langlands.Endoscopy.EllipticSL2.ContinuousChi
import Langlands.Global.Arithmetic.HarrisDatumArchimedean
import Langlands.Global.Arithmetic.CMHalfWeightInfinity

/-! # Oriented odd weights of quadratic Hecke characters -/

noncomputable section
open scoped QuadraticAlgebra ComplexConjugate
open Langlands.Global Langlands.LocalClassField NumberField.InfinitePlace.Completion

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
private local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

section Local

variable (e : ℝ) [Fact (¬ IsSquare e)] (m : ℤ)

/-- The odd angular character of weight `2m - 1` in the chosen complex coordinate. -/
def oddAngular : (Extension e)ˣ →ₜ* ℂˣ where
  toFun y := realChi e y ^ (2 * m - 1)
  map_one' := by rw [map_one, one_zpow]
  map_mul' x y := by rw [map_mul, mul_zpow]
  continuous_toFun := (realChi e).continuous.zpow _

theorem oddAngular_isChi : IsChi e (oddAngular e m).toMonoidHom := by
  intro t
  change ((realChi e (scalarUnits e t) ^ (2 * m - 1) : ℂˣ) : ℂ) = _
  have ht : (realChi e (scalarUnits e t) : ℂ) = normSign (Extension e) t := realChi_isChi e t
  have hs : realChi e (scalarUnits e t) ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ht, ← normWeight_unit]
    exact normWeight_sq t.ne_zero
  rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, zpow_add, zpow_one, zpow_mul,
    zpow_ofNat, hs, one_zpow, one_mul, ht]

open CMHalfWeight in
theorem oddAngular_normalized (z : ℂˣ) (p q : ℤ) (h : p + q = 1) :
    normalizedComplexCharacter p q z = (z / absoluteValue z) ^ (2 * p - 1) := by
  have he : star z / absoluteValue z = (z / absoluteValue z)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, div_mul_div_comm, mul_comm (star z), mul_star_eq_absoluteValue_sq,
      sq, div_self']
  calc
    _ = (z ^ p * star z ^ q) / (absoluteValue z ^ p * absoluteValue z ^ q) := by
      rw [← zpow_add, h, zpow_one, normalizedComplexCharacter_apply]
    _ = _ := by
      rw [← div_mul_div_comm, ← div_zpow, ← div_zpow, he, inv_zpow,
        ← zpow_sub, show p - q = 2 * p - 1 by omega]

theorem oddAngular_apply (y : (Extension e)ˣ) (q : ℤ) (h : m + q = 1) :
    (oddAngular e m y : ℂ) * (‖complexCoordinates e y.val‖ : ℂ) =
      complexCoordinates e y.val ^ m * star (complexCoordinates e y.val) ^ q := by
  let z := Units.map (complexCoordinates e).toMonoidHom y
  have he : realChi e y = z / CMHalfWeight.absoluteValue z := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    rfl
  change ((realChi e y ^ (2 * m - 1) : ℂˣ) : ℂ) * (CMHalfWeight.absoluteValue z : ℂ) =
    (z : ℂ) ^ m * star (z : ℂ) ^ q
  rw [he, ← oddAngular_normalized z m q h, CMHalfWeight.normalizedComplexCharacter_apply,
    ← Units.val_mul, div_mul_cancel, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.coe_star]

end Local

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem dense_quadraticEmbedding (i : I) : DenseRange (quadraticEmbedding r d i) := by
  let v := quadraticPlace r d i
  have hd : DenseRange v.embedding := by
    have hc := (denseRange_coe v).comp (WithAbs.equiv v.1).symm.surjective.denseRange
      (continuous_coe v)
    have he := (surjective_extensionEmbedding_of_isComplex
      (quadraticPlace_isComplex r d i)).denseRange.comp hc (isometry_extensionEmbedding v).continuous
    convert he using 1
    funext x
    change v.embedding x = extensionEmbedding v ((WithAbs.equiv v.1).symm x : v.Completion)
    rw [extensionEmbedding_coe, RingEquiv.apply_symm_apply]
  have hv : v.embedding = quadraticEmbedding r d i ∨
      v.embedding = NumberField.ComplexEmbedding.conjugate (quadraticEmbedding r d i) :=
    NumberField.InfinitePlace.embedding_mk_eq _
  rcases hv with h | h
  · rwa [← h]
  · have he := Complex.conjAe.surjective.denseRange.comp hd Complex.continuous_conj
    convert he using 1
    funext x
    rw [Function.comp_apply, h]
    exact (star_star (quadraticEmbedding r d i x)).symm

theorem dense_extendUnit (i : I) : DenseRange (extendUnit (embedding r i) d) := by
  have hu : DenseRange (Units.map (quadraticEmbedding r d i).toMonoidHom) := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨u, hu⟩
    have ho := (Units.isOpenEmbedding_val.isOpenMap U hU).mem_nhds
      (Set.mem_image_of_mem Units.val hu)
    obtain ⟨x, v, hv, hx⟩ := (dense_quadraticEmbedding r d i).mem_nhds ho
    have hx0 : x ≠ 0 := (map_ne_zero _).mp (hx ▸ v.ne_zero)
    exact ⟨v, hv, Units.mk0 x hx0, Units.ext hx.symm⟩
  let E := complexCoordinates (radicands r d i)
  have hc : Continuous E.symm := IsModuleTopology.continuous_of_linearMap E.symm.toLinearMap
  have hs : Function.Surjective (Units.map E.symm.toMonoidHom) := by
    intro y
    exact ⟨Units.map E.toMonoidHom y, Units.ext (E.symm_apply_apply y.val)⟩
  have he := hs.denseRange.comp hu (hc.units_map _)
  have hcomp : Units.map E.symm.toMonoidHom ∘ Units.map (quadraticEmbedding r d i).toMonoidHom =
      extendUnit (embedding r i) d := by
    funext x
    exact Units.ext (E.symm_apply_apply (mapExtension (embedding r i) d x.val))
  rwa [hcomp] at he

open HarrisDatum in
private theorem diagonal_twist {L : Type} [Field L] [NumberField L]
    [NumberField.IsTotallyComplex L] (ξ : HeckeCharacter L) (t : InfinityType L)
    (ht : ∀ x : (InfiniteAdeles L)ˣ, (ξ.atInfinity x : ℂ) *
      ∏ v : InfinitePlace L, (‖(InfinityType.coordinate v x : ℂ)‖ : ℂ) =
        (InfinityType.toCharacter t x : ℂ))
    (σ : L →+* ℂ) (x : Lˣ) :
    let v := NumberField.InfinitePlace.mk σ
    (ξ.infiniteComponent v (infiniteIdeleProjection _ v (diagonalUnits _ x)) : ℂ) *
      (‖σ x.val‖ : ℂ) = σ x.val ^ t σ * star (σ x.val) ^ t (NumberField.ComplexEmbedding.conjugate σ) := by
  let v := NumberField.InfinitePlace.mk σ
  let y := infiniteIdeleProjection _ v (diagonalUnits _ x)
  have he : extensionEmbedding v y.val = v.embedding x.val := by
    change extensionEmbedding v ((WithAbs.equiv v.1).symm x.val : v.Completion) = _
    rw [extensionEmbedding_coe, RingEquiv.apply_symm_apply]
  have h := ht (single v y)
  rw [norm_coordinate_single, toCharacter_single, ← infiniteComponent_eq_atInfinity, he] at h
  rcases NumberField.InfinitePlace.embedding_mk_eq σ with hv | hv
  · rw [show v.embedding = σ from hv] at h
    exact h
  · rw [show v.embedding = NumberField.ComplexEmbedding.conjugate σ from hv,
      NumberField.ComplexEmbedding.involutive_conjugate L σ] at h
    change (ξ.infiniteComponent v y : ℂ) * (‖star (σ x.val)‖ : ℂ) =
      star (σ x.val) ^ t (NumberField.ComplexEmbedding.conjugate σ) *
        star (star (σ x.val)) ^ t σ at h
    rw [norm_star, star_star, mul_comm (star (σ x.val) ^ _)] at h
    exact h

variable [NumberField.IsTotallyComplex (Extension d)]
  (ξ : HeckeCharacter (Extension d)) (t : InfinityType (Extension d))
  (hp : t.IsPureOfWeight 1)
  (ht : ∀ x : (InfiniteAdeles (Extension d))ˣ, (ξ.atInfinity x : ℂ) *
    ∏ v : InfinitePlace (Extension d), (‖(InfinityType.coordinate v x : ℂ)‖ : ℂ) =
      (InfinityType.toCharacter t x : ℂ))

include hp ht in
/-- The weight is read at the embedding specified by the real quadratic coordinate,
including when the place representative is its conjugate. -/
theorem quadraticReal_eq_oddAngular (i : I) :
    quadraticReal r d ξ i =
      (oddAngular (radicands r d i) (t (quadraticEmbedding r d i))).toMonoidHom := by
  let σ := quadraticEmbedding r d i
  let a := oddAngular (radicands r d i) (t σ)
  let : Fact (¬ IsSquare (embedding r i d)) :=
    inferInstanceAs (Fact (¬ IsSquare (radicands r d i)))
  have h : ⇑(quadraticReal r d ξ i) = ⇑a := by
    apply (dense_extendUnit r d i).equalizer
      ((auxiliaryCharacter_smooth_iff _).mp (smoothQuadraticReal r d ξ i)) a.continuous
    funext x
    change quadraticReal r d ξ i (extendUnit (embedding r i) d x) =
      a (extendUnit (embedding r i) d x)
    rw [quadraticReal_apply]
    apply Units.ext
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
      ((map_ne_zero σ).mpr x.ne_zero)))
    refine (diagonal_twist ξ t ht σ x).trans ?_
    exact (oddAngular_apply (radicands r d i) (t σ) (extendUnit (embedding r i) d x) _ (hp σ)).symm
  exact DFunLike.ext _ _ (congrFun h)

include hp ht in
theorem quadraticReal_isChi (i : I) :
    IsChi (radicands r d i) (quadraticReal r d ξ i) := by
  rw [quadraticReal_eq_oddAngular r d ξ t hp ht]
  exact oddAngular_isChi _ _

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
