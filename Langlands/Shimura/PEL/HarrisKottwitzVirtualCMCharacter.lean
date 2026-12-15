import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMPeriod
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealSign

/-! # The CM type of the complex regular period action -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme
open Langlands.AbelianVariety Langlands.PrimeLocalIntegers

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel
variable {M : Type} [Field M] [NumberField M] [IsCMField M]
  {p : ℕ} [hp : Fact p.Prime] {θ : ℂ ≃+* PadicAlgCl p} {r : ℕ} {g : M}
  (T : VirtualCMModel θ r g)

open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global HarrisTaylorCMWeilLevel
set_option synthInstance.maxHeartbeats 200000
open scoped TensorProduct ComplexConjugate Classical
open VirtualForms Langlands.Shimura.RegularHodge _root_.Polynomial

omit [IsCMField M] in
private theorem exists_separating : ∃ x : 𝓞 M, Function.Injective (fun τ : M →+* ℂ => τ x) := by
  obtain ⟨b, hb⟩ := Field.exists_primitive_element ℚ M
  have hb' : Algebra.adjoin ℚ {b} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic b), hb]
    rfl
  obtain ⟨d, hd, hx⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr (IsAlgebraic.of_finite ℚ b))
  refine ⟨⟨d • b, hx⟩, ?_⟩
  intro τ υ he
  change τ (d • b) = υ (d • b) at he
  rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast] at he
  have he' : τ b = υ b := mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) he
  have ht : τ.toRatAlgHom = υ.toRatAlgHom := AlgHom.ext_of_adjoin_eq_top hb'
    (by rintro _ (rfl : _ = b); exact he')
  exact congrArg AlgHom.toRingHom ht

variable (u : ComplexExponentialSystem) (f : u.RegularPeriodFrame T.complexAction)
local notation "k" => u.realRegularPeriodHom T.complexAction f
local notation "e" => u.realRegularPeriodEquiv T.complexAction f
local notation "V" => (Fin (u.obj T.complexFibre).dimension → ℂ)
local notation "a" => baseChangeOrderAction T.complexPoint T.trait.model T.trait.action

/-- The order action in complex exponential coordinates. -/
def coordinateAction (x : 𝓞 M) : Module.End ℂ V :=
  u.rationalCoordinateDifferential (T.complexAction x).asHom

theorem coordinateAction_charpoly (x : 𝓞 M) :
    (T.coordinateAction u x).charpoly =
      ∏ τ : {τ : M →+* ℂ // τ ∈ T.Φ}, (X - C (τ.val x)) := by
  have he : T.coordinateAction u x = u.coordinateDifferential ((a) x).asHom := by
    rw [coordinateAction, T.complexAction_integral]
    change u.rationalCoordinateDifferential ((1 : ℚ) ⊗ₜ[ℤ] ((a) x).asHom) = _
    rw [u.rationalCoordinateDifferential_tmul, one_smul]
  let : Module.Finite ℂ (ComplexLie T.complexFibre) :=
    Module.Finite.equiv (u.obj T.complexFibre).coordinates
  have hc := LinearEquiv.charpoly_conj (u.obj T.complexFibre).coordinates.symm
    (complexLieFunctor.map ((a) x).asHom).hom
  rw [he]
  refine hc.trans ?_
  change (CM.localAction T.complexFibre (a) x).charpoly = _
  have hb := CM.charpoly_baseChange (θ.symm.toRingHom.comp T.trait.embedding)
    T.trait.model T.trait.action x
  refine hb.symm.trans ?_
  rw [← Polynomial.map_map, T.trait.character, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]

include f in
private theorem mem_of_id (τ : M →+* ℂ)
    (h : (realEmbedding τ).comp (k) = AlgHom.id ℝ ℂ) : τ ∈ T.Φ := by
  obtain ⟨x, hx⟩ := exists_separating (M := M)
  let F := T.coordinateAction u x
  have he : F.HasEigenvalue (τ x) := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, Ne, LinearMap.ker_eq_bot,
      LinearMap.injective_iff_surjective]
    intro hs
    obtain ⟨y, hy⟩ := hs (e 1)
    obtain ⟨z, rfl⟩ := (e).surjective y
    have ht : e (((1 : ℝ) ⊗ₜ[ℚ] (x : M)) * z - z * k (τ x)) = e 1 := by
      rw [map_sub, u.realRegularPeriodEquiv_left, u.realRegularPeriodHom_apply]
      exact hy
    have hv : realEmbedding τ (k (τ x)) = τ x := DFunLike.congr_fun h (τ x)
    have hz := congrArg (realEmbedding τ) ((e).injective ht)
    rw [map_sub, map_mul, map_mul, hv, realEmbedding_tmul, Complex.ofReal_one,
      one_mul, mul_comm, sub_self, map_one] at hz
    exact zero_ne_one hz
  have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly F (τ x)).mp he
  unfold F at hr
  rw [T.coordinateAction_charpoly, Polynomial.IsRoot, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hr
  obtain ⟨υ, _, hu⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hu
  have hh : τ = υ.val := hx hu
  exact hh.symm ▸ υ.property

omit [IsCMField M] in
private theorem conjugate_eval (τ : M →+* ℂ) (x : ℝ ⊗[ℚ] M) :
    realEmbedding (ComplexEmbedding.conjugate τ) x = conj (realEmbedding τ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    rw [realEmbedding_tmul, realEmbedding_tmul, map_mul, Complex.conj_ofReal]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The conjugated period has eigenvalue `-I` precisely on the CM type. -/
theorem periodSign (τ : M →+* ℂ) :
    realEmbedding τ (conjugateHom (k) Complex.I) =
      if τ ∈ T.Φ then -Complex.I else Complex.I := by
  rw [conjugateHom_I, map_neg]
  rcases Complex.real_algHom_eq_id_or_conj ((realEmbedding τ).comp (k)) with h | h
  · rw [ite_eq_left (T.mem_of_id u f τ h)]
    exact congrArg Neg.neg (DFunLike.congr_fun h Complex.I)
  · have hi : (realEmbedding (ComplexEmbedding.conjugate τ)).comp (k) = AlgHom.id ℝ ℂ := by
      apply AlgHom.ext
      intro z
      have hz : realEmbedding τ (k z) = conj z := DFunLike.congr_fun h z
      rw [AlgHom.comp_apply, conjugate_eval, hz, starRingEnd_self_apply]
      rfl
    have hn := (T.Φ.mem_conjugate_iff τ).mp (T.mem_of_id u f _ hi)
    have he : realEmbedding τ (k Complex.I) = conj Complex.I := DFunLike.congr_fun h _
    rw [ite_eq_right hn, he, Complex.conj_I, neg_neg]

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel
