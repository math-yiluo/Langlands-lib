import Langlands.Shimura.Unitary.UnitarySphericalLineStatement
import Langlands.Representation.Induction.CarayolExhaustion
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof
import Langlands.Representation.Smooth.Admissibility.CoefficientQuotient

/-! # The spherical line and its Hecke character

Evaluation at the identity identifies the fixed line of a unitary unramified
principal series with `ℂ`. Compact averaging passes the Hecke scalar to fixed
vectors in any subquotient. See `UnitarySphericalLine.md`.
-/

noncomputable section

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.LevelHecke
open Langlands.Shimura.SatakeAlgebra
open Langlands.Induction.FiniteProductTensorBijective

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : Langlands.Global.FinitePlace ℚ}
  (c : UnramifiedChart D.toSecondKindInvolution p n) (hp : IsUnramifiedAt p K)
  (ξ : unitaryTorus c →* ℂˣ)

local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)
local notation "ρ" => SmoothRep.representation (unitaryPrincipalSeries c ξ)

omit [IsScalarTower E K A] in
/-- The unitary chart level as an open subgroup of the local points. -/
abbrev unitaryLevelOpenSubgroup : OpenSubgroup U :=
  ⟨unitaryLevel c, unitaryLevel_isOpen c⟩

/-- The Hecke scalar is the sum of character values on the coset valuations, weighted by
the Hecke function. -/
theorem unitarySatakeCharacter_apply (a : LevelHeckeAlgebra ℂ (unitaryLevel c)) :
    unitarySatakeCharacter c hp ξ a = (heckeFun a).sum fun q r =>
      r * unitaryCocharacterEvaluation c ξ
        (AddMonoidAlgebra.single (unitaryChartValuation c hp (Quotient.out q)) 1) := by
  rw [unitarySatakeCharacter, AlgHom.comp_apply, IwasawaValuation.satake_apply,
    IwasawaValuation.transform, Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun q _ => by
    rw [map_smul, smul_eq_mul, IwasawaValuation.coset_out]

/-- The fixed line of the principal series and its Hecke action via the Satake transform. -/
theorem unitarySphericalLine : UnitarySphericalLineStatement c hp ξ := by
  intro hξ
  let ν := unitaryChartValuation c hp
  let χ := unitaryCocharacterEvaluation c ξ
  let φ (x : U) := χ (AddMonoidAlgebra.single (ν x) 1)
  have hφB (b : unitaryBorel c) : φ b.1 = (ξ (unitaryTorusProjection c b) : ℂ) := by
    dsimp only [φ, χ, ν]
    rw [unitaryCocharacterEvaluation_single, one_mul, unitaryChar_borelVal c hp ξ hξ]
  have hcov (b : unitaryBorel c) (x : U) :
      φ (b.1 * x) = unitaryBorelLine c ξ b (φ x) := by
    rw [unitaryBorelLine_apply, ← hφB b]
    dsimp only [φ]
    rw [ν.map_mem_mul _ _ b.2, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hK (k : unitaryLevel c) (x : U) : φ (x * k.1) = φ x := by
    simp only [φ, ν.map_mul_mem _ _ k.2]
  let f₀ := Induction.smoothFunctionOf (unitaryBorel c) (unitaryBorelLine c ξ)
    φ hcov (unitaryLevelOpenSubgroup c) hK
  have hf₀ : f₀ ∈ fixedVectors ρ (unitaryLevel c) := by
    intro k
    exact smoothFunctions_ext (unitaryBorel c) (unitaryBorelLine c ξ) (hK k)
  let f : fixedVectors ρ (unitaryLevel c) := ⟨f₀, hf₀⟩
  let ev (x : U) : (unitaryPrincipalSeries c ξ).obj →ₗ[ℂ] ℂ :=
    evalLinear (unitaryBorel c) (unitaryBorelLine c ξ) x
  have hfOne : ev 1 f₀ = 1 := by
    change φ 1 = 1
    dsimp only [φ]
    rw [ν.map_one, ← AddMonoidAlgebra.one_def]
    exact map_one χ
  have hformula (v : fixedVectors ρ (unitaryLevel c)) (x : U) :
      ev x v.1 = ev 1 v.1 * φ x := by
    obtain ⟨b, hb, k, hk, rfl⟩ := ν.exists_mul_eq x
    calc
      ev (b * k) v.1 = ev b v.1 := congrArg (ev b) (v.2 ⟨k, hk⟩)
      _ = (ξ (unitaryTorusProjection c ⟨b, hb⟩) : ℂ) * ev 1 v.1 := by
        have h := v.1.1.2 ⟨b, hb⟩ 1
        rw [mul_one, unitaryBorelLine_apply] at h
        exact h
      _ = ev 1 v.1 * φ (b * k) := by rw [hK ⟨k, hk⟩, hφB ⟨b, hb⟩, mul_comm]
  let evOne : fixedVectors ρ (unitaryLevel c) →ₗ[ℂ] ℂ :=
    (ev 1).comp (fixedVectors ρ (unitaryLevel c)).subtype
  have hevInj : Function.Injective evOne := by
    intro v w h
    change ev 1 v.1 = ev 1 w.1 at h
    apply Subtype.ext
    apply smoothFunctions_ext (unitaryBorel c) (unitaryBorelLine c ξ)
    intro x
    change ev x v.1 = ev x w.1
    rw [hformula v x, hformula w x, h]
  have hevSurj : Function.Surjective evOne := by
    intro r
    refine ⟨r • f, ?_⟩
    rw [map_smul]
    change r * ev 1 f₀ = r
    rw [hfOne, mul_one]
  refine ⟨⟨LinearEquiv.ofBijective evOne ⟨hevInj, hevSurj⟩⟩, ?_⟩
  intro a v
  apply hevInj
  let a' : HeckeSpace ℂ (unitaryLevel c) (unitaryLevel c) := a
  change ev 1 (heckeAct ρ (unitaryLevel c) (unitaryLevel c) a' v).1 =
      unitarySatakeCharacter c hp ξ a * ev 1 v.1
  rw [heckeAct_apply, map_finsuppSum, unitarySatakeCharacter_apply, Finsupp.sum_mul]
  exact Finsupp.sum_congr fun q _ => by
    rw [map_smul]
    change (heckeFun a) q * ev (1 * Quotient.out q) v.1 =
      ((heckeFun a) q * φ (Quotient.out q)) * ev 1 v.1
    rw [one_mul, hformula]
    ac_rfl

/-- The Satake scalar acts on the unitary-level fixed vectors of every subquotient of the
unramified principal series. -/
theorem unitarySatakeCharacter_act_subquotient (hξ : IsUnitaryUnramifiedCharacter c ξ)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ U Y}
    (hτ : IsSubquotientOf ρ τ) (a : LevelHeckeAlgebra ℂ (unitaryLevel c))
    (v : fixedVectors τ (unitaryLevel c)) :
    a • v = unitarySatakeCharacter c hp ξ a • v := by
  obtain ⟨S, f, hf⟩ := hτ
  let incl := Induction.Carayol.subrepInclusion S
  have hinj := Induction.Carayol.subrepInclusion_injective S
  have hS : IsSmooth S.toRepresentation := isSmooth_of_injective incl hinj
    (Induction.smoothInduced_smooth (unitaryBorel c) (unitaryBorelLine c ξ))
  obtain ⟨w, hw⟩ := fixedVectorsMap_surjective_of_complexAlgebra f hf hS
    (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) v
  have h := (unitarySphericalLine c hp ξ hξ).2 a (fixedVectorsMap incl (unitaryLevel c) w)
  let a' : HeckeSpace ℂ (unitaryLevel c) (unitaryLevel c) := a
  change heckeAct ρ (unitaryLevel c) (unitaryLevel c) a' _ = _ at h
  rw [← fixedVectorsMap_heckeAct, ← map_smul] at h
  have hwAct : heckeAct S.toRepresentation (unitaryLevel c) (unitaryLevel c) a' w =
      unitarySatakeCharacter c hp ξ a • w := by
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val h
  change heckeAct τ (unitaryLevel c) (unitaryLevel c) a' v = _
  rw [← hw, ← fixedVectorsMap_heckeAct, hwAct, map_smul]

/-- A subquotient with a nonzero fixed vector determines the Satake character of the
inducing unramified character. -/
theorem unitarySatakeCharacter_eq_of_subquotient {ξ' : unitaryTorus c →* ℂˣ}
    (hξ : IsUnitaryUnramifiedCharacter c ξ) (hξ' : IsUnitaryUnramifiedCharacter c ξ')
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ U Y}
    (hτ : fixedVectors τ (unitaryLevel c) ≠ ⊥) (h : IsSubquotientOf ρ τ)
    (h' : IsSubquotientOf (unitaryPrincipalSeries c ξ').representation τ) :
    unitarySatakeCharacter c hp ξ = unitarySatakeCharacter c hp ξ' := by
  obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hτ
  let v : fixedVectors τ (unitaryLevel c) := ⟨y, hy⟩
  have hv : v ≠ 0 := fun hzero => hy₀ (congrArg Subtype.val hzero)
  ext a
  have he := (unitarySatakeCharacter_act_subquotient c hp ξ hξ h a v).symm.trans
    (unitarySatakeCharacter_act_subquotient c hp ξ' hξ' h' a v)
  exact smul_left_injective ℂ hv he

end Langlands.Shimura.CentralSimpleUnitaryData
