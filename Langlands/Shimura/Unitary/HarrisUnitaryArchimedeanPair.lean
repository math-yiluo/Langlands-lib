import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Matrix
import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.AdelicLocalInclusion
import Langlands.Shimura.Unitary.GroupSchemeBaseChange

/-!
# The pair `(𝔤, K₀,∞)` of the unitary group of a Harris datum

Let `σ = harrisArchimedeanInvolution n I d` be the involution `X ↦ (J_i X_i^* J_i)_i` of
`∏_{i ∈ I} M_n(ℂ)`, with `J_d = diag(1, …, 1, -1)` for `n ≥ 1` at the distinguished index `d`
and `J_i = 1` elsewhere. Its unitary group `σ.unitary = U(n - 1, 1) × ∏_{i ≠ d} U(n)` is the Library's matrix
model of the real points `G₀(ℝ)` of the unitary group of a Harris datum
(`CentralSimpleUnitaryData.unitaryArchimedeanChartEquiv`). Its complexified Lie algebra is
`∏_{i ∈ I} 𝔤𝔩_n(ℂ)` (`HarrisUnitaryLieAlgebra n I`), with real form `harrisUnitaryRealForm n I d`.

This file defines:

* `harrisUnitaryAd`: the adjoint action `Ad(g) X = g X g⁻¹` of `σ.unitary` on `∏ 𝔤𝔩_n(ℂ)`;
* `harrisUnitaryK n I d`: the maximal compact subgroup `K₀,∞ = U(n - 1) × U(1) × ∏_{i ≠ d} U(n)`
  of the elements whose component at `d` commutes with `J_d`, and its complexified Lie algebra
  `harrisUnitaryKAlgebra n I d`;
* `harrisUnitaryPair n I d`: the pair `(𝔤, K₀,∞)` as a `HarishChandraPair`, with tangent curves
  the curves in `K₀,∞` that are differentiable at `0` entrywise;
* `harrisUnitaryTensorCohomology`: `H^q(𝔤, K₀,∞; V ⊗ W)` for a `(𝔤, K₀,∞)`-module on `V` and a
  representation of `σ.unitary` on `W` with a representation of `𝔤`;
* `CentralSimpleUnitaryData.unitaryArchimedeanAdelic` and
  `CentralSimpleUnitaryData.IsUnitaryArchimedeanEmbedding`: a `(𝔤, K₀,∞)`-module mapped injectively
  and equivariantly into a subrepresentation of the `L²` of `G₀(ℚ)\G₀(𝔸)` at the
  archimedean place, through the charts of a Harris datum. In the descent application
  the subrepresentation is closed.

See `HarrisUnitaryArchimedeanPair.md`.
-/

noncomputable section

open CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe v uV uW

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HarrisUnitaryLieAlgebra

variable {n : ℕ} {I : Type v}

/-- `X ↦ X` from `∏_{i ∈ I} M_n(ℂ)` to the associative algebra of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`, as a
monoid homomorphism. -/
def mkMonoidHom : (I → Matrix (Fin n) (Fin n) ℂ) →* HarrisUnitaryLieAlgebra n I where
  toFun := mk
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem mkMonoidHom_apply (X : I → Matrix (Fin n) (Fin n) ℂ) :
    mkMonoidHom X = mk X := rfl

@[simp] theorem matrices_sub (X Y : HarrisUnitaryLieAlgebra n I) :
    (X - Y).matrices = X.matrices - Y.matrices := rfl

end HarrisUnitaryLieAlgebra

variable (n : ℕ) (I : Type v) [DecidableEq I] (d : I)

/-! ## The adjoint action -/

/-- `g ↦ g`, a unit of the associative algebra of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. -/
def harrisUnitaryLieUnit :
    (harrisArchimedeanInvolution n I d).unitary →* (HarrisUnitaryLieAlgebra n I)ˣ :=
  (Units.map HarrisUnitaryLieAlgebra.mkMonoidHom).comp
    (harrisArchimedeanInvolution n I d).unitary.subtype

/-- The adjoint action `Ad(g) X = g X g⁻¹` of `σ.unitary` on `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. -/
def harrisUnitaryAd :
    Representation ℂ (harrisArchimedeanInvolution n I d).unitary (HarrisUnitaryLieAlgebra n I)
    where
  toFun g := LinearMap.mulLeft ℂ (harrisUnitaryLieUnit n I d g : HarrisUnitaryLieAlgebra n I) ∘ₗ
    LinearMap.mulRight ℂ (↑(harrisUnitaryLieUnit n I d g)⁻¹ : HarrisUnitaryLieAlgebra n I)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    simp [mul_assoc]

theorem harrisUnitaryAd_apply (g : (harrisArchimedeanInvolution n I d).unitary)
    (X : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryAd n I d g X =
      (harrisUnitaryLieUnit n I d g : HarrisUnitaryLieAlgebra n I) * X *
        (↑(harrisUnitaryLieUnit n I d g)⁻¹ : HarrisUnitaryLieAlgebra n I) := by
  simp [harrisUnitaryAd, mul_assoc]

@[simp] theorem matrices_harrisUnitaryAd (g : (harrisArchimedeanInvolution n I d).unitary)
    (X : HarrisUnitaryLieAlgebra n I) :
    (harrisUnitaryAd n I d g X).matrices =
      ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) * X.matrices *
        ((g⁻¹ : (harrisArchimedeanInvolution n I d).unitary) :
          (I → Matrix (Fin n) (Fin n) ℂ)ˣ) := by
  rw [harrisUnitaryAd_apply, ← map_inv]
  rfl

theorem harrisUnitaryAd_lie (g : (harrisArchimedeanInvolution n I d).unitary)
    (X Y : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryAd n I d g ⁅X, Y⁆ = ⁅harrisUnitaryAd n I d g X, harrisUnitaryAd n I d g Y⁆ := by
  simp only [harrisUnitaryAd_apply, HarrisUnitaryLieAlgebra.lie_def, mul_sub, sub_mul,
    mul_assoc, Units.inv_mul_cancel_left]

/-! ## The maximal compact subgroup `K₀,∞` and its Lie algebra -/

/-- The elements of `σ.unitary` whose component at `d` commutes with `J_d`. For `n ≥ 1` this is
the maximal compact subgroup `K₀,∞ = U(n - 1) × U(1) × ∏_{i ≠ d} U(n)`. -/
def harrisUnitaryK : Subgroup (harrisArchimedeanInvolution n I d).unitary where
  carrier := {g | ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d *
      signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      I → Matrix (Fin n) (Fin n) ℂ) d}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, Units.val_one, Pi.one_apply, one_mul,
      mul_one]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, Pi.mul_apply] at hg hh ⊢
    rw [mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    set u : (I → Matrix (Fin n) (Fin n) ℂ)ˣ := (g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ)
    have hinv : ((g⁻¹ : (harrisArchimedeanInvolution n I d).unitary) :
        (I → Matrix (Fin n) (Fin n) ℂ)ˣ) = u⁻¹ := rfl
    rw [hinv]
    have h1 : (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d * (u : I → Matrix (Fin n) (Fin n) ℂ) d =
        1 := by
      rw [← Pi.mul_apply, Units.inv_mul]
      rfl
    have h2 : (u : I → Matrix (Fin n) (Fin n) ℂ) d * (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d =
        1 := by
      rw [← Pi.mul_apply, Units.mul_inv]
      rfl
    calc (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d * signatureMatrix n (n - 1)
        = (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d * signatureMatrix n (n - 1) *
            ((u : I → Matrix (Fin n) (Fin n) ℂ) d *
              (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d) := by rw [h2, mul_one]
      _ = (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d *
            (signatureMatrix n (n - 1) * (u : I → Matrix (Fin n) (Fin n) ℂ) d) *
              (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d := by simp only [mul_assoc]
      _ = (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d *
            ((u : I → Matrix (Fin n) (Fin n) ℂ) d * signatureMatrix n (n - 1)) *
              (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d := by rw [hg]
      _ = signatureMatrix n (n - 1) * (↑u⁻¹ : I → Matrix (Fin n) (Fin n) ℂ) d := by
        rw [← mul_assoc, h1, one_mul]

/-- An element of `K₀,∞` commutes at `d` with `J_d`. -/
theorem harrisUnitaryK_commute {k : (harrisArchimedeanInvolution n I d).unitary}
    (hk : k ∈ harrisUnitaryK n I d) :
    ((k : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d *
        signatureMatrix n (n - 1) =
      signatureMatrix n (n - 1) *
        ((k : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d :=
  hk

/-- The complexified Lie algebra `𝔨 = {X | X_d J_d = J_d X_d}` of `K₀,∞`. For `n ≥ 1` this is
`𝔤𝔩_{n-1}(ℂ) × 𝔤𝔩_1(ℂ) × ∏_{i ≠ d} 𝔤𝔩_n(ℂ)`. -/
def harrisUnitaryKAlgebra : LieSubalgebra ℂ (HarrisUnitaryLieAlgebra n I) where
  carrier := {X | X.matrices d * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * X.matrices d}
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) ℂ) * _ = _ * 0
    simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    change (X.matrices d + Y.matrices d) * _ = _ * (X.matrices d + Y.matrices d)
    rw [add_mul, mul_add, hX, hY]
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change (c • X.matrices d) * _ = _ * (c • X.matrices d)
    rw [Matrix.smul_mul, Matrix.mul_smul, hX]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [HarrisUnitaryLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, sub_mul,
      mul_sub, mul_assoc, hY, ← mul_assoc, hX, mul_assoc (Y.matrices d), hX, ← mul_assoc, hY,
      mul_assoc, mul_assoc]

omit [DecidableEq I] in
theorem mem_harrisUnitaryKAlgebra (X : HarrisUnitaryLieAlgebra n I) :
    X ∈ harrisUnitaryKAlgebra n I d ↔
      X.matrices d * signatureMatrix n (n - 1) = signatureMatrix n (n - 1) * X.matrices d :=
  Iff.rfl

theorem harrisUnitaryAd_mem_kAlgebra (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I)
    (hX : X ∈ harrisUnitaryKAlgebra n I d) :
    harrisUnitaryAd n I d k X ∈ harrisUnitaryKAlgebra n I d := by
  have hk := harrisUnitaryK_commute n I d k.property
  have hk' := harrisUnitaryK_commute n I d (inv_mem k.property)
  rw [mem_harrisUnitaryKAlgebra] at hX ⊢
  rw [matrices_harrisUnitaryAd, Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc,
    hk', ← mul_assoc (X.matrices d), hX, mul_assoc, ← mul_assoc, hk]
  simp only [mul_assoc]

/-! ## The pair -/

/-- The pair `(𝔤, K₀,∞)` of the unitary group `σ.unitary`: the complex Lie algebra
`∏_{i ∈ I} 𝔤𝔩_n(ℂ)`, the subgroup `K₀,∞`, its complexified Lie algebra, the real form
`𝔤₀ = harrisUnitaryRealForm n I d`, the adjoint action, and tangent curves the curves in
`K₀,∞` through `1` whose matrix entries are differentiable at `0` with the entries of the
tangent vector as derivatives. -/
def harrisUnitaryPair :
    Archimedean.HarishChandraPair (harrisUnitaryK n I d) (HarrisUnitaryLieAlgebra n I) where
  kAlgebra := harrisUnitaryKAlgebra n I d
  realForm := harrisUnitaryRealForm n I d
  ad := (harrisUnitaryAd n I d).comp (harrisUnitaryK n I d).subtype
  ad_lie k X Y := harrisUnitaryAd_lie n I d k X Y
  ad_mem_kAlgebra k X hX := harrisUnitaryAd_mem_kAlgebra n I d k X hX
  IsTangent curve X :=
    IsHarrisUnitaryTangent (fun t => (curve t : (harrisArchimedeanInvolution n I d).unitary)) X

variable {n I d}

/-- `HarishChandraPair.tensorCohomology` of `harrisUnitaryPair` for `(ρ, π)` on `V` and, on
`W`, the restriction to `K₀,∞` of a representation `ξK` of `σ.unitary` with a representation
`ξ` of `𝔤`. It is the relative cohomology `H^q(𝔤, K₀,∞; V ⊗ W)` when `(ρ, π)` is a
`(𝔤, K₀,∞)`-module and `ξ` is the differential of the finite-dimensional representation `ξK`
(`IsHarrisUnitaryDifferential ξK ξ`). -/
abbrev harrisUnitaryTensorCohomology {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (harrisUnitaryK n I d) V)
    (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W)
    (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ) : Type _ :=
  (harrisUnitaryPair n I d).tensorCohomology ρ π (ξK.comp (harrisUnitaryK n I d).subtype) ξ q

/-! ## Archimedean components of subrepresentations of the `L²` of `G₀` -/

namespace CentralSimpleUnitaryData

open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {m : ℕ} (D : CentralSimpleUnitaryData E K A m)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution m Φ)

/-- The matrix model `∏_τ U(p_τ, q_τ)` of `G₀(ℝ)`, for `G₀ = D.rationalUnitaryGroupScheme`,
mapped into the adelic points `G₀(𝔸)` at the archimedean place of `ℚ`, through the charts of
`C`. -/
def unitaryArchimedeanAdelic :
    (harrisArchimedeanInvolution m (E →+* ℝ) C.distinguished).unitary →*
      AdelicGroupPoints ℚ D.rationalUnitaryGroupScheme :=
  (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace)).comp
    (D.unitaryArchimedeanChartEquiv C).symm.toMonoidHom

variable (hCST : CentralSplitTorusCharacterStatement.{0})
  (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)

/-- **The `(𝔤, K₀,∞)`-module `(ρ, π)` occurs in `T₀` at the archimedean place, through `emb`.**
Here `T₀` is a subrepresentation of the right regular representation `R` of `G₀(𝔸)` on
`L²(G₀(ℚ)\G₀(𝔸))` (`canonicalL2RightAction`), and `g ∈ σ.unitary` acts through
`unitaryArchimedeanAdelic`. The linear map `emb : V → L²` is injective with image in `T₀`, it
intertwines `ρ` with `R` on `K₀,∞`, and for every curve `c` in `σ.unitary` through `1` with
tangent vector `X` (`IsHarrisUnitaryTangent`) and every `v ∈ V`, the curve
`t ↦ R(c(t)) emb(v)` in `L²` has derivative `emb(π(X) v)` at `0`. -/
def IsUnitaryArchimedeanEmbedding
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀))
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (harrisUnitaryK m (E →+* ℝ) C.distinguished) V)
    (π : HarrisUnitaryLieAlgebra m (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (emb : V →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)) : Prop :=
  Function.Injective emb ∧ (∀ v : V, emb v ∈ T₀.toSubmodule) ∧
  (∀ (k : harrisUnitaryK m (E →+* ℝ) C.distinguished) (v : V),
    emb (ρ k v) = canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀
      (D.unitaryArchimedeanAdelic C k) (emb v)) ∧
  ∀ (c : ℝ → (harrisArchimedeanInvolution m (E →+* ℝ) C.distinguished).unitary)
    (X : HarrisUnitaryLieAlgebra m (E →+* ℝ)), IsHarrisUnitaryTangent c X → ∀ v : V,
    HasDerivAt (fun t => canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀
      (D.unitaryArchimedeanAdelic C (c t)) (emb v)) (emb (π X v)) 0

end CentralSimpleUnitaryData

end Langlands.Shimura
