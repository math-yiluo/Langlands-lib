import Langlands.Representation.RealReductive.Bridge.SimilitudeIdentityComponent
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterReduction
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-!
# The diagonal torus and the restricted Harris summand on the identity component

Data on the identity component `G⁰` of the Harris similitude group, with its linear real
reductive structure `R° = (harrisSimilitude D C).identityComponent`, whose group `⁰G°` is the
multiplier-one subgroup `H = ker ν` (`harrisIdentityComponentZeroGroupEquiv`), and with the
real reductive structure `S° = R°.zeroReductive` on `⁰G°`:

* `harrisAmbientMatrices D C`: the matrices at the real places of the first coordinate of the
  ambient algebra `(ℝ ⊗[ℚ] A) × ℝ`, by the real matrix splitting `D.realMatrixEquiv C`;
* `harrisIdentityComponentTorus D C`: the Lie subalgebra of the Lie algebra of `S°` of the
  elements whose matrices are diagonal at every real place;
* `IsHarrisTorusWeight D C lam lamH`: a linear form `lam` on that subalgebra is given by the
  coordinate weight `lamH : I → Fin n → ℝ`, that is
  `lam Y = Σ_{τ, c} lamH τ c · Y_{τ, c c}` for the diagonal entries `Y_{τ, c c}` of the
  matrices of `Y`;
* `harrisIdentityComponentRepresentation P hP hχ S hK hL`: the action of `G⁰` on the Hilbert
  closure `W = harrisSummandClosure P S` of an irreducible `(𝔤, K)`-summand `S` of a Harris
  representation `P` with a central character; `W` is `G⁰`-stable because every element of
  `G⁰` is a positive real scalar times an element of `H`;
* `harrisIdentityComponentZeroRepresentation`: its restriction to `⁰G°`;
* `harrisIdentityComponentZeroMeasure D C μ`: the Haar measure on `⁰G°` transported from the
  restriction to `H` of a Haar measure `μ` on the norm-one section `|ν| = 1`.
-/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G⁰" => Subgroup.connectedComponentOfOne G
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)

/-! ## The diagonal torus -/

/-- The matrices at the real places of the first coordinate of `(ℝ ⊗[ℚ] A) × ℝ`, by the real
matrix splitting `D.realMatrixEquiv C`. -/
def harrisAmbientMatrices :
    SimilitudeAmbient A →ₐ[ℝ] (I → Matrix (Fin n) (Fin n) ℂ) :=
  (D.realMatrixEquiv C).toAlgHom.comp (SimilitudeAmbient.fst (A := A))

variable [Module.Finite ℚ A]

local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" =>
  (harrisSimilitude D C).identityComponent.zeroReductive (isInnerType_harrisIdentityComponent D C)

/-- **The diagonal torus**: the Lie subalgebra of the Lie algebra of
`S° = R°.zeroReductive`, the real reductive structure on `⁰G° ≃ H`, consisting of the elements
whose matrices (`harrisAmbientMatrices`) are diagonal at every real place. It is closed under
brackets since diagonal matrices commute. -/
def harrisIdentityComponentTorus : LieSubalgebra ℝ (S°).lieAlgebra where
  carrier := {Y | ∀ τ, (harrisAmbientMatrices D C (Y : SimilitudeAmbient A) τ).IsDiag}
  add_mem' {Y Z} hY hZ τ := by
    show (harrisAmbientMatrices D C ((Y : SimilitudeAmbient A) + (Z : SimilitudeAmbient A))
      τ).IsDiag
    rw [map_add, Pi.add_apply]
    exact (hY τ).add (hZ τ)
  zero_mem' τ := by
    show (harrisAmbientMatrices D C (0 : SimilitudeAmbient A) τ).IsDiag
    rw [map_zero, Pi.zero_apply]
    exact Matrix.isDiag_zero
  smul_mem' r Y hY τ := by
    show (harrisAmbientMatrices D C (r • (Y : SimilitudeAmbient A)) τ).IsDiag
    rw [map_smul, Pi.smul_apply]
    exact (hY τ).smul r
  lie_mem' {Y Z} hY hZ τ := by
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, map_sub, map_mul,
      map_mul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, ← (hY τ).diagonal_diag,
      ← (hZ τ).diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_sub]
    exact Matrix.isDiag_diagonal _

/-- A linear form `lam` on the diagonal torus is given by the coordinate weight
`lamH : I → Fin n → ℝ`: `lam Y = Σ_{τ, c} lamH τ c · Y_{τ, c c}`, where `Y_{τ, c c}` is the
`c`-th diagonal entry of the matrix of `Y` at the real place `τ`. For `Y` with diagonal
entries `i θ_{τ, c}` this gives the identity `exp (lam Y) = exp (i Σ_{τ, c} lamH τ c θ_{τ, c})`
on the Lie algebra. The coefficients are arbitrary reals; only for an integral coordinate
weight does `exp Y ↦ exp (lam Y)` descend to a character of the diagonal torus, the monomial
`harrisTorusCharacter lamH` at the diagonal entries. -/
def IsHarrisTorusWeight [Fintype I] (lam : harrisIdentityComponentTorus D C →ₗ[ℝ] ℂ)
    (lamH : I → Fin n → ℝ) : Prop :=
  ∀ Y : harrisIdentityComponentTorus D C,
    lam Y = ∑ τ, ∑ c, (lamH τ c : ℂ) *
      harrisAmbientMatrices D C (((Y : (S°).lieAlgebra)) : SimilitudeAmbient A) τ c c

/-! ## The restricted Harris summand -/

section Representation

variable {D C}

/-- Every element of `G⁰` maps the Hilbert closure of a stable compact-finite subspace into
itself: it is a positive real scalar, which acts by the central character, times an element of
`H = ker ν`, whose action commutes with the orthogonal projection onto the closure. -/
theorem action_mem_harrisSummandClosure_of_mem_connectedComponentOfOne
    (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)
    {g : G} (hg : g ∈ G⁰) {x : P.Space} (hx : x ∈ harrisSummandClosure P S) :
    P.action g x ∈ harrisSummandClosure P S := by
  have hpos : 0 < ((multiplier σ g : ℝˣ) : ℝ) :=
    multiplier_pos_of_mem_connectedComponentOfOne σ hg
  let r : ℝˣ := Units.mk0 (Real.sqrt ((multiplier σ g : ℝˣ) : ℝ))
    (Real.sqrt_pos.mpr hpos).ne'
  let k : G := (scalarPoint σ r)⁻¹ * g
  have hk : multiplier σ k = 1 := by
    apply Units.ext
    simp only [k, r, map_mul, map_inv, multiplier_scalarPoint, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0,
      Real.sq_sqrt hpos.le, Units.val_one]
    exact inv_mul_cancel₀ hpos.ne'
  have hkx : P.action k x ∈ harrisSummandClosure P S := by
    let : CompleteSpace (harrisSummandClosure P S) :=
      (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
    have h := (harrisSummandClosure_projection P hP hχ S hK hL).2 k hk x
    rw [Submodule.starProjection_eq_self_iff.mpr hx] at h
    exact Submodule.starProjection_eq_self_iff.mp h
  have hgk : g = (scalarCentral σ r : G) * k := (mul_inv_cancel_left _ _).symm
  rw [hgk, map_mul]
  change P.action (scalarCentral σ r : G) (P.action k x) ∈ _
  have hz := hχ (scalarCentral σ r) (P.action k x)
  change P.action (scalarCentral σ r : G) (P.action k x) = _ at hz
  rw [hz]
  exact Submodule.smul_mem _ _ hkx

/-- **The restricted Harris summand**: the action of the identity component `G⁰` on the
Hilbert closure `W = harrisSummandClosure P S` of a stable compact-finite subspace `S` of a
Harris representation `P` with a central character, by the operators of `P`. -/
def harrisIdentityComponentRepresentation
    (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S) :
    HilbertRepresentation.{w, h} G⁰ :=
  letI : CompleteSpace (harrisSummandClosure P S) :=
    (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
  { Space := harrisSummandClosure P S
    action := invariantSubmoduleRepresentation (P.action.comp G⁰.subtype)
      (harrisSummandClosure P S) fun g x =>
        action_mem_harrisSummandClosure_of_mem_connectedComponentOfOne P hP hχ S hK hL g.2 x.2
    continuous_action := isContinuousRepresentation_invariantSubmodule _ _ _
      (P.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)) }

/-- The restriction of the restricted Harris summand to `⁰G° ≃ H`, on the same space. -/
def harrisIdentityComponentZeroRepresentation
    (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S) :
    HilbertRepresentation.{w, h} (R°).zeroGroup where
  Space := (harrisIdentityComponentRepresentation P hP hχ S hK hL).Space
  action := (harrisIdentityComponentRepresentation P hP hχ S hK hL).action.comp
    (R°).zeroGroup.subtype
  continuous_action := (harrisIdentityComponentRepresentation P hP hχ S hK hL).continuous_action.comp
    (continuous_subtype_val.prodMap continuous_id)

end Representation

/-! ## The Haar measure on `⁰G°` -/

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩
private local instance : MeasurableSpace (harrisSimilitude D C).identityComponent.zeroGroup := borel _
private local instance : BorelSpace (harrisSimilitude D C).identityComponent.zeroGroup := ⟨rfl⟩

/-- The measure on `⁰G°` transported, along `⁰G° ≃ H` (`harrisIdentityComponentZeroGroupEquiv`),
from the restriction of a measure `μ` on the norm-one section `|ν| = 1` to its open subgroup
`H = ker ν`. -/
def harrisIdentityComponentZeroMeasure (μ : Measure G₁) : Measure (R°).zeroGroup :=
  Measure.map (harrisIdentityComponentZeroGroupEquiv D C).symm
    (μ.comap (harrisMultiplierOneInclusion D))

/-- The transported measure of a Haar measure is a Haar measure. -/
theorem isHaarMeasure_harrisIdentityComponentZeroMeasure (μ : Measure G₁) [μ.IsHaarMeasure] :
    (harrisIdentityComponentZeroMeasure D C μ).IsHaarMeasure := by
  have := isHaarMeasure_comap_harrisMultiplierOneInclusion D μ
  exact (harrisIdentityComponentZeroGroupEquiv D C).symm.isHaarMeasure_map _

end Langlands.RealReductive.Bridge
