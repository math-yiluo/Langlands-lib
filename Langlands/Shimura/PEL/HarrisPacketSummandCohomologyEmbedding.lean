import Langlands.Shimura.PEL.HarrisPacketSummandRealization
import Langlands.Shimura.PEL.HarrisPacketCohomologyReduction
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyDegree
import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients

/-! # The inclusion of a Harris summand in relative cohomology -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.FiniteVectors

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

variable (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

local notation "Wₛ" => harrisSummandClosure P S
local notation "κ" => restrictCompactAction P.compactAction S hK
local notation "δ" => restrictLieAction P.lie S hL

local instance : CompleteSpace Wₛ :=
  (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe

include hP hχ hK hL in
private theorem starProjection_commutes_normalized (g : G) (hg : multiplier σ (normalized σ g).val = 1)
    (x : P.Space) :
    (Wₛ).starProjection (P.action g x) = P.action g ((Wₛ).starProjection x) := by
  let z := scalarCentral σ (scale σ g)
  have he (y : P.Space) : P.action g y = (χ z : ℂ) • P.action (normalized σ g).val y := calc
    P.action g y = P.action (z.val * (normalized σ g).val) y :=
      congrArg (fun a : G => P.action a y) (scalarPoint_mul_normalized σ g).symm
    _ = _ := by
      rw [map_mul, mul_apply_eq_comp]
      exact hχ z _
  rw [he x, he ((Wₛ).starProjection x), map_smul,
    (harrisSummandClosure_projection P hP hχ S hK hL).2 _ hg]

private def harrisSummandProjectionLinear : P.finitePart.toSubmodule →ₗ[ℂ] S := by
  let B := (Wₛ).starProjection
  let α := normCompactRepresentation K∞ P.action
  let T : α.IntertwiningMap α :=
    B.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun k x =>
      starProjection_commutes_normalized P hP hχ S hK hL k.val
        (normalized_mem_harrisCompactFactor D C k).2 x
  let p := (B.toLinearMap.comp P.finitePart.toSubmodule.subtype).codRestrict
    P.finitePart.toSubmodule fun x => (show IsFiniteVector α x.val from x.prop).map T
  exact p.codRestrict S fun x =>
    ((harrisSummandClosure_projection P hP hχ S hK hL).1 (p x)).mp ((Wₛ).starProjection_apply_mem x)

local notation "B" => (Wₛ).starProjection
local notation "p" => harrisSummandProjectionLinear P hP hχ S hK hL

include hP hχ hK hL in
private theorem harrisSummandProjection_lie (X : 𝔤) (x : P.finitePart.toSubmodule) :
    p (P.lie X x) = δ X (p x) := by
  have hreal (Y : D.realLieAlgebra) : p (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) x) =
      δ ((1 : ℂ) ⊗ₜ[ℝ] Y) (p x) := by
    apply Subtype.ext
    apply Subtype.ext
    let γ (t : ℝ) := D.pointsExp C (t • Y)
    have hν (t : ℝ) : multiplier σ (normalized σ (γ t)).val = 1 := by
      have hpos : 0 < (multiplier σ (γ t) : ℝ) := Real.exp_pos _
      have hr : scale σ (γ t) ^ 2 = multiplier σ (γ t) := by
        apply Units.ext
        change (Real.sqrt |(multiplier σ (γ t) : ℝ)|) ^ 2 = _
        rw [abs_of_pos hpos, Real.sq_sqrt hpos.le]
      change multiplier σ ((scalarPoint σ (scale σ (γ t)))⁻¹ * γ t) = 1
      rw [map_mul, map_inv, multiplier_scalarPoint, hr, inv_mul_cancel]
    have hd := ((B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (P.differentiates Y x)
    change HasDerivAt (fun t : ℝ => B (P.action (γ t) x.val)) _ 0 at hd
    have e : (fun t : ℝ => P.action (γ t) (B x.val)) =
        fun t : ℝ => B (P.action (γ t) x.val) :=
      funext fun t => (starProjection_commutes_normalized P hP hχ S hK hL _ (hν t) _).symm
    rw [← e] at hd
    exact hd.unique (P.differentiates Y (p x).val)
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
    have hz : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [hz, map_smul, LinearMap.smul_apply, hreal]
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']

/-- Inclusion of a stable compact-finite submodule as an intertwiner. -/
def harrisSummandInclusion :
    coefficientIntertwiners κ δ P.compactAction P.lie :=
  ⟨S.subtype, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Orthogonal projection onto the closure restricts to a retraction of the compact-finite
inclusion that intertwines the compact and Lie actions. -/
def harrisSummandProjection :
    coefficientIntertwiners P.compactAction P.lie κ δ :=
  ⟨p, mem_coefficientIntertwiners.mpr ⟨fun k x => by
    apply Subtype.ext
    apply Subtype.ext
    exact starProjection_commutes_normalized P hP hχ S hK hL k.val
      (normalized_mem_harrisCompactFactor D C k).2 x.val,
    harrisSummandProjection_lie P hP hχ S hK hL⟩⟩

include hP hχ in
theorem harrisSummandProjection_comp_inclusion :
    (harrisSummandProjection P hP hχ S hK hL).val.comp
      (harrisSummandInclusion P S hK hL).val = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  apply Submodule.starProjection_eq_self_iff.mpr
  exact ((harrisSummandClosure_projection P hP hχ S hK hL).1 x.val).mpr x.prop

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "ξK" => D.coefficientKRepresentation C ρ
local notation "ξ" => D.coefficientLie ρ
local notation "Q" => D.archimedeanPair C
local notation "TS" => ↥S ⊗[ℂ] (ℂ ⊗[L] W)
local notation "TP" => ↥P.finitePart.toSubmodule ⊗[ℂ] (ℂ ⊗[L] W)

/-- The cohomology map induced by inclusion of a stable summand. -/
def harrisSummandCohomologyMap (q : ℕ) :
    (Q).tensorCohomology κ δ ξK ξ q →ₗ[ℂ] relativeCohomology D C ρ P q :=
  (Q).cohomologyMap (tensorRightCoefficientIntertwiners ξK ξ (harrisSummandInclusion P S hK hL)) q

set_option backward.isDefEq.respectTransparency true in
include hP hχ in
theorem injective_harrisSummandCohomologyMap (q : ℕ) :
    Function.Injective (harrisSummandCohomologyMap P S hK hL ρ q) := by
  let i := harrisSummandInclusion P S hK hL
  let r := harrisSummandProjection P hP hχ S hK hL
  let it : coefficientIntertwiners ((κ).tprod ξK) (lieTensorRepresentation δ ξ)
      (P.compactAction.tprod ξK) (lieTensorRepresentation P.lie ξ) :=
    tensorRightCoefficientIntertwiners ξK ξ i
  let rt : coefficientIntertwiners (P.compactAction.tprod ξK) (lieTensorRepresentation P.lie ξ)
      ((κ).tprod ξK) (lieTensorRepresentation δ ξ) :=
    tensorRightCoefficientIntertwiners ξK ξ r
  have he : rt.val.comp it.val = LinearMap.id :=
    tensorRightCoefficientIntertwiners_retraction ξK ξ i r
      (harrisSummandProjection_comp_inclusion P hP hχ S hK hL)
  have hinj := (Q).cohomologyMap_injective_of_retraction (V := TS) (W := TP)
    (ρV := (κ).tprod ξK) (πV := lieTensorRepresentation δ ξ)
    (ρW := P.compactAction.tprod ξK) (πW := lieTensorRepresentation P.lie ξ) it rt he q
  exact hinj

include hP hχ in
/-- The tensor cohomology of a stable summand is finite-dimensional. -/
theorem finiteDimensional_harrisSummandCohomology [FiniteDimensional L W] (q : ℕ) :
    FiniteDimensional ℂ ((Q).tensorCohomology κ δ ξK ξ q) := by
  have := finiteDimensional_relativeCohomology D C ρ P q
  exact Module.Finite.of_injective (harrisSummandCohomologyMap P S hK hL ρ q)
    (injective_harrisSummandCohomologyMap P hP hχ S hK hL ρ q)

include hP hχ in
/-- The tensor cohomology of a stable summand vanishes above the tangent dimension. -/
theorem subsingleton_harrisSummandCohomology_of_degree {q : ℕ} (hq : 2 * (n - 1) < q) :
    Subsingleton ((Q).tensorCohomology κ δ ξK ξ q) := by
  have := subsingleton_relativeCohomology_of_degree D C ρ P hq
  exact (injective_harrisSummandCohomologyMap P hP hχ S hK hL ρ q).subsingleton

end Langlands.Shimura.KottwitzReal
