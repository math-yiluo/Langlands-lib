import Langlands.Representation.RealReductive.Instances.Similitude
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeLie
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeAdmissibility
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeTempered
import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair
import Langlands.Shimura.Unitary.SimilitudeSmoothFunctions

/-!
# The bridge between the Harris similitude group and the linear real reductive class

`harrisSimilitude D C` realizes the real points `G` of `D.rationalInvolution` as a real
reductive group with Cartan involution, maximal compact subgroup `K`, split component `A` and
Lie algebra. The Harris representation theory (`RealRepresentation D C`) uses instead the
stabilizer `K∞ = D.archimedeanCentralizer C` of the Kottwitz homomorphism, the pair
`D.archimedeanPair C`, the exponential `D.pointsExp C` and the smoothness predicate
`IsSmoothReal`. `HarrisSimilitudeBridgeStatement D C` combines the group clause
`HarrisSimilitudeGroupBridge`, the Lie clause `HarrisSimilitudeLieBridge`, the function clause
`HarrisSimilitudeFunctionBridge` and the representation clause
`HarrisSimilitudeRepresentationBridge`. The group and split centre are described in
Kottwitz 1992, §1 and §3, pp. 654–659.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h h'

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
local notation "K∞" => D.archimedeanCentralizer C

/- The existing comparisons include `zeroGroup_eq_normOne` (`⁰G = normOne σ`),
`mem_harrisSimilitude_splitComponent` (`A` is the
image of `positiveRealScalars` under `scalarPoint`), `harrisSimilitude_splitComponent_le_center`,
`harrisSimilitude_maximalCompact_le_normOne` (`K ≤ normOne σ`),
`normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne` (`K∞ ∩ normOne σ ≤ K`),
`finitePart_harrisSimilitude_eq` (for a character of `A`, the `K`-finite and the `K∞`-finite
vectors agree), `contMDiff_of_isSmoothReal` (`IsSmoothReal` functions are smooth for the
exponential charts), the Lie equivalences `harrisSimilitudeRealLieEquiv` and
`harrisSimilitudeComplexLieEquiv` with `harrisSimilitude_exp_eq_pointsExp`,
`harrisSimilitudeRealLieEquiv_realAdjoint`, `harrisSimilitudeComplexLieEquiv_complexAdjoint`
and `harrisSimilitude_hasDerivAt_toUnits`, admissibility from `K` to `K∞`
(`isAdmissible_harrisStabilizer`), and the Hilbert representation
`harrisHilbertRepresentation` of a `RealRepresentation`. The decomposition `G = A × normOne σ`
of `splitCentreEquiv` is `(a, g) ↦ scalarPoint a * g`, the multiplication map of the product
decomposition of the split component and the zero group. -/

/-- The group clause: the split component `A` lies in `K∞`, `K∞ = A · (K∞ ∩ K)`, and
`K∞ ∩ K` has index one or two in `K`. (`Subgroup.relIndex` is `0` for an infinite index,
whence the lower bound.) -/
def HarrisSimilitudeGroupBridge : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  (harrisSimilitude D C).splitComponent ≤ K∞ ∧
  (∀ k ∈ K∞, ∃ a ∈ (harrisSimilitude D C).splitComponent,
    ∃ c ∈ K∞ ⊓ (harrisSimilitude D C).maximalCompact, k = a * c) ∧
  0 < (K∞ ⊓ (harrisSimilitude D C).maximalCompact).relIndex
    (harrisSimilitude D C).maximalCompact ∧
  (K∞ ⊓ (harrisSimilitude D C).maximalCompact).relIndex
    (harrisSimilitude D C).maximalCompact ≤ 2

/-- The Lie clause, for the complex graph equivalence
`eC = harrisSimilitudeComplexLieEquiv D C`: it matches the real forms; the complex Lie algebra
of `K∞` is `𝔨_ℂ + 𝔞_ℂ`, where `𝔞` consists of the `Y` with `exp (t • Y)` in the split
component for every real `t`; and on `K∞ ∩ K` it intertwines the adjoint actions and matches
the tangent curves of the two pairs. -/
def HarrisSimilitudeLieBridge : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let eC := harrisSimilitudeComplexLieEquiv D C
  (∀ x, x ∈ (D.archimedeanPair C).realForm ↔
    eC x ∈ (harrisSimilitude D C).harishChandraPair.realForm) ∧
  (∀ x, x ∈ (D.archimedeanPair C).kAlgebra ↔
    ∃ y ∈ (harrisSimilitude D C).harishChandraPair.kAlgebra,
      ∃ (c : ℂ) (Y : (harrisSimilitude D C).lieAlgebra),
        (∀ t : ℝ, (harrisSimilitude D C).exp (t • Y) ∈ (harrisSimilitude D C).splitComponent) ∧
        eC x = y + c ⊗ₜ[ℝ] Y) ∧
  (∀ (k : G) (hK : k ∈ (harrisSimilitude D C).maximalCompact) (hKinf : k ∈ K∞) x,
    eC ((D.archimedeanPair C).ad ⟨k, hKinf⟩ x) =
      (harrisSimilitude D C).harishChandraPair.ad ⟨k, hK⟩ (eC x)) ∧
  (∀ (γ : ℝ → G) (hK : ∀ t, γ t ∈ (harrisSimilitude D C).maximalCompact)
    (hKinf : ∀ t, γ t ∈ K∞) x,
    (D.archimedeanPair C).IsTangent (fun t => ⟨γ t, hKinf t⟩) x ↔
      (harrisSimilitude D C).harishChandraPair.IsTangent (fun t => ⟨γ t, hK t⟩) (eC x))

/-- The function clause: smoothness for the exponential charts of `harrisSimilitude D C`
implies `IsSmoothReal` (the converse is `contMDiff_of_isSmoothReal`). -/
def HarrisSimilitudeFunctionBridge : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ f : G → ℂ,
    (letI := moduleNormedRing (SimilitudeAmbient A)
     letI := moduleNormedAlgebra (SimilitudeAmbient A)
     letI := (harrisSimilitude D C).expChartedSpace
     ContMDiff 𝓘(ℝ, (harrisSimilitude D C).lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) →
    D.rationalInvolution.IsSmoothReal f

/-- The representation clause. (i) For a Hilbert representation on which the split component
acts by a character, admissibility for `K∞` implies admissibility for `K` (the converse is
`isAdmissible_harrisStabilizer`). (ii) Every topologically irreducible Hilbert representation
on a separable space that is admissible for `K` is isometrically equivalent to the action of a
`RealRepresentation`. (iii) If the positive split centre acts on `P` by a character, the
Harish-Chandra space of its Fréchet representation consists of its `K∞`-finite vectors and
carries actions `(ρ, dπ)` satisfying `IsHarishChandraModuleOf` with
`dπ ∘ harrisSimilitudeComplexLieEquiv D C = P.lie` on these vectors. -/
def HarrisSimilitudeRepresentationBridge : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  (∀ π : HilbertRepresentation.{w, h'} G,
    (∃ chi : (harrisSimilitude D C).splitComponent →* ℂˣ,
      ∀ (a : (harrisSimilitude D C).splitComponent) (x : π.Space),
        π.action a x = (chi a : ℂ) • x) →
      Langlands.Archimedean.IsAdmissible π.action K∞ →
        Langlands.Archimedean.IsAdmissible π.action (harrisSimilitude D C).maximalCompact) ∧
  (∀ π : HilbertRepresentation.{w, h'} G, TopologicalSpace.SeparableSpace π.Space →
    π.IsIrreducible →
    Langlands.Archimedean.IsAdmissible π.action (harrisSimilitude D C).maximalCompact →
    ∃ (P : RealRepresentation.{u, v, w, h} D C) (e : π.Space ≃ₗᵢ[ℂ] P.Space),
      ∀ (g : G) (x : π.Space), e (π.action g x) = P.action g (e x)) ∧
  ∀ P : RealRepresentation.{u, v, w, h} D C,
    (∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : P.Space),
      P.action (scalarPoint D.rationalInvolution r.val) x = (ψ r : ℂ) • x) →
    let π := (harrisHilbertRepresentation D C P).toFrechet
    (∀ x : P.Space,
      x ∈ harishChandraSpace (harrisSimilitude D C) π ↔ x ∈ P.finitePart.toSubmodule) ∧
    ∃ (ρ : Representation ℂ (harrisSimilitude D C).maximalCompact
        (harishChandraSpace (harrisSimilitude D C) π))
      (dπ : (harrisSimilitude D C).complexLieAlgebra →ₗ⁅ℂ⁆
        Module.End ℂ (harishChandraSpace (harrisSimilitude D C) π)),
      IsHarishChandraModuleOf (harrisSimilitude D C) π ρ dπ ∧
      ∀ (z : D.complexLieAlgebra) (x : harishChandraSpace (harrisSimilitude D C) π)
        (hx : (x.1 : P.Space) ∈ P.finitePart.toSubmodule),
        ((dπ (harrisSimilitudeComplexLieEquiv D C z) x).1 : P.Space) =
          (P.lie z ⟨x.1, hx⟩ : P.Space)

/-- The bridge between the Harris similitude group and its real reductive realization
`harrisSimilitude D C`: the group, Lie, function and representation clauses. -/
def HarrisSimilitudeBridgeStatement : Prop :=
  HarrisSimilitudeGroupBridge D C ∧ HarrisSimilitudeLieBridge D C ∧
    HarrisSimilitudeFunctionBridge D C ∧ HarrisSimilitudeRepresentationBridge.{u, v, w, h, h'} D C

end Langlands.RealReductive.Bridge
