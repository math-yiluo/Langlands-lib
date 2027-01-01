import Langlands.Stabilization.Ordinary.Spectral.OrbitalProduct
import Langlands.Stabilization.Ordinary.Spectral.HeightProbes

/-! An orbital criterion for the ordinary columns on an inducing height fibre. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 300000

open MeasureTheory Filter Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped CategoryTheory.MonObj Classical CompactlySupported TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral

open KernelRank CentralDatum.Level LocalHeightProduct

namespace SliceLimits

universe y o

variable {W V : Type*} {H : W → Type*} [∀ w, TopologicalSpace (H w)]
    [∀ w, MeasurableSpace (H w)] {Z : V → Type*} [∀ v, TopologicalSpace (Z v)]
    (A : W → Langlands.Endoscopy.SimultaneousTransfer.Tests)
    (e : W ≃ V) (dx : ∀ w, Measure (H w)) (p : ∀ w, C(H w, Z (e w)))
    (t : ∀ w, (A w).Test →ₗ[ℂ] C_c(H w, ℂ))

/-- Measure coordinates and the orbital normalization on actual tests, before
passing to the quotient by the common kernel of orbital evaluations. -/
structure OrbitalPresentation where
  S : W → Type*
  [meas : ∀ w, MeasurableSpace (S w)]
  ν : ∀ w, Measure (S w)
  [finite : ∀ w, SigmaFinite (ν w)]
  label : ∀ w, S w → Z (e w)
  chart : ∀ w, OrbitalCoordinates.{_,_,_,y} (dx w) (p w) (ν w) (label w)
  orbit : ∀ w, S w → (A w).Index
  scale : ∀ w, S w → ℂ
  formula : ∀ w (z : (A w).Test), ∀ᵐ r ∂ν w,
    (chart w).value (t w z) r = scale w r * (A w).orbital (orbit w r) z

attribute [instance] OrbitalPresentation.meas OrbitalPresentation.finite

namespace OrbitalPresentation

variable {A e dx p t} [Fintype V] [Fintype W] {I : Type*} [Fintype I]
    {Y : V → Type*} [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    (U : OrbitalPresentation A e dx p t) (q : ⨂[ℂ] w, (A w).Q)
    (dy : ∀ v, Measure (Y v)) (f : C_c(∀ v, Y v, ℂ)) (d : I → ℂ) (P : I → ∀ v, C(Y v, Z v))

/-- The output formula involves the joint test and the whole tensor. -/
def Matches : Prop :=
  ∃ T : ∀ i, ClassChart.{_,_,_,o} (Measure.pi dy) (rightParameter e P i) (Measure.pi U.ν)
      (fun r w => U.label w (r w)),
    ∀ᵐ r ∂Measure.pi U.ν, (∏ w, U.scale w (r w)) *
      evaluate (fun w => (A w).eval (U.orbit w (r w))) q = ∑ i, d i * (T i).value f r

theorem classMatch [∀ w, BorelSpace (H w)] [∀ w, SecondCountableTopology (H w)]
    [∀ w, SigmaFinite (dx w)] [∀ w, IsFiniteMeasureOnCompacts (dx w)]
    (u : ∀ w, (A w).Q →ₗ[ℂ] (A w).Test) (hu : ∀ w z, (A w).classOf (u w z) = z)
    (h : U.Matches q dy f d P) :
    ClassMatch e q dx p (fun w => (t w).comp (u w)) dy f d P := by
  obtain ⟨T,hT⟩ := h
  refine OrbitalCoordinates.classMatch U.chart _ U.orbit U.scale q dy f d P T ?_ hT
  intro w z
  filter_upwards [U.formula w (u w z)] with r hr
  exact hr.trans (congrArg (fun a => U.scale w r * (A w).eval (U.orbit w r) a) (hu w z))

end OrbitalPresentation

end SliceLimits

namespace FibreInversion

open SliceLimits
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  Measures.haar secondCountableDomain Slicing.finite

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} (P : FibreInversion D M)
    (j : P.Choices)

abbrev slotTests (w : (P.branch j).Q.ι) :=
  ((P.branch j).Q.D.localAt w ((P.fibre j).m w)).A

namespace HeightCuts

variable {P j} {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)
    (dy : ∀ v, Measure (localKernel (L.atLevi M) v)) [∀ v, (dy v).IsHaarMeasure]
    (s : Base (L.atLevi M) → (L.atLevi M).Domain)
    [MeasurableSpace (Base (L.atLevi M))] {base : Measure (Base (L.atLevi M))}
    (C : P.HeightCuts j base) (a : P.Labels) (d : L.Rep.{0} M →₀ ℂ)
    (T : RowModels (L := L.atLevi M) Q d)
    {H : (P.branch j).Q.ι → Type*} [∀ w, TopologicalSpace (H w)]
    [∀ w, MeasurableSpace (H w)] [∀ w, BorelSpace (H w)] [∀ w, SecondCountableTopology (H w)]
    [∀ w, T2Space (H w)] (dx : ∀ w, Measure (H w))
    [∀ w, SigmaFinite (dx w)] [∀ w, IsFiniteMeasureOnCompacts (dx w)]
    {Z : ↥(L.atLevi M).V → Type*} [∀ v, TopologicalSpace (Z v)]

local notation "J" => L.atLevi M

/-- Input identities are checked on representatives. Their exceptional heights
for the local character identity may depend on the representative. -/
theorem tested_of_orbital
    (p : Base J → ∀ w, C(H w, Z (P.loc j w)))
    (t : Base J → ∀ w, (P.slotTests j w).Test →ₗ[ℂ] C_c(H w, ℂ))
    (p' : Base J → ↥d.support → ∀ v, C(localKernel J v, Z v))
    (ρ : Base J → ∀ v, RegularDensity (Z v))
    (hx : ∀ᵐ x ∂base, ∀ w, (ρ x (P.loc j w)).Good (dx w) (p x w))
    (hy : ∀ᵐ x ∂base, ∀ i v, (ρ x v).Good (dy v) (p' x i v))
    (ha : ∀ w (z : (P.slotTests j w).Test), ∀ᵐ x ∂base,
      columnForms (P := P) (j := j) a (C.cut x) w ((P.slotTests j w).classOf z) =
        ∫ y, t x w z y * (ρ x (P.loc j w)).value (p x w y) ∂dx w)
    (h : ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
      let K := R.level (Factors.forget i)
      let b := LevelKernel.middle R.level k
      let f := outerProduct (D.measures M) K.kernel b
      ∀ᵐ x ∂base,
        (∃ U : OrbitalPresentation (P.slotTests j) (P.loc j) dx (p x) (t x),
          U.Matches (P.inducingTensor j (K.test b)) dy (restrictSlice (closed_translate J (s x)) f)
            (fun r : ↥d.support => d r.val) (p' x)) ∧
        ∀ r v y, operatorTrace (atPlace (s x) v y dy (T.localRep r) f) =
          ∫ z, f (vary (s x) v y z) * (ρ x v).value (p' x r v z) ∂dy v) :
    C.TestedColumn R dy s a d := by
  have hs (w) : Function.Surjective (P.slotTests j w).classOf :=
    (P.slotTests j w).kernel.mkQ_surjective
  choose u hu using fun w => (P.slotTests j w).classOf.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hs w))
  have hu' (w) (z) : (P.slotTests j w).classOf (u w z) = z := DFunLike.congr_fun (hu w) z
  refine ⟨T,fun i k => ?_⟩
  let K := R.level (Factors.forget i)
  let b := LevelKernel.middle R.level k
  let f := outerProduct (D.measures M) K.kernel b
  let q := P.inducingTensor j (K.test b)
  refine ClassMatch.probed_ae q (fun x => columnForms (P := P) (j := j) a (C.cut x))
    dy s f (P.loc j) (fun r : ↥d.support => d r.val) T.localRep dx p
    (fun x w => (t x w).comp (u w)) p' ρ ?_ hx hy ?_ ?_
  · filter_upwards [h i k] with x hh
    obtain ⟨U,hU⟩ := hh.1
    exact U.classMatch q dy _ _ _ u hu' hU
  · intro w z
    filter_upwards [ha w (u w z)] with x hz
    rw [hu'] at hz
    exact hz
  · filter_upwards [h i k] with x hh using hh.2

end HeightCuts
end FibreInversion
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.SliceLimits.OrbitalPresentation
#check Langlands.Stabilization.Ordinary.Spectral.SliceLimits.OrbitalPresentation.Matches
