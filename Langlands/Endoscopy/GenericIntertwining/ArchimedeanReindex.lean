import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSimultaneous

/-! # Meromorphic Weyl families on their own parameter spaces -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped Manifold _root_.Topology

namespace Langlands.Analysis.Meromorphic

/-- Transport the regular domain and the local denominators by the same
coordinate change. The spaces can have different normed space models. -/
theorem IsMeromorphicOn.pullback_equiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : F → ℂ} {U : Set F}
    (hf : IsMeromorphicOn 𝓘(ℂ, F) f U) (e : E ≃L[ℂ] F) :
    IsMeromorphicOn 𝓘(ℂ, E) (f ∘ e) (e ⁻¹' U) := by
  have pull {g : F → ℂ} {W : Set F} (hg : IsHolomorphicOn 𝓘(ℂ, F) g W) :
      IsHolomorphicOn 𝓘(ℂ, E) (g ∘ e) (e ⁻¹' W) :=
    isHolomorphicOn_iff_differentiableOn_scalar.mpr
      ((isHolomorphicOn_iff_differentiableOn_scalar.mp hg).comp
        e.differentiable.differentiableOn (mapsTo_preimage _ _))
  obtain ⟨ho, hd, hh, hl⟩ := hf
  refine ⟨ho.preimage e.continuous, hd.preimage e.toHomeomorph.isOpenMap, pull hh, fun x => ?_⟩
  obtain ⟨W, hW, hc, hx, g, h, hg, ⟨y, hy, hn⟩, hh, he⟩ := hl (e x)
  refine ⟨e ⁻¹' W, hW.preimage e.continuous, ?_, hx, g ∘ e, h ∘ e, ?_,
    ⟨e.symm y, by simpa using hy, by simpa using hn⟩, pull hh, fun _ hz => he _ hz⟩
  · rw [← e.image_symm_eq_preimage]
    exact hc.image _ e.symm.continuous.continuousOn
  · exact (hg.differentiableOn.comp e.differentiable.differentiableOn
      (mapsTo_preimage _ _)).mdifferentiableOn

end Langlands.Analysis.Meromorphic

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic

universe u v d i j

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x : P.ComplexDual}

theorem Tested.pullback_equiv {τ : HilbertRepresentation Q.zeroLeviSubgroup}
    {E : Type i} {F : Type j} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {r : F → P.ComplexDual}
    {s : F → Q.ComplexDual} {y : Q.ComplexDual} {U : Set F}
    {A : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))}
    (h : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, F) f U)) (e : E ≃L[ℂ] F) :
    Tested x y (fun t => A (e t)) (fun f => IsMeromorphicOn 𝓘(ℂ, E) f (e ⁻¹' U)) :=
  fun _ hv L => (h _ hv L).pullback_equiv e

namespace WeylLift

/-- An operator family with a common domain for its meromorphic scalar
tests. No condition is placed on the operator values outside `regular`. -/
structure MeromorphicFamily (w : WeylLift P Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (x : P.ComplexDual) where
  regular : Set P.ComplexDual
  op : ∀ ν, w.Operator σ ν
  mero : Tested x (w.parameter x) op (fun f => IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) f regular)

namespace MeromorphicFamily

variable {w : WeylLift P Q} (A : w.MeromorphicFamily σ x)

theorem isOpen : IsOpen A.regular := (A.mero 0 (Submodule.zero_mem _) 0).1

theorem dense : Dense A.regular := (A.mero 0 (Submodule.zero_mem _) 0).2.1

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

/-- Agreement on the intersection of the regular domain and the interior
of absolute convergence of the scalar majorant. -/
def FromIntegral (μ : Measure w.domain) : Prop :=
  ∀ ν ∈ A.regular, ν ∈ interior {z | Integrable (w.weight z) μ} → w.Realizes μ (A.op ν)

/-- The integral fixes every compact-finite test on the overlap of any
two continuation domains. -/
theorem unique [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]
    (B : w.MeromorphicFamily σ x) (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives)
    (hA : A.FromIntegral μ) (hB : B.FromIntegral μ) :
    ∀ ν ∈ A.regular ∩ B.regular, ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (A.op ν) F = inPicture x (w.parameter x) (B.op ν) F := by
  obtain ⟨c, hc⟩ := w.exists_integrable_inversionCone hμ hw
  obtain ⟨_, hν⟩ := (P.eventually_mem_positiveConeTranslate c).exists
  apply A.mero.eqOn_of_open B.mero (w.isOpen_inversionCone c) ⟨_, w.mem_inversionCone le_rfl hν⟩
  rintro t ⟨ht, htA, htB⟩ F _
  rw [w.unique_realizes (hA t htA (hc ht)) (hB t htB (hc ht))]

end MeromorphicFamily
end WeylLift

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}
  (p : Product a b w) (A : a.MeromorphicFamily σ x)
  (B : b.MeromorphicFamily (a.act σ) (a.parameter x)) (J : w.MeromorphicFamily σ x)
  (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
  (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)

/-- Compose meromorphic families, pulling the second back to the source
parameters of the first and correcting the final representative. -/
def joinFamily : w.MeromorphicFamily σ x where
  regular := A.regular ∩ a.parameter ⁻¹' B.regular
  op ν := p.join (A.op ν) (B.op (a.parameter ν))
  mero := p.join_meromorphic (r := id) had hbd A.mero (B.mero.pullback_equiv a.parameterEquiv)

/-- Product on the common regular domain. Each integral and continuation
is given on the split dual of its own source Levi. -/
theorem eq_join_continuations
    [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
    {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
    [BorelSpace a.domain] [BorelSpace b.domain] [BorelSpace w.domain]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ξ]
    [SFinite μ] [SFinite η]
    (hμ : a.MeasureLaw μ) (hη : b.MeasureLaw η) (hξ : w.MeasureLaw ξ)
    (ha : a.HasOppositeRepresentatives) (hb : b.HasOppositeRepresentatives)
    (hw : w.HasOppositeRepresentatives) (hn : a.NoCancellation b)
    (hc : MeasurePreserving p.chart (μ.prod η) ξ)
    (hA : A.FromIntegral μ) (hB : B.FromIntegral η) (hJ : J.FromIntegral ξ) :
    ∀ ν ∈ J.regular ∩ (p.joinFamily A B had hbd).regular,
      ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
        inPicture x (w.parameter x) (J.op ν) F =
          inPicture x (w.parameter x) ((p.joinFamily A B had hbd).op ν) F :=
  p.eq_join_of_continuation hμ hη hξ ha hb hw hn hc had hbd A.mero
    (B.mero.pullback_equiv a.parameterEquiv) J.mero hA
    (fun ν => hB (a.parameter ν)) hJ

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
