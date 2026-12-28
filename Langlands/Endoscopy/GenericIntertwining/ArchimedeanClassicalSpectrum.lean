import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalReturn
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalPresentation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactBlocks
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDualProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRaySpectrum

/-! # Wall spectra and the central value for classical parameters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open LiftScalar ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned
open ArchimedeanFactors SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical

namespace ArchimedeanClassical

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {n : ℕ}

/-- Place weights and reduced roots on the same wall arrangement, with
separate data for the degree of each weight and the trace axis of each ray. -/
structure WallGrading (j k : CompactLabel S) (P : Path (Weight n)) (T : Path (Lattice n)) where
  weights : P.Rays (labeling S) (baseLabel S) j k
  roots : T.Rays (labeling S) (baseLabel S) j k
  degree : Weight n → ℕ+
  scale : Module.Dual ℝ S.splitPart → ℝˣ

namespace WallGrading

variable {j k : CompactLabel S} {κ : Kind} {L M N : Levi κ n} {a b : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A T : Path (Lattice n)} (D : WallGrading j k P T)

/-- Inverse lambda factors, one per reduced root. -/
def constants (lam : Lattice n → ℂˣ) : Module.Dual ℝ S.splitPart → ℂˣ :=
  D.roots.group fun z => (lam z)⁻¹

theorem constants_one : D.constants (fun _ => 1) = fun _ => 1 := by
  ext α
  simp [constants, Path.Rays.group]

section Real

variable (J : Parameter RealWeil.j component L P)
  (hJ : ∀ β, (J.V β).val.HasRelativelyCompactImage) (H : ∀ β, RealPresentation (J.V β))
  (t : ℝˣ) (r : NNReal) (hr : 0 < r)

def realSpectrum : RootSpectrum S :=
  D.weights.graded (fun β => (D.degree β, .real t r hr (.ofCompact (H β) (hJ β)))) D.scale

theorem real_axes : (D.realSpectrum J hJ H t r hr).TraceAxes :=
  RootSpectrum.graded_traceAxes S _ _

theorem real_scales (hs : (r : ℝ) ^ 2 = |(t : ℝ)|) :
    (D.realSpectrum J hJ H t r hr).ReturnScales (baseLabel S) j k := by
  unfold realSpectrum
  exact D.weights.graded_scales _ _ fun _ _ => hs

theorem real_central (hL : L.Standard) (hf : Form L)
    (hP : ClassicalWeight.Realizes L M N a b P x c) (hT : ClassicalFold.Realizes L M N a b A T) :
    (D.realSpectrum J hJ H t r hr).returnScalar (D.constants (realLambda L t r hr))
      (baseLabel S) j k = (J.torus x.val).toMul := by
  refine Eq.trans ?_ (J.real_returnValue_eq hL hf hP hT t r hr)
  unfold realSpectrum constants Parameter.returnValue
  refine D.weights.graded_returnScalar _ _ D.roots _ _ fun β _ => ?_
  rw [← FiniteRepresentation.determinantCharacter_eq (H β).intertwiner,
    ArchimedeanDual.det_realModel]
  rfl

end Real

section Complex

variable (J : Parameter (-1 : ComplexWeil) 1 L P)
  (hJ : ∀ β, (J.V β).val.HasRelativelyCompactImage) (H : ∀ β, ComplexPresentation (J.V β))
  (t : ℂˣ) (r : NNReal) (hr : 0 < r)

def complexSpectrum : RootSpectrum S :=
  D.weights.graded (fun β => (D.degree β, .complex t r hr (.ofCompact (H β) (hJ β)))) D.scale

theorem complex_axes : (D.complexSpectrum J hJ H t r hr).TraceAxes :=
  RootSpectrum.graded_traceAxes S _ _

theorem complex_scales (hs : (r : ℝ) = ‖(t : ℂ)‖) :
    (D.complexSpectrum J hJ H t r hr).ReturnScales (baseLabel S) j k := by
  unfold complexSpectrum
  exact D.weights.graded_scales _ _ fun _ _ => hs

theorem complex_central (hL : L.Standard) (hs : ∀ α, L.galois.act α = α)
    (hP : ClassicalWeight.Realizes L M N a b P x c) (hT : ClassicalFold.Realizes L M N a b A T) :
    (D.complexSpectrum J hJ H t r hr).returnScalar (fun _ => 1)
      (baseLabel S) j k = (J.torus x.val).toMul := by
  refine Eq.trans ?_ (J.complex_returnValue_eq hL hs hP hT)
  rw [← D.constants_one]
  unfold complexSpectrum constants Parameter.returnValue
  refine D.weights.graded_returnScalar _ _ D.roots _ _ fun β _ => ?_
  rw [← FiniteRepresentation.determinantCharacter_eq (H β).intertwiner,
    ArchimedeanDual.det_complexModel]
  rfl

end Complex
end WallGrading
end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
