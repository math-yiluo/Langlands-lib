import Langlands.Endoscopy.Weighted.DiagramFrameCommon
import Langlands.Endoscopy.Weighted.DiagramUnramifiedToriProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedParameterProof
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.Endoscopy.Weighted.DescentLeviTransportProof

/-! # The geometric Lie orbit in each twisted connected centralizer -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramUnramifiedToriProof DiagramToralTransportProof
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

namespace DiagramFrameOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {H J M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] [IsAffineHom M.X.hom]
local notation "𝔸" => CommAlgCat.of F K
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Differentiate a geometric conjugation square. -/
theorem differential (h : H ⟶ M) (f : J ⟶ M) (y : M.affinePoints 𝔸)
    (q : baseChanged F K H ⟶ baseChanged F K J)
    (hq : q ≫ (𝔹).map f = (𝔹).map h ≫
      ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm y)).hom)
    (t : lieKernel (baseChanged F K H) K) :
    Lie.targetMapLinear f K (Additive.ofMul (Lie.kernelBaseChangeEquiv F K J K
      (Lie.targetMap q K t))) = y • Lie.targetMapLinear h K
        (Additive.ofMul (Lie.kernelBaseChangeEquiv F K H K t)) := by
  have he := congrArg (fun r => Lie.targetMap r K t) hq
  rw [targetMap_comp, targetMap_comp] at he
  change Additive.ofMul (Lie.targetMap f K (Lie.kernelBaseChangeEquiv F K J K
    (Lie.targetMap q K t))) = y • Additive.ofMul (Lie.targetMap h K
      (Lie.kernelBaseChangeEquiv F K H K t))
  rw [← Lie.kernelBaseChangeEquiv_target, ← Lie.kernelBaseChangeEquiv_target, he]
  change Lie.kernelBaseChangeLinearEquiv F K M K
    (Lie.targetMapLinear ((baseChanged F K M).innerIso
      ((baseChangeCoeffEquiv F K M).symm y)).hom K
        (Additive.ofMul (Lie.targetMap ((𝔹).map h) K t))) = _
  rw [Lie.targetMapLinear_innerIso, Lie.kernelBaseChangeLinearEquiv_adjoint,
    affineBaseChangeEquiv_constantPoint]
  rfl

/-- Pointwise conjugation of smooth closed subgroups gives a unique
lift of every translated tangent vector. -/
theorem lift [IsAlgClosed K] [Smooth H.X.hom] [Smooth J.X.hom]
    {h : H ⟶ M} {f : J ⟶ M} (hh : IsClosedSubgroup h) (hf : IsClosedSubgroup f)
    (y : M.affinePoints 𝔸) (hy : (J.affinePointsTarget f 𝔸).range =
      (H.affinePointsTarget h 𝔸).range.map (MulAut.conj y).toMonoidHom)
    (v : Additive (lieKernel H K)) : ∃! w, Lie.targetMapLinear f K w = y • Lie.targetMapLinear h K v := by
  have : Smooth (baseChanged F K H).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd H.X.hom (algebraBaseMap F K)))
  have : Smooth (baseChanged F K J).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd J.X.hom (algebraBaseMap F K)))
  obtain ⟨q, hq, -⟩ := existsUnique_iso_of_range_eq
    ((hh.baseChange (algebraBaseMap F K)).comp_iso
      ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm y)))
    (hf.baseChange (algebraBaseMap F K)) (conjugate_range h f y hy)
  obtain ⟨t, ht⟩ := (Lie.kernelBaseChangeEquiv F K H K).surjective v.toMul
  have he := differential h f y q.hom hq t
  rw [ht] at he
  have : Mono f.hom.hom := hf.mono_overHom
  exact ⟨_, he, fun _ hw => Lie.targetMapLinear_injective f K (hw.trans he.symm)⟩

end DiagramFrameOrbit

namespace DiagramFrame.Logarithm.Parameter
open RationalLie
attribute [local instance] diagramTopology affineG affineW affineS affineU
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} (A : L.Parameter O δ)
  {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "T₀" => A.residual.twist

/-- The frame vector in the actual neutral group before transport. -/
def initial : Additive (lieKernel (T₀).D F) :=
  letI := A.residual.red.isAffineHom
  Lie.targetMapLinear A.residual.a F (L.norm.j L.Y)

theorem initial_image : letI := A.residual.red.isAffineHom
    leviLieTransport Ω (T₀).i A.initial = L.Z₀ := by
  have := A.residual.red.isAffineHom
  unfold leviLieTransport initial Z₀ vector
  rw [← A.residual.square, Lie.targetMapLinear_comp, LinearMap.comp_apply]
  rfl

variable (R : A.residual.twist.Rebase y)

/-- The geometric vector at the twist, defined by its image in the
original Lie algebra. No rationality of this individual vector is needed. -/
theorem exists_vector : letI := R.red.isAffineHom
    ∃! w, Lie.targetMapLinear R.twist.i Ω w = y • L.Z₀ := by
  have := R.red.isAffineHom
  have := A.residual.red.isAffineHom
  have := R.red.smooth
  have := A.residual.red.smooth
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  have hh := DiagramUnramifiedParameterProof.isClosedSubgroup_of_isConnectedFixed
    (T₀).α (T₀).pos (T₀).power (T₀).neutral
  rw [← A.initial_image, DescentLeviTransportProof.transport_eq]
  exact DiagramFrameOrbit.lift hh R.closed y R.neutral _

def vectorAt : Additive (lieKernel R.twist.D Ω) := (A.exists_vector R).choose

theorem image : letI := R.red.isAffineHom
    Lie.targetMapLinear R.twist.i Ω (A.vectorAt R) = y • L.Z₀ :=
  (A.exists_vector R).choose_spec.1

/-- Rational Lie vectors geometrically conjugate to the transported vector. -/
def orbitAt : Set (Additive (lieKernel R.twist.D F)) :=
  letI := R.red.isAffineHom
  {v | ∃ g : Lie.AffinePoints R.twist.D Ω,
    adjoint R.twist.D Ω g (lieKernelMapLinear R.twist.D (Algebra.ofId F Ω) v) = A.vectorAt R}

/-- The differential identifies the rational part of this orbit with the
transported class used to form the matching pairs. -/
theorem orbit_bijOn : letI := R.red.isAffineHom
    Set.BijOn (leviLieTransport Ω R.twist.i) (A.orbitAt R)
      (transportedClass Γ (lieOrbit (T₀).N L.Z₀) y) := by
  have := R.red.isAffineHom
  have := R.red.smooth
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  have : IsAffine R.twist.D.X.left := isAffine_of_isAffineHom R.twist.D.X.hom
  obtain ⟨S, hs, hc, he⟩ := HyperspecialMatching.exists_reps
    (fun _ : Unit => (⊤ : Subgroup (rationalPoints R.twist.D))) (fun _ => A.orbitAt R)
  refine (descentLeviTransport (K := Ω) R.twist.i (T₀).N y L.Z₀ {A.vectorAt R}
    (A.orbitAt R) (S ()) R.closed R.neutral ?_ (Set.singleton_nonempty _) ?_ (hs ()) ?_ ?_).1
  · intro v
    simp only [Set.mem_singleton_iff, exists_eq_left, orbitAt, Set.mem_ofPred_eq]
  · rintro _ rfl
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    change (1 : D.G.affinePoints (CommAlgCat.of F Ω)) • L.Z₀ = y⁻¹ • _
    rw [A.image, inv_smul_smul, one_smul]
  · intro v hv
    obtain ⟨u, hu, a, -, ha⟩ := hc () v hv
    exact ⟨u, hu, AffineWeil.sectionsCoeffEquiv F R.twist.D a, ha⟩
  · intro u hu v hv a ha
    obtain ⟨r, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F R.twist.D).surjective a
    exact he () u hu v hv r (Subgroup.mem_top _) ha

end DiagramFrame.Logarithm.Parameter
end Langlands.Endoscopy.Weighted
