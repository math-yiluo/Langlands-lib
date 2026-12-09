import Langlands.Cohomology.ArtinComparison.ComplexAnalyticClosedCoherence
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticKernelCokernel
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneTwistedCohomology
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistCoherence
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistIteration
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentWeakSerre

/-! # Cohomological vanishing for the kernel and cokernel of a hyperplane transition -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "𝒪[" n "]" => complexHolomorphicRings (P n)

private abbrev projectiveModules (n : ℕ) := SheafOfModules.{0} (𝒪[n])

local notation "M" n => projectiveModules n
local notation "H[" n ", " q "]" => complexAnalyticModuleCohomology (P n) q
local notation "Tw[" n ", " d "]" => complexProjectiveAnalyticTwist n d
local notation "T[" n ", " m "]" => complexProjectiveAnalyticTwistIteration n m

/-- In a dimension where the coherent holomorphic modules satisfy eventual positive-degree
vanishing, each such module has zero cohomology in each fixed positive degree after all
sufficiently large nonnegative twists. -/
def ProjectiveSpaceAnalyticHigherVanishingAt (n : ℕ) : Prop :=
  ∀ (q : ℕ) (F : M n), F.IsCoherent →
    ∀ᶠ m : ℕ in atTop, IsZero (H[n, q + 1].obj (Tw[n, (m : ℤ)].obj F))

set_option maxHeartbeats 1500000 in
/-- The kernel and cokernel of multiplication by a hyperplane equation are direct images of
coherent modules when the module and the scalar unit on the hyperplane are coherent and the
vanishing-germ comparison holds. -/
theorem projectiveHyperplaneAnalyticCoherentKernelCokernel
    (hGerms : ClosedImmersionVanishingGermsStatement)
    {n : ℕ} (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (hk : c k ≠ 0)
    (hO : (SheafOfModules.unit (𝒪[n])).IsCoherent) (F : M (n + 1)) (hF : F.IsCoherent) :
    let D := complexModulePushforward (complexProjectiveHyperplane c k)
    let f := complexProjectiveHyperplaneMultiplication c F
    (∃ K : M n, K.IsCoherent ∧ Nonempty (D.obj K ≅ kernel f)) ∧
      (∃ Q : M n, Q.IsCoherent ∧ Nonempty (D.obj Q ≅ cokernel f)) := by
  let i := complexProjectiveHyperplane c k
  let f := complexProjectiveHyperplaneMultiplication c F
  let C := Stacks.SheafOfModules.coherentModules (𝒪[n + 1])
  have hF' : C F := ⟨hF.isFiniteType, hF.kernel_isFiniteType⟩
  have hTw := projectiveSpaceAnalyticTwistCoherence (n + 1) 1 F hF
  have hTw' : C (Tw[n + 1, 1].obj F) := ⟨hTw.isFiniteType, hTw.kernel_isFiniteType⟩
  obtain ⟨⟨K, ⟨eK⟩⟩, ⟨Q, ⟨eQ⟩⟩⟩ :=
    projectiveHyperplaneAnalyticKernelCokernel hGerms n c k hk F
  have hK := C.prop_of_iso eK.symm (C.prop_kernel f hF' hTw')
  have hQ := C.prop_of_iso eQ.symm (C.prop_cokernel f hF' hTw')
  exact ⟨⟨K, complexAnalyticClosedCoherence i K hO ⟨hK.isFiniteType, hK.kernel_isFiniteType⟩,
      ⟨eK⟩⟩,
    ⟨Q, complexAnalyticClosedCoherence i Q hO ⟨hQ.isFiniteType, hQ.kernel_isFiniteType⟩,
      ⟨eQ⟩⟩⟩

/-- Eventual vanishing on a hyperplane transfers to the same twists of its direct image. -/
theorem projectiveHyperplaneAnalyticDirectImageVanishing
    {n : ℕ} (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (q : ℕ)
    {A : M (n + 1)} {B : M n}
    (e : (complexModulePushforward (complexProjectiveHyperplane c k)).obj B ≅ A)
    (h : ∀ᶠ m : ℕ in atTop, IsZero (H[n, q].obj (Tw[n, (m : ℤ)].obj B))) :
    ∀ᶠ m : ℕ in atTop, IsZero (H[n + 1, q].obj (Tw[n + 1, (m : ℤ)].obj A)) :=
  h.mono fun m hm => hm.of_iso
    (H[n + 1, q].mapIso (Tw[n + 1, (m : ℤ)].mapIso e.symm) ≪≫
      complexProjectiveHyperplaneTwistedCohomologyIso c k m q B)

/-- Eventual vanishing on a hyperplane implies eventual vanishing in the specified positive
degrees for the kernels and cokernels of its transitions along the iterated twists. -/
def ProjectiveHyperplaneAnalyticTransitionVanishingStatement : Prop :=
  ClosedImmersionVanishingGermsStatement →
  ∀ (n r q : ℕ) (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)), c k ≠ 0 →
    (SheafOfModules.unit (𝒪[n])).IsCoherent → ProjectiveSpaceAnalyticHigherVanishingAt n →
    ∀ (F : M (n + 1)), F.IsCoherent →
      let f := complexProjectiveHyperplaneMultiplication c F
      ∀ᶠ m : ℕ in atTop,
        IsZero (H[n + 1, r + 1].obj (kernel (T[n + 1, m].map f))) ∧
        IsZero (H[n + 1, q + 1].obj (cokernel (T[n + 1, m].map f)))

set_option maxHeartbeats 1500000 in
theorem projectiveHyperplaneAnalyticTransitionVanishing :
    ProjectiveHyperplaneAnalyticTransitionVanishingStatement := by
  intro hGerms n r q c k hk hO hVanishing F hF
  let f := complexProjectiveHyperplaneMultiplication c F
  obtain ⟨⟨K, hK, ⟨eK⟩⟩, ⟨Q, hQ, ⟨eQ⟩⟩⟩ :=
    projectiveHyperplaneAnalyticCoherentKernelCokernel hGerms c k hk hO F hF
  have hKernel := projectiveHyperplaneAnalyticDirectImageVanishing c k (r + 1) eK
    (hVanishing r K hK)
  have hCokernel := projectiveHyperplaneAnalyticDirectImageVanishing c k (q + 1) eQ
    (hVanishing q Q hQ)
  filter_upwards [hKernel, hCokernel] with m hmK hmQ
  obtain ⟨⟨iK⟩, ⟨iQ⟩⟩ := projectiveSpaceAnalyticTwistIteration (n + 1) m f
  exact ⟨hmK.of_iso (H[n + 1, r + 1].mapIso iK), hmQ.of_iso (H[n + 1, q + 1].mapIso iQ)⟩

end Langlands.Cohomology.ArtinComparison
