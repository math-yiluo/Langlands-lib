import Langlands.HarmonicAnalysis.CompactCosetExpansion
import Langlands.Representation.GodementJacquet.SimpleAlgebra.CompactInductionZetaKernel
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicZetaModulus
import Langlands.Representation.Smooth.Factorization.ExternalTensorContragredientProof
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # The compact coefficients of induction from an idempotent parabolic -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.Induction
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open scoped TensorProduct NNReal

universe u uV

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [TopologicalSpace B] [IsModuleTopology F B] {e : B} (he : IsIdempotentElem e)

include F in
/-- The units of a finite-dimensional algebra over a nonarchimedean local field have
compact open neighborhoods at every point. -/
theorem isLocallyProfinite_algebraUnits : Langlands.Topology.IsLocallyProfinite Bˣ := by
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : CompactOpenExhaustion B := compactOpenExhaustion_of_finiteDimensional F B
  let : NonarchimedeanAddGroup B :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, _, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  let : TotallyDisconnectedSpace B := inferInstance
  have h := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let : T2Space Bˣ := h.isEmbedding.t2Space
  let : LocallyCompactSpace Bˣ := h.locallyCompactSpace
  let : TotallyDisconnectedSpace Bˣ := h.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact Langlands.Topology.isLocallyProfinite_of_mathlib

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]

section Projection

private def diagonalSection : ((he.Corner)ˣ × (he.one_sub.Corner)ˣ) →* parabolicUnits F he := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let i : Leviˣ →* Bˣ := Units.map (Levi).val.toMonoidHom
  have h (m : Leviˣ) : i m ∈ parabolicUnits F he := by
    have H := (zetaParabolicPoint F he m (0 : Upper)).property
    rw [zetaParabolicPoint_val, show upperCornerUnit F he (0 : Upper) = 1 from
      Units.ext (by change 1 + (0 : B) = 1; simp), mul_one] at H
    exact H
  exact ((i.codRestrict (parabolicUnits F he) h).comp (diagonalCornerUnitsEquiv F he).toMonoidHom)

omit [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
  [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner] in
private theorem diagonalSection_apply (m : (he.Corner)ˣ × (he.one_sub.Corner)ˣ) :
    letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    diagonalSection F he m = zetaParabolicPoint F he (diagonalCornerUnitsEquiv F he m) 0 := by
  apply Subtype.ext
  rw [zetaParabolicPoint_val, show upperCornerUnit F he (0 : Upper) = 1 from
    Units.ext (by change 1 + (0 : B) = 1; simp), mul_one]
  rfl

private theorem continuous_diagonalSection : Continuous (diagonalSection F he) := by
  let i : Leviˣ →* Bˣ := Units.map (Levi).val.toMonoidHom
  have hi : Continuous i := (continuous_subtype_val : Continuous ((Levi).val : Levi → B)).units_map _
  exact (hi.comp (diagonalCornerUnitsHomeomorph F he).continuous).subtype_mk _

omit [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
  [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner] in
private theorem cornerHom_section (m : (he.Corner)ˣ × (he.one_sub.Corner)ˣ) :
    parabolicCornerHom F he (diagonalSection F he m) = m := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  rw [diagonalSection_apply, parabolicCornerHom_zetaParabolicPoint, MulEquiv.symm_apply_apply]

private theorem continuous_cornerHom : Continuous (parabolicCornerHom F he) := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let C := parabolicUnitsHomeomorph F he
  let M := leviUnitsEquiv F (e := e)
  let U := upperCornerUnitsEquiv F he
  let E := (diagonalCornerUnitsHomeomorph F he).symm
  have hC (p : parabolicUnits F he) :
      p = zetaParabolicPoint F he (M.symm (C.symm p).1) (U.symm (C.symm p).2).toAdd := by
    unfold zetaParabolicPoint
    change p = C (M (M.symm (C.symm p).1), U (U.symm (C.symm p).2))
    rw [M.apply_symm_apply, U.apply_symm_apply, Prod.mk.eta, C.apply_symm_apply]
  have heq : (parabolicCornerHom F he : parabolicUnits F he → _) =
      E ∘ M.symm ∘ Prod.fst ∘ C.symm := by
    funext p
    conv_lhs => rw [hC p]
    rw [parabolicCornerHom_zetaParabolicPoint]
    rfl
  rw [heq]
  exact E.continuous.comp (M.symm.continuous.comp (continuous_fst.comp C.symm.continuous))

end Projection

section Coefficients

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (σ₁ : Representation ℂ (he.Corner)ˣ V₁) (σ₂ : Representation ℂ (he.one_sub.Corner)ˣ V₂)

/-- The binary external tensor product on the actual product of the two corner unit groups. -/
def cornerTensorRepresentation :
    Representation ℂ ((he.Corner)ˣ × (he.one_sub.Corner)ˣ) (V₁ ⊗[ℂ] V₂) :=
  Representation.tprod (σ₁.comp (MonoidHom.fst _ _)) (σ₂.comp (MonoidHom.snd _ _))

omit [TopologicalSpace B] in
private theorem cornerTensor_smooth (h₁ : IsSmooth σ₁) (h₂ : IsSmooth σ₂) :
    IsSmooth (cornerTensorRepresentation he σ₁ σ₂) := by
  intro x
  induction x with
  | tmul v w =>
    obtain ⟨J₁, hJ₁⟩ := h₁ v
    obtain ⟨J₂, hJ₂⟩ := h₂ w
    refine ⟨J₁.prod J₂, ?_⟩
    intro j
    change σ₁ j.val.1 v ⊗ₜ[ℂ] σ₂ j.val.2 w = v ⊗ₜ[ℂ] w
    exact congrArg₂ (fun a b => a ⊗ₜ[ℂ] b) (hJ₁ ⟨_, j.property.1⟩) (hJ₂ ⟨_, j.property.2⟩)
  | add v w hv hw => exact (smoothVectors (cornerTensorRepresentation he σ₁ σ₂)).add_mem hv hw

variable [MeasurableSpace Bˣ] [BorelSpace Bˣ]
variable (K : OpenSubgroup Bˣ) [MeasurableSpace K] [BorelSpace K]
variable (μG : Measure Bˣ) [μG.IsHaarMeasure]
variable (μK : Measure K) [μK.IsHaarMeasure] [μK.IsMulRightInvariant]

include μG in
/-- Smooth functionals on the normalized idempotent induction have a compact kernel
valued in the smooth dual of the two-corner tensor product. -/
theorem hasCompactIdempotentZetaKernel (hK : IsCompact (K : Set Bˣ))
    (hPK : ∀ g : Bˣ, ∃ (p : parabolicUnits F he) (k : K), g = (p : Bˣ) * (k : Bˣ))
    (h₁ : IsSmooth σ₁) (h₂ : IsSmooth σ₂)
    (ℓ : SmoothDual (idempotentInduced F he σ₁ σ₂)) :
    letI : IsTopologicalGroup Bˣ := isTopologicalGroup_units F (B := B)
    HasCompactInductionZetaKernel (parabolicUnits F he) (cornerTensorRepresentation he σ₁ σ₂)
      (idempotentInducingRepresentation F he σ₁ σ₂) K μK ℓ := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : IsTopologicalGroup Bˣ := isTopologicalGroup_units F (B := B)
  let : LocallyCompactSpace Bˣ := locallyCompactSpace_units F (B := B)
  let : T2Space B := t2Space_of_finiteDimensional F B
  have hna := (Langlands.Topology.LocallyProfiniteProof.vanDantzig Bˣ).mp
    (isLocallyProfinite_algebraUnits F (B := B))
  let : NonarchimedeanGroup Bˣ :=
    { toIsTopologicalGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨J, _, hJU⟩ := hna.2 U hU
        exact ⟨J, hJU⟩ }
  let : IsTopologicalGroup (he.Corner)ˣ := isTopologicalGroup_units F (B := he.Corner)
  let : IsTopologicalGroup (he.one_sub.Corner)ˣ := isTopologicalGroup_units F (B := he.one_sub.Corner)
  let P := parabolicUnits F he
  let U := upperCornerUnits F he
  let hU := isClosed_upperCornerUnits F he
  let hPU := parabolicUnits_le_normalizer F he
  let χ := parabolicHalfModulus F he
  let δ (p : P) := (HaarModulus.closedRestrictCharacter U hU P hPU p : ℝ≥0)
  have hχ : IsOpen (χ.ker : Set P) := HaarModulus.isOpen_ker_closedHalfCharacter U hU P hPU
  have hδ (p : P) : (χ p : ℂ) * χ p = (δ p : ℝ) := by
    change ((NNReal.sqrt (δ p) : ℝ) : ℂ) * ((NNReal.sqrt (δ p) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    have hs : NNReal.sqrt (δ p) * NNReal.sqrt (δ p) = δ p := by
      simpa only [pow_two] using NNReal.sq_sqrt (δ p)
    exact congrArg (fun x : ℝ≥0 => ((x : ℝ) : ℂ)) hs
  apply hasCompactInductionZetaKernel_of_fixedLift μG μK hK (isClosed_parabolicUnits F he) hPK _ ℓ
  intro H hH φ
  obtain ⟨lam, _, hlam⟩ := exists_fixed_smoothDual_of_section P (parabolicCornerHom F he) χ δ
    (continuous_cornerHom F he) hχ hδ (diagonalSection F he) (continuous_diagonalSection F he)
    (cornerHom_section F he) (cornerTensorRepresentation he σ₁ σ₂)
    (cornerTensor_smooth he σ₁ σ₂ h₁ h₂) H hH φ
  exact ⟨lam, hlam⟩

end Coefficients

section TensorExpansion

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (σ₁ : Representation ℂ (he.Corner)ˣ V₁) (σ₂ : Representation ℂ (he.one_sub.Corner)ˣ V₂)

omit [TopologicalSpace B] [IsModuleTopology F B] in
include F in
/-- A locally constant compact family of two-corner tensor pairings has one finite expansion
in products of actual corner coefficients, uniformly in the compact parameter and in the units. -/
theorem exists_cornerTensorCompactExpansion {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h₁ : IsAdmissible σ₁) (h₂ : IsAdmissible σ₂)
    (D : X → SmoothDual (cornerTensorRepresentation he σ₁ σ₂)) (v : X → V₁ ⊗[ℂ] V₂)
    (hD : IsLocallyConstant D) (hv : IsLocallyConstant v) :
    ∃ (N : ℕ) (ω : Fin N → SchwartzBruhat X) (ℓ₁ : Fin N → SmoothDual σ₁)
      (ℓ₂ : Fin N → SmoothDual σ₂) (w₁ : Fin N → V₁) (w₂ : Fin N → V₂),
      ∀ x a d, smoothDualPairing (cornerTensorRepresentation he σ₁ σ₂) (D x)
          (cornerTensorRepresentation he σ₁ σ₂ (a, d) (v x)) =
        ∑ i, ω i x * (smoothDualPairing σ₁ (ℓ₁ i) (σ₁ a (w₁ i)) *
          smoothDualPairing σ₂ (ℓ₂ i) (σ₂ d (w₂ i))) := by
  classical
  let : IsTopologicalGroup (he.Corner)ˣ := isTopologicalGroup_units F (B := he.Corner)
  let : IsTopologicalGroup (he.one_sub.Corner)ˣ := isTopologicalGroup_units F (B := he.one_sub.Corner)
  let h₁p := isLocallyProfinite_algebraUnits F (B := he.Corner)
  let h₂p := isLocallyProfinite_algebraUnits F (B := he.one_sub.Corner)
  let : T2Space (he.Corner)ˣ := h₁p.t2Space
  let : T2Space (he.one_sub.Corner)ˣ := h₂p.t2Space
  let : LocallyCompactSpace (he.Corner)ˣ := h₁p.locallyCompactSpace
  let : LocallyCompactSpace (he.one_sub.Corner)ˣ := h₂p.locallyCompactSpace
  let : TotallyDisconnectedSpace (he.Corner)ˣ := h₁p.totallyDisconnectedSpace
  let : TotallyDisconnectedSpace (he.one_sub.Corner)ˣ := h₂p.totallyDisconnectedSpace
  obtain ⟨E, hE⟩ := admissibleExternalTensorContragredient (he.Corner)ˣ (he.one_sub.Corner)ˣ
    V₁ V₂ σ₁ σ₂ h₁ h₂
  let ρ := cornerTensorRepresentation he σ₁ σ₂
  let E₀ : SmoothDual σ₁ ⊗[ℂ] SmoothDual σ₂ ≃ₗ[ℂ] SmoothDual ρ := E.toLinearEquiv
  let H : X → ((he.Corner)ˣ × (he.one_sub.Corner)ˣ) → ℂ := fun x g =>
    smoothDualPairing ρ (D x) (ρ g (v x))
  have hH : IsLocallyConstant H := hD.comp₂ hv (fun l w g => smoothDualPairing ρ l (ρ g w))
  obtain ⟨q, ω, x₀, hx₀⟩ := exists_finite_schwartz_expansion H hH (isClosed_tsupport H).isCompact
  have hsample (i : Fin q) :
      ∃ (a b : ℕ) (l₁ : Fin a → SmoothDual σ₁) (l₂ : Fin a → SmoothDual σ₂)
        (u₁ : Fin b → V₁) (u₂ : Fin b → V₂),
        ∀ g₁ g₂, H (x₀ i) (g₁, g₂) = ∑ j : Fin a, ∑ k : Fin b,
          smoothDualPairing σ₁ (l₁ j) (σ₁ g₁ (u₁ k)) *
            smoothDualPairing σ₂ (l₂ j) (σ₂ g₂ (u₂ k)) := by
    obtain ⟨a, l₁, l₂, hl⟩ := TensorProduct.exists_sum_tmul_eq (E₀.symm (D (x₀ i)))
    obtain ⟨b, u₁, u₂, hu⟩ := TensorProduct.exists_sum_tmul_eq (v (x₀ i))
    have hl' : D (x₀ i) = ∑ j, E₀ (l₁ j ⊗ₜ[ℂ] l₂ j) := by
      calc
        _ = E₀ (∑ j, l₁ j ⊗ₜ[ℂ] l₂ j) := by rw [← hl, E₀.apply_symm_apply]
        _ = _ := map_sum E₀.toLinearMap _ _
    refine ⟨a, b, l₁, l₂, u₁, u₂, fun g₁ g₂ => ?_⟩
    change smoothDualPairing ρ (D (x₀ i)) (ρ (g₁, g₂) (v (x₀ i))) = _
    rw [hl', map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hu]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hE (l₁ j) (l₂ j) (σ₁ g₁ (u₁ k)) (σ₂ g₂ (u₂ k))
  choose a b l₁ l₂ u₁ u₂ hsample using hsample
  let I := Σ i : Fin q, Fin (a i) × Fin (b i)
  let idx := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => ω (idx.symm i).1,
    fun i => l₁ (idx.symm i).1 (idx.symm i).2.1, fun i => l₂ (idx.symm i).1 (idx.symm i).2.1,
    fun i => u₁ (idx.symm i).1 (idx.symm i).2.2, fun i => u₂ (idx.symm i).1 (idx.symm i).2.2,
    fun x g₁ g₂ => ?_⟩
  change H x (g₁, g₂) = _
  let S (i : I) := ω i.1 x * (smoothDualPairing σ₁ (l₁ i.1 i.2.1) (σ₁ g₁ (u₁ i.1 i.2.2)) *
    smoothDualPairing σ₂ (l₂ i.1 i.2.1) (σ₂ g₂ (u₂ i.1 i.2.2)))
  calc
    H x (g₁, g₂) = ∑ i, ω i x * H (x₀ i) (g₁, g₂) := hx₀ (g₁, g₂) x
    _ = ∑ i : I, S i := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type, hsample, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = _ := Fintype.sum_equiv idx _ _ (fun i => by dsimp only; rw [idx.symm_apply_apply])

end TensorExpansion

end Langlands.GodementJacquet.SimpleAlgebra
