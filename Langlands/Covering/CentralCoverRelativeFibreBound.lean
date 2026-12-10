import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Global.AdelicCuspidalExponentFibreBound

/-! Passing from relative chamber bounds to Iwasawa height fibres on a covering. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set TensorProduct
open scoped Classical CategoryTheory.MonObj NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints PositiveRealTorus AdelicSiegelFactors StandardParabolicFamily

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p ⟨∅, empty_subset _⟩) K)
  (R : StandardIndex F G fam.i fam.ν) (hKR : IsIwasawaCompact (fam.p R) K) (f : E → ℂ)

local notation "A" => AdelicGroupPoints F G
local notation "B₀" => (Subtype.mk ∅ (empty_subset (simpleRelativeRoots fam.i fam.ν)) :
  StandardIndex F G fam.i fam.ν)
local notation "aG" => positiveMap F G fam.T fam.i fam.T (𝟙 fam.T)
local notation "K̃" => (π ⁻¹' (K : Set A))

/-- Bounds on relative chambers for a rationally invariant function imply
boundedness on each fibre of the base parabolic's Iwasawa height. -/
def CoverRelativeFibreBoundStatement : Prop :=
  have := hπ
  have := hσ
  have := hK
  have := ‹IsTopologicalGroup E›
  (∀ q : rationalSubgroup F G, q.val ∈ rationalImage F (fam.p R) → ∀ x, f (σ q * x) = f x) →
  (∀ (Φ : Set (Vstar fam.T)),
    Submodule.span ℝ (((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' R.val) ∪ Φ) = ⊤ →
    Φ ⊆ corootAnnihilator fam.i fam.coroots R.val →
    ∀ (b : ℝ≥0ˣ) (B : ℝ), 0 ≤ B → ∀ (Ω : Set A), IsCompact Ω →
      Ω ⊆ ((map F (fam.P B₀) G (fam.p B₀)).toMonoidHom.range : Set A) →
    ∀ (Yf : Set (FiniteAdelicGroupPoints F G)), IsCompact Yf →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : E, π p ∈ Ω → ∀ (a : intrinsicSubgroup F fam.T) (H : V fam.T),
      cocharacterFunctional H = characterLog F fam.T.toGrp a.val →
      (∀ α ∈ R.val, b ≤ normCharacter F fam.T α a) → (∀ φ ∈ Φ, |pair fam.T φ H| ≤ B) →
      ∀ t : E, π t = aG a → ∀ k ∈ K̃, finite F G (π (p * t * k)) ∈ Yf → ‖f (p * t * k)‖ ≤ C) →
  ∀ H₀ : RealCharacterDual F (fam.P R), ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
    hKR.height (π x) = H₀ → ‖f x‖ ≤ C

set_option maxHeartbeats 2400000 in
theorem coverRelativeFibreBound : CoverRelativeFibreBoundStatement fam hπ hσ hK R hKR f := by
  intro hRat hRegion H₀
  let : IsClosedImmersion (fam.p R).hom.hom.left := (fam.isCompatible R).parabolic.isClosedSubgroup
  have hT : IsSplitTorus fam.T.toGrp := fam.maximalSplit.1.1
  let := hT.finite_realCharacterSpace
  obtain ⟨Ω, b, hΩ, hΩP, hΩlog, hcov⟩ := fam.exists_relativeSiegelCover hK R
  let W := corootAnnihilator fam.i fam.coroots R.val
  let : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  let : Module.Finite ℝ W := FiniteDimensional.finiteDimensional_submodule W
  let bw := Module.finBasis ℝ W
  let Φ : Set (Vstar fam.T) := Set.range fun i => (bw i : Vstar fam.T)
  have hΦR : Φ ⊆ W := by rintro _ ⟨i, rfl⟩; exact (bw i).property
  have hspanΦ : Submodule.span ℝ Φ = W := by
    have h := congrArg (Submodule.map W.subtype) bw.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
    exact h
  have hspan : Submodule.span ℝ (((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' R.val) ∪
      Φ) = ⊤ := by
    rw [Submodule.span_union, hspanΦ]
    exact fam.span_roots_sup_corootAnnihilator R
  choose m hm using fun i : Fin (Module.finrank ℝ W) =>
    fam.exists_parabolicParameter_of_mem_corootAnnihilator R (bw i).property
  let B := ∑ i, |realParameterPairing F (fam.P R) (m i) H₀|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  let Yf := finite F G '' Ω * finite F G '' (K : Set A)
  have hYf : IsCompact Yf := (hΩ.image (finite F G).continuous).mul (hK.isCompact.image (finite F G).continuous)
  obtain ⟨C, hC, hBound⟩ := hRegion Φ hspan hΦR b B hB Ω hΩ hΩP Yf hYf
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨q, p, hp, a, ha, k, hk, heq⟩ := hcov (π x)
  obtain ⟨H, hH⟩ := exists_cocharacterFunctional_eq hT (characterLog F fam.T.toGrp a.val)
  obtain ⟨y, hy, hy0⟩ := hΩlog p hp
  have hheight : hKR.height (p * aG a * k) = H₀ := by rw [heq, hKR.height_rational_mul, hx]
  have hΦ (φ : Vstar fam.T) (hφ : φ ∈ Φ) : |pair fam.T φ H| ≤ B := by
    obtain ⟨i, rfl⟩ := hφ
    have h := fam.realParameterPairing_height_mul R hKR hy hy0 a H hH hk (m i)
    rw [hheight, hm i] at h
    rw [← h]
    exact Finset.single_le_sum (f := fun i => |realParameterPairing F (fam.P R) (m i) H₀|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  let qA := map F (fam.P R) G (fam.p R) (rational F (fam.P R) q)
  have hqA : qA ∈ rationalImage F (fam.p R) := ⟨q, rfl⟩
  let q₀ : rationalSubgroup F G := ⟨qA, rationalImage_le_rationalSubgroup (F := F) (fam.p R) hqA⟩
  obtain ⟨pLift, hpLift⟩ := hπ.surjective p
  obtain ⟨t, ht⟩ := hπ.surjective (aG a)
  let kLift := (pLift * t)⁻¹ * (σ q₀ * x)
  have hkLift : π kLift = k := by
    change p * aG a * k = qA * π x at heq
    change π ((pLift * t)⁻¹ * (σ q₀ * x)) = k
    rw [map_mul, map_inv, map_mul, hpLift, ht, map_mul, show π (σ q₀) = qA from hσ q₀, ← heq]
    exact inv_mul_cancel_left _ _
  have hproduct : pLift * t * kLift = σ q₀ * x := mul_inv_cancel_left _ _
  have hfin : finite F G (π (pLift * t * kLift)) ∈ Yf := by
    simp only [map_mul, hpLift, ht, hkLift,
      finite_positiveMap F G fam.T fam.i fam.T (𝟙 fam.T) hT, mul_one]
    exact Set.mul_mem_mul ⟨p, hp, rfl⟩ ⟨k, hk, rfl⟩
  have hkMem : kLift ∈ K̃ := show π kLift ∈ K from hkLift.symm ▸ hk
  have h := hBound pLift (hpLift.symm ▸ hp) a H hH ha hΦ t ht kLift hkMem hfin
  rw [hproduct, hRat q₀ hqA] at h
  exact h

end Langlands.Covering.CentralCover
