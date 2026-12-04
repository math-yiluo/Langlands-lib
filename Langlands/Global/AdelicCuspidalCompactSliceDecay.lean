import Langlands.Global.AdelicLeviCuspFormRapidDecayProof
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicTestFunctionCompactAverage

/-! # Rapid decay of Levi cusp slices uniformly in the compact variable -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints RepresentationGrowth Automorphic.GroupSchemeFunctions

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "jM" => fam.l J ≫ fam.p J
local notation "leviMap" => map F M G jM
local notation "Kinf" => K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))

variable (K) in
/-- A uniform weighted bound on the compact Levi slices of `ψ`: for one
constant `B ≥ 0`, each class of the norm-one rational Levi quotient has a
representative `m` with `‖ψ (m k)‖ · H(m)^e ≤ B` for every `k ∈ K`, where `H`
is the adelic height of `rho`. -/
def HasUniformCompactSliceBound {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (ψ : A → ℂ) (e : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ q : NormOneRationalQuotient F M,
    ∃ m : normOneSubgroup F M, LeftCosetSpace.mk (rationalNormOneSubgroup F M) m = q ∧
      ∀ k : K, ‖ψ (leviMap m.val * k.val)‖ * adelicHeight F G rho (leviMap m.val) ^ e ≤ B

set_option maxHeartbeats 1500000 in
/-- For a function on the parabolic quotient with cuspidal compact
Levi slices, the weighted bound on a norm-one Levi representative
can be made uniform over the maximal compact. The representative
works simultaneously for all its compact translates. Here `K` is maximal
compact in `G(𝔸)` and its inverse image under the Levi embedding is
maximal compact in `M(𝔸)`. -/
theorem exists_uniformWeightedBound_of_cuspidalCompactSlices
    (hK : IsMaximalCompactSubgroup F G K)
    (hKM : IsMaximalCompactSubgroup F M (K.comap (leviMap).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (ψ : A → ℂ)
    (hψ : fam.IsAutomorphicOn hsmooth Kinf rho J ψ)
    (hslice : ∀ k : K, fam.IsLeviCuspForm Kinf rho J (fun m => ψ (leviMap m * k.val)))
    (e : ℝ) : fam.HasUniformCompactSliceBound J K rho ψ e := by
  classical
  unfold HasUniformCompactSliceBound
  let rhoM : MatrixRepresentation M (Fin N) := jM ≫ rho
  let H := adelicHeight F M rhoM
  let hsM := fam.leviSmooth J
  let hcalc := adelicDifferentialCommutator_of_smooth F M hsM
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (M).X.hom := hM.isAffineHom
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨L, hL, hfix⟩ := hψ.2.1.2.2
  obtain ⟨n, k₀, a, ha, _, hfinite⟩ := exists_maximalCompact_rightTranslate_decomposition K hK
    hψ.2.1.1 hψ.2.2.1 L hL hfix
  obtain ⟨S, hS, hScover, hdecay⟩ := adelicNormOneCuspidalRapidDecay hsM rhoM hM hN
  have hKinf := fam.leviInfiniteCompact_isMaximal J K hKM
  obtain ⟨p, hp⟩ := exists_nat_ge e
  have hBounds (i : Fin n) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ m ∈ S, ‖ψ (leviMap m * (k₀ i).val)‖ * H m ^ e ≤ C := by
    let f : AdelicGroupPoints F M → ℂ := fun m => ψ (leviMap m * (k₀ i).val)
    obtain ⟨⟨hΓ, hsm, hKfin, hZ, hg⟩, hcusp⟩ := hslice (k₀ i)
    obtain ⟨R, hR, hderiv⟩ := exists_uniformGrowth_functionInfiniteSlices F M hsM hcalc rhoM
      hN hM (fam.leviInfiniteCompact Kinf J) hKinf f hsm.2.1 hKfin hZ hg
    have hGrowth : ∀ s : List (InfiniteAdelicGroupPoints.smoothModel F (fam.leviDim J)), ∃ C : ℝ, 0 ≤ C ∧
        ∀ m, ‖adelicIteratedDirectionalValue hsM s f m‖ ≤ C * H m ^ R := by
      intro s
      obtain ⟨C, hC, h⟩ := hderiv (adelicDirectionalWordEnveloping hsM s)
      refine ⟨C, hC, fun m => ?_⟩
      rw [← pair_projections F M m,
        plotSmoothEnvelopingAction_directionalWord_slice hsM hcalc s f _ (hsm.2.1 _)]
      exact h _ _
    obtain ⟨C, hC, h⟩ := hdecay f hsm hΓ hcusp R hR hGrowth p
    refine ⟨C, hC, fun m hm => ?_⟩
    exact (mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_adelicHeight F M rhoM hN m) hp)
      (norm_nonneg _)).trans (h m hm)
  choose C hC hBound using hBounds
  have hCoeff (i : Fin n) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k : K, ‖a i k‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_range (ha i).norm).bddAbove
    exact ⟨max D 0, le_max_right _ _, fun k => (hD ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  choose D hD hCoeff using hCoeff
  refine ⟨∑ i, D i * C i, Finset.sum_nonneg (fun i _ => mul_nonneg (hD i) (hC i)), ?_⟩
  intro q
  obtain ⟨m, rfl⟩ := LeftCosetSpace.mk_surjective (rationalNormOneSubgroup F M) q
  obtain ⟨y, hy⟩ := hScover m
  let r : rationalNormOneSubgroup F M := ⟨rationalNormOne F M y, y, rfl⟩
  refine ⟨(r : normOneSubgroup F M) * m, LeftCosetSpace.mk_subgroup_mul _ r m, fun k => ?_⟩
  let x := rational F M y * m.val
  change ‖ψ (leviMap x * k.val)‖ * adelicHeight F G rho (leviMap x) ^ e ≤ _
  rw [adelicHeight_map_eq_adelicHeight_comp, hfinite]
  change ‖∑ i, a i k * ψ (leviMap x * (k₀ i).val)‖ * H x ^ e ≤ _
  calc
    _ ≤ (∑ i, ‖a i k * ψ (leviMap x * (k₀ i).val)‖) * H x ^ e := by
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.rpow_nonneg
        (zero_le_one.trans (one_le_adelicHeight F M rhoM hN x)) _)
    _ = ∑ i, ‖a i k‖ * (‖ψ (leviMap x * (k₀ i).val)‖ * H x ^ e) := by
      simp only [Finset.sum_mul, norm_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul (hCoeff i k) (hBound i x hy)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
          (zero_le_one.trans (one_le_adelicHeight F M rhoM hN x)) _)) (hD i)

end Langlands.Global.StandardParabolicFamily
