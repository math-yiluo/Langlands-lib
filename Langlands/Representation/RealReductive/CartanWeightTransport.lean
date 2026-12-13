import Langlands.Representation.RealReductive.TranslatedCartanNumerator
import Langlands.Representation.RealReductive.CompactCartanSliceChamber
import Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
import Langlands.Representation.RealReductive.FiniteDimensionalCartanTrace
import Langlands.Representation.RealReductive.CompactCartanCasimirEigenspace

/-! # Transport of the unique shift from the compact Cartan -/
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤

variable {𝔠 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔠 →ₗ[ℝ] ℂ)}
  {V : Type i} [AddCommGroup V] [Module ℂ V]

/-- A linear transport of real Cartan parameters (with complex values)
preserves the central characters and carries the given module's weight
vectors to weight vectors via one fixed automorphism. -/
def IsCartanWeightTransport (h𝔠 : R.IsCompactCartan 𝔠) (hΔ : R.IsPositiveSystem 𝔠 Δ)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : (𝔠 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)) : Prop :=
  (∀ ν, R.cartanSliceParameterCharacter h𝔱 (R.cartanSliceForm 𝔱 (τ ν)) =
    R.compactCartanCentralCharacter h𝔠 hΔ ν) ∧
  ∃ U : V ≃ₗ[ℂ] V, ∀ ν x, x ∈ R.compactCartanWeightSpace d ν →
    U x ∈ R.compactCartanWeightSpace d (τ ν)

def cartanSliceFormLinear : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℂ] (H →ₗ[ℂ] ℂ) :=
  (LinearMap.lcomp ℂ ℂ (R.cartanSliceEquiv 𝔱).symm.toLinearEquiv.toLinearMap).comp
    (LinearMap.liftBaseChangeEquiv ℂ).toLinearMap

set_option maxHeartbeats 600000 in
theorem compactCartanSliceBasis_rho {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀)
    (X₁ : 𝔱) (h𝔱 : R.IsCompactCartan 𝔱) :
    B.toWeightBasis.rho (R.cartanSliceChamber 𝔱 X₁) =
      R.cartanSliceForm 𝔱 (rho (R.positiveRootsOf 𝔱 X₁)) := by
  classical
  let Δ := R.positiveRootsOf 𝔱 X₁
  have hfinite : Δ.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    fun _ h => h.1
  have hre (i : Fin B.basis.n) :
      (B.toWeightBasis.w i (R.cartanSliceChamber 𝔱 X₁)).re = (B.label i X₁).im := by
    change (R.cartanSliceForm 𝔱 (B.label i) (R.cartanSliceChamber 𝔱 X₁)).re = _
    simp [cartanSliceChamber, R.complexCartanForm_one, Complex.mul_re]
  have hpos (i : Fin B.basis.n) : 0 < (B.label i X₁).im ↔ B.label i ∈ Δ := by
    refine ⟨fun hi => ⟨B.isRoot_label i (fun hz => ?_), hi⟩, fun h => h.2⟩
    simp [hz] at hi
  let S : Finset (Fin B.basis.n) := Finset.univ.filter
    (fun i => 0 < (B.toWeightBasis.w i (R.cartanSliceChamber 𝔱 X₁)).re)
  have hmem {i} : i ∈ S ↔ B.label i ∈ Δ := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hre, hpos]
  have hsum : ∑ i ∈ S, B.label i = ∑ α ∈ hfinite.toFinset, α := by
    refine Finset.sum_nbij B.label (fun i hi => ?_) (fun i hi j _ hij => ?_)
      (fun α hα => ?_) (fun _ _ => rfl)
    · exact hfinite.mem_toFinset.mpr (hmem.mp hi)
    · exact B.toWeightBasis.line i j
        (B.toWeightBasis.ne_zero_of_re_ne_zero (a := i) (X := R.cartanSliceChamber 𝔱 X₁)
          (ne_of_gt ((hre i).symm ▸ (hmem.mp hi).2)))
        (congrArg (R.cartanSliceForm 𝔱) hij)
    · have hα' : α ∈ Δ := hfinite.mem_toFinset.mp hα
      obtain ⟨i, hi⟩ := B.exists_label α hα'.1
      exact ⟨i, hmem.mpr (hi.symm ▸ hα'), hi⟩
  change (2 : ℂ)⁻¹ • ∑ i ∈ S, R.cartanSliceFormLinear (B.label i) =
    R.cartanSliceFormLinear ((2 : ℂ)⁻¹ • ∑ᶠ α ∈ Δ, α)
  rw [map_smul, finsum_mem_eq_finite_toFinset_sum _ hfinite, ← hsum, map_sum]

set_option maxHeartbeats 600000 in
theorem cartanSliceParameterCharacter_compact (h𝔠 : R.IsCompactCartan 𝔠)
    (hΔ : R.IsPositiveSystem 𝔠 Δ) (ν : 𝔠 →ₗ[ℝ] ℂ) :
    R.cartanSliceParameterCharacter h𝔠.1 (R.cartanSliceForm 𝔠 ν) =
      R.compactCartanCentralCharacter h𝔠 hΔ ν := by
  have ⟨X₀, hX₀, hΔ₀⟩ := hΔ
  obtain ⟨B⟩ := R.nonempty_compactCartanSliceBasis 𝔠 h𝔠 X₀ hX₀
  apply AlgHom.ext
  intro z
  rw [← R.highestWeightVermaCentralCharacter_cartanSlice h𝔠 hΔ hΔ₀ B ν z]
  have he := highestWeightParameterCharacter_eq_verma
    (R.isSplitCartan_cartanSliceSubalgebra 𝔠 h𝔠.1) B.isRealRegular B.toWeightBasis
    (R.cartanSliceForm 𝔠 ν) (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)
  rw [R.compactCartanSliceBasis_rho B X₀ h𝔠, ← hΔ₀] at he
  have hsub : R.cartanSliceForm 𝔠 (ν - rho Δ) =
      R.cartanSliceForm 𝔠 ν - R.cartanSliceForm 𝔠 (rho Δ) :=
    map_sub R.cartanSliceFormLinear ν (rho Δ)
  rw [← hsub] at he
  exact he

theorem isCartanWeightTransport_id (h𝔠 : R.IsCompactCartan 𝔠) (hΔ : R.IsPositiveSystem 𝔠 Δ)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    R.IsCartanWeightTransport h𝔠 hΔ h𝔠.1 d LinearMap.id :=
  ⟨R.cartanSliceParameterCharacter_compact h𝔠 hΔ, LinearEquiv.refl _ _, fun _ _ h => h⟩

set_option maxHeartbeats 700000 in
theorem exists_perm_cartanSliceForm {J : Type j} [Fintype J] (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} (b : Module.Basis J ℂ V)
    (wt : J → 𝔱 →ₗ[ℝ] ℂ) (hb : ∀ i, b i ∈ R.compactCartanWeightSpace d (wt i))
    (s : W) : ∃ p : Equiv.Perm J, ∀ i, R.cartanSliceForm 𝔱 (wt (p i)) =
      s.val (R.cartanSliceForm 𝔱 (wt i)) := by
  let d' := d.comp (e𝔤).symm.toLieHom
  refine exists_perm_weightBasis (d := d') b (fun i => R.cartanSliceForm 𝔱 (wt i)) ?_
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) s
  intro i x
  obtain ⟨y, rfl⟩ := (eH).surjective x
  change _ = R.cartanSliceForm 𝔱 (wt i) (eH y) • b i
  rw [R.cartanSliceForm_apply_transport]
  change d ((e𝔤).symm (e𝔤 (y : R.complexLieAlgebra))) (b i) = _
  rw [LieEquiv.symm_apply_apply]
  have hm := hb i
  rw [R.compactCartanWeightSpace_eq_lieHomWeightSpace] at hm
  exact mem_lieHomWeightSpace.mp hm y

set_option maxHeartbeats 1800000 in
private theorem uniqueWallShift_of_transport {J : Type j} [Fintype J]
    (h𝔠 : R.IsCompactCartan 𝔠) (hΔ : R.IsPositiveSystem 𝔠 Δ)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    {τ : (𝔠 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)} (ht : R.IsCartanWeightTransport h𝔠 hΔ h𝔱 d τ)
    {lam mu : 𝔠 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔠 Δ lam)
    (b : Module.Basis J ℂ V) (wt : J → 𝔠 →ₗ[ℝ] ℂ)
    (hb : ∀ i, b i ∈ R.compactCartanWeightSpace d (wt i))
    (j₀ : J) (h₀ : wt j₀ = -mu)
    (hline : R.compactCartanWeightSpace d (-mu) = ℂ ∙ b j₀)
    (hweights : R.HasPositiveRootShiftWeights Δ (-mu) d) :
    IsUniqueWallShift W (R.cartanSliceForm 𝔱 (τ lam)) (R.cartanSliceForm 𝔱 (τ (lam + mu)))
      (fun i => R.cartanSliceForm 𝔱 (τ (wt i))) := by
  obtain ⟨hc, U, hU⟩ := ht
  have hw (i : J) : (b.map U) i ∈ R.compactCartanWeightSpace d (τ (wt i)) := by
    rw [Module.Basis.map_apply]
    exact hU _ _ (hb i)
  refine isUniqueWallShift_of_perm W (R.cartanSliceForm 𝔱 (τ lam))
    (R.cartanSliceForm 𝔱 (τ (lam + mu))) (fun i => R.cartanSliceForm 𝔱 (τ (wt i)))
    (R.exists_perm_cartanSliceForm h𝔱 (b.map U) (fun i => τ (wt i)) hw) j₀ ?_ ?_
  · change R.cartanSliceFormLinear (τ (lam + mu)) + R.cartanSliceFormLinear (τ (wt j₀)) = _
    rw [← map_add, ← map_add, h₀, add_neg_cancel_right]
    rfl
  intro j hj
  have hne : R.compactCartanWeightSpace d (wt j) ≠ ⊥ := by
    intro h
    have hm := hb j
    rw [h, Submodule.mem_bot] at hm
    exact b.ne_zero _ hm
  obtain ⟨roots, hroots, he⟩ := hweights.2 _ hne
  have hχ := (R.cartanSliceParameterCharacter_eq_iff h𝔱
    (R.cartanSliceForm 𝔱 (τ (lam + mu)) + R.cartanSliceForm 𝔱 (τ (wt j)))
    (R.cartanSliceForm 𝔱 (τ lam))).mpr hj
  have hadd : R.cartanSliceForm 𝔱 (τ (lam + mu)) + R.cartanSliceForm 𝔱 (τ (wt j)) =
      R.cartanSliceForm 𝔱 (τ (lam + roots.sum)) := by
    change R.cartanSliceFormLinear (τ (lam + mu)) + R.cartanSliceFormLinear (τ (wt j)) = _
    rw [← map_add, ← map_add, he, show lam + mu + (-mu + roots.sum) = lam + roots.sum by abel]
    rfl
  rw [hadd, hc, hc] at hχ
  have hnil := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive h𝔠 hΔ hlam hdom hroots
    (DFunLike.congr_fun hχ R.traceCasimir)
  have hm := hb j
  rw [he, hnil, List.sum_nil, add_zero, hline] at hm
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hm
  by_contra hn
  have hv := congrArg (b.coord j) hz
  rw [map_smul] at hv
  simp [Module.Basis.coord_apply, hn, Finsupp.single_eq_of_ne] at hv

variable {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
local notation "V₀" => harishChandraSpace R F.toFrechet

set_option maxHeartbeats 1400000 in
/-- The irreducible tensor factor supplies the unique shift basis on any
Cartan reached by a weight transport from the original compact Cartan. -/
theorem hasCartanWallShiftBasis_of_transport [ConnectedSpace G]
    (h𝔠 : R.IsCompactCartan 𝔠) (hΔ : R.IsPositiveSystem 𝔠 Δ)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {ρ : Representation ℂ R.maximalCompact V₀}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V₀}
    {τ : (𝔠 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)} (ht : R.IsCartanWeightTransport h𝔠 hΔ h𝔱 d τ)
    {lam mu : 𝔠 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔠 Δ lam)
    (hF : F.IsIrreducible) (hHC : IsHarishChandraModuleOf R F.toFrechet ρ d)
    {f : V₀} (hf : f ≠ 0) (hη : f ∈ R.compactCartanWeightSpace d (-mu))
    (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔠 (-α), d Y f = 0) :
    R.HasCartanWallShiftBasis F (R.cartanSliceForm 𝔱 (τ lam))
      (R.cartanSliceForm 𝔱 (τ (lam + mu))) := by
  obtain ⟨hweights, hline⟩ := R.compactCartanWeightSpaces_of_cyclic_lowestWeight h𝔠 hΔ hη hkill
    (finiteDimensionalCyclicLieSubmodule_eq_top hF hHC hf)
  have : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  have : FiniteDimensional ℂ V₀ := FiniteDimensional.of_injective (V₀).subtype Subtype.val_injective
  obtain ⟨J, b, wt, j₀, hb₀, hb⟩ := R.exists_compactCartanWeightBasis_containing hf hη hweights.1
  have : Finite J := Module.Finite.finite_basis b
  let : Fintype J := Fintype.ofFinite J
  let k := Fintype.equivFin J
  let c := b.reindex k
  let μ := fun i => wt (k.symm i)
  have hc (i) : c i ∈ R.compactCartanWeightSpace d (μ i) := by
    rw [show c = b.reindex k by rfl, Module.Basis.reindex_apply]
    exact hb _
  have hc₀ : c (k j₀) = f := by
    rw [show c = b.reindex k by rfl, Module.Basis.reindex_apply, k.symm_apply_apply, hb₀]
  have hbot : μ (k j₀) = -mu := by
    apply LinearMap.ext
    intro X
    have h := (R.mem_compactCartanWeightSpace.mp (hc (k j₀))) X
    rw [hc₀] at h
    exact smul_left_injective ℂ hf (h.symm.trans ((R.mem_compactCartanWeightSpace.mp hη) X))
  obtain ⟨U, hU⟩ := ht.2
  let e := R.finiteDimensionalHarishChandraEquiv F
  refine ⟨Fintype.card J, c.map (U.trans e), fun i => τ (μ i), ?_,
    R.uniqueWallShift_of_transport h𝔠 hΔ h𝔱 ht hlam hdom c μ hc (k j₀) hbot
      (by rw [hc₀, hline]) hweights⟩
  intro X i
  rw [Module.Basis.map_apply]
  exact finiteDimensionalAction_exp_of_mem_weight hHC (hU _ _ (hc i)) X

end Langlands.RealReductive.RealReductiveGroup
