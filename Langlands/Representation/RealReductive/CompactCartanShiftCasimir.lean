import Langlands.Representation.RealReductive.CompactCartanBottomTensorCasimir
import Langlands.Representation.RealReductive.CompactCartanCasimirEigenspace

/-! # The trace Casimir at the bottom compact highest weight after a shift by `2ρ` -/

noncomputable section

open scoped TensorProduct
open LieModule Langlands.Algebra.HarishChandra

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱

/-- The compact highest weight associated to a Harish-Chandra parameter and
its chosen positive system. -/
def compactCartanLowestKTypeWeight (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (lam : 𝔱 →ₗ[ℝ] ℂ) : 𝔱 →ₗ[ℝ] ℂ :=
  lam + rho Δ - 2 • rho (R.compactPositiveRoots Δ)

theorem isPositiveSystem_neg_image (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    R.IsPositiveSystem 𝔱 ((Neg.neg : (𝔱 →ₗ[ℝ] ℂ) → (𝔱 →ₗ[ℝ] ℂ)) '' Δ) := by
  obtain ⟨X₀, hX₀, rfl⟩ := hΔ
  refine ⟨-X₀, fun α hα => by simpa only [map_neg, neg_ne_zero] using hX₀ α hα, ?_⟩
  ext α
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨(compactCartanRootNegation R 𝔱 h𝔱 β hβ.1).2,
      by simpa only [LinearMap.neg_apply, map_neg, neg_neg] using hβ.2⟩
  · intro hα
    refine ⟨-α, ⟨(compactCartanRootNegation R 𝔱 h𝔱 α hα.1).2, ?_⟩, neg_neg α⟩
    exact (by simpa only [LinearMap.neg_apply, map_neg] using hα.2)

private theorem complexDagger_involutive_on_complexLieAlgebra :
    Function.Involutive R.complexDagger := by
  intro X
  induction X using TensorProduct.inductionOn with
  | tmul z Y => simp only [complexDagger_tmul, Complex.conj_conj, daggerLie_daggerLie]
  | add X Y hX hY => simp only [map_add, hX, hY]

private theorem complexLieCartan_complexDagger_comm (X : L) :
    R.complexLieCartan (R.complexDagger X) = R.complexDagger (R.complexLieCartan X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z Y => simp [complexDagger_tmul, lieCartan]
  | add X Y hX hY => simp only [map_add, hX, hY]

theorem isCompactRoot_neg_iff (h𝔱 : R.IsCompactCartan 𝔱) (α : 𝔱 →ₗ[ℝ] ℂ) :
    R.IsCompactRoot 𝔱 (-α) ↔ R.IsCompactRoot 𝔱 α := by
  have hneg (β : 𝔱 →ₗ[ℝ] ℂ) (hβ : R.IsCompactRoot 𝔱 β) : R.IsCompactRoot 𝔱 (-β) := by
    refine ⟨(compactCartanRootNegation R 𝔱 h𝔱 β hβ.1).2, ?_⟩
    intro X hX
    change X ∈ R.kAlgebra
    by_cases h0 : X = 0
    · simpa only [h0] using R.kAlgebra.zero_mem
    have hd (Y : R.lieAlgebra) (hY : Y ∈ 𝔱) : R.daggerLie Y ∈ 𝔱 := by
      have h := (R.mem_realKAlgebra.mp (h𝔱.2 hY))
      change (R.daggerLie Y : A) = -(Y : A) at h
      rw [show R.daggerLie Y = -Y from Subtype.ext h]
      exact 𝔱.neg_mem hY
    have hDX : R.complexDagger X ∈ R.rootSpace 𝔱 β := by
      change R.complexDagger X ∈ R.cartanRootSpace 𝔱 β
      simpa only [neg_neg] using
        (R.complexDagger_mem_neg_and_ne_zero hd hX h0).1
    have hfix := R.mem_kAlgebra_iff_complexLieCartan.mp (hβ.2 hDX)
    rw [R.complexLieCartan_complexDagger_comm X] at hfix
    exact R.mem_kAlgebra_iff_complexLieCartan.mpr
      (R.complexDagger_involutive_on_complexLieAlgebra.injective hfix)
  exact ⟨fun h => neg_neg α ▸ hneg (-α) h, hneg α⟩

theorem compactPositiveRoots_neg_image (h𝔱 : R.IsCompactCartan 𝔱) :
    R.compactPositiveRoots ((Neg.neg : (𝔱 →ₗ[ℝ] ℂ) → (𝔱 →ₗ[ℝ] ℂ)) '' Δ) =
      (Neg.neg : (𝔱 →ₗ[ℝ] ℂ) → (𝔱 →ₗ[ℝ] ℂ)) '' R.compactPositiveRoots Δ := by
  ext α
  simp only [compactPositiveRoots, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, hc⟩
    exact ⟨β, ⟨hβ, (R.isCompactRoot_neg_iff h𝔱 β).mp hc⟩, rfl⟩
  · rintro ⟨β, ⟨hβ, hc⟩, rfl⟩
    exact ⟨⟨β, hβ, rfl⟩, (R.isCompactRoot_neg_iff h𝔱 β).mpr hc⟩

private theorem rho_neg_image (P : Set (𝔱 →ₗ[ℝ] ℂ)) :
    rho ((Neg.neg : (𝔱 →ₗ[ℝ] ℂ) → (𝔱 →ₗ[ℝ] ℂ)) '' P) = -rho P := by
  let p : 𝔱 →ₗ[ℝ] 𝔱 := -LinearMap.id
  have hcomp (α : 𝔱 →ₗ[ℝ] ℂ) : α.comp p = -α := by ext X; simp [p]
  have hp : Function.Surjective p := fun X => ⟨-X, by simp [p]⟩
  simpa only [hcomp] using (rho_image_comp_of_surjective p hp P)

private theorem re_eq_zero_of_two_nsmul_eq_root_sum
    (h𝔱 : R.IsCompactCartan 𝔱) {μ : 𝔱 →ₗ[ℝ] ℂ}
    (P : Finset (𝔱 →ₗ[ℝ] ℂ)) (hP : ∀ α ∈ P, R.IsRoot 𝔱 α)
    (hμ : ∑ α ∈ P, α = 2 • μ) (X : 𝔱) : (μ X).re = 0 := by
  let evalRe : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.applyₗ X
  have h : evalRe (2 • μ) = 0 := by
    rw [← hμ, map_sum]
    exact Finset.sum_eq_zero fun α hα => (compactCartanRootNegation R 𝔱 h𝔱 α (hP α hα)).1 X
  rw [map_nsmul, two_nsmul] at h
  change (μ X).re + (μ X).re = 0 at h
  linarith

private theorem rho_isImaginary (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∀ X, (rho Δ X).re = 0 :=
  R.re_eq_zero_of_two_nsmul_eq_root_sum h𝔱 (R.positiveRootsFinset h𝔱 hΔ)
    (fun _ hα => hΔ.isRoot R 𝔱 ((R.mem_positiveRootsFinset h𝔱 hΔ).mp hα))
    (R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ)

private theorem compactRho_isImaginary (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∀ X, (rho (R.compactPositiveRoots Δ) X).re = 0 :=
  R.re_eq_zero_of_two_nsmul_eq_root_sum h𝔱 (R.compactPositiveRootsFinset h𝔱 hΔ)
    (fun _ hα => ((R.mem_compactPositiveRootsFinset h𝔱 hΔ).mp hα).2.1)
    (R.sum_compactPositiveRootsFinset_eq_two_rho h𝔱 hΔ)

/-- On a highest weight vector of weight `lam - ρ`, the trace Casimir
has the scalar of the compact Cartan parameter `lam`. -/
theorem lift_traceCasimir_apply_of_compactCartanHighestWeight (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) {x : V}
    (hx : x ∈ R.compactCartanHighestWeightSpace Δ d (lam - rho Δ)) :
    UniversalEnvelopingAlgebra.lift ℂ d (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) x =
      R.compactCartanCasimirValue Δ lam • x := by
  obtain ⟨hxw, hxk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx
  have hchamber := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hchamber
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let X := -Complex.I • R.complexCartanOne X₀
  let ν := R.complexCartanForm (lam - rho Δ)
  let hab := R.isLieAbelian_complexCartan h𝔱.1
  have hpos i := (R.sortedWeightBasis_realWeight_pos_iff hΔX₀ S hw hb i).mp
  let act := LinearMap.applyₗ (R := ℂ) x ∘ₗ d.toLinearMap
  have hkill : ∀ y ∈ positiveRootSubmodule H X, d y x = 0 := by
    rw [positiveRootSubmodule_eq_span S.b S.w S.mem]
    have hspan : Submodule.span ℂ (S.b '' {i | 0 < realWeight S.w X i}) ≤ act.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact LinearMap.mem_ker.mpr (hxk (α i) (hpos i hi) (S.b i) (hb i))
    exact fun y hy => LinearMap.mem_ker.mp (hspan hy)
  have hwt (Y : H) : d (Y : L) x = ν Y • x := by
    have he := R.complexCartan_ext (f := act ∘ₗ (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
      (g := (LinearMap.toSpanSingleton ℂ V x).comp ν) ?_
    · exact LinearMap.congr_fun he Y
    · intro Z
      change d (R.complexCartanOne Z : L) x = ν (R.complexCartanOne Z) • x
      rw [R.coe_complexCartanOne, R.complexCartanForm_one]
      exact R.mem_compactCartanWeightSpace.mp hxw Z
  have hχ := R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ lam
  obtain ⟨-, -, W, _, _, π, w, hw₀, hwkill, hwwt, -, hwcentral⟩ := hχ
  obtain ⟨hwkill', hwwt'⟩ := R.highestWeight_of_compactCartanParameter
    h𝔱 S hb hpos π w hwkill hwwt
  have he : S.highestWeightCharacter hab ν R.traceCasimir =
      R.compactCartanCentralCharacter h𝔱 hΔ lam R.traceCasimir :=
    smul_left_injective ℂ hw₀
      ((S.lift_apply_eq_highestWeightCharacter_smul hab ν π w hwkill' hwwt' R.traceCasimir).symm.trans
        (hwcentral R.traceCasimir))
  rw [S.lift_apply_eq_highestWeightCharacter_smul hab ν d x hkill hwt R.traceCasimir, he,
    R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ hlam]

/-- On a lowest weight vector of weight `-2ρ`, the noncompact Casimir has
scalar `4⟨ρ - ρ_K, ρ⟩`. -/
theorem traceCasimirNoncompactAction_apply_of_two_rho_bottom
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ F) {f : F}
    (hfw : f ∈ R.compactCartanWeightSpace d (-(2 • rho Δ)))
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0) :
    R.traceCasimirNoncompactAction d f =
      ((4 * R.rootPairing 𝔱 (rho Δ - rho (R.compactPositiveRoots Δ)) (rho Δ) : ℝ) : ℂ) • f := by
  let Δ' : Set (𝔱 →ₗ[ℝ] ℂ) := Neg.neg '' Δ
  let r := rho Δ
  let k := rho (R.compactPositiveRoots Δ)
  let η := -(2 • r)
  let lam' := η + rho Δ'
  have hΔ' : R.IsPositiveSystem 𝔱 Δ' := R.isPositiveSystem_neg_image h𝔱 hΔ
  have hr' : rho Δ' = -r := R.rho_neg_image Δ
  have hk' : rho (R.compactPositiveRoots Δ') = -k := by
    rw [R.compactPositiveRoots_neg_image h𝔱, R.rho_neg_image]
  have hr := R.rho_isImaginary h𝔱 hΔ
  have hη (X : 𝔱) : (η X).re = 0 := by
    simp [η, r, two_nsmul, hr X]
  have hlam' (X : 𝔱) : (lam' X).re = 0 := by
    simp [lam', hr', r, hη X, hr X]
  have hhighest : f ∈ R.compactCartanHighestWeightSpace Δ' d η :=
    R.mem_compactCartanHighestWeightSpace.mpr
      ⟨hfw, by rintro _ ⟨α, hα, rfl⟩; exact hfn α hα⟩
  have hhighestK : f ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ') d η :=
    R.mem_compactCartanHighestWeightSpace.mpr
      ⟨hfw, fun α hα => (R.mem_compactCartanHighestWeightSpace.mp hhighest).2 α hα.1⟩
  have hFull := R.lift_traceCasimir_apply_of_compactCartanHighestWeight h𝔱 hΔ' hlam' d
    (show f ∈ R.compactCartanHighestWeightSpace Δ' d (lam' - rho Δ') by
      simpa only [lam', add_sub_cancel_right] using hhighest)
  have hCompact := R.lift_kAlgebraTraceCasimir_apply_of_highestWeight h𝔱 hΔ' hη d hhighestK
  rw [traceCasimirNoncompactAction, LinearMap.sub_apply, hFull, hCompact, ← sub_smul]
  congr 1
  rw [compactCartanCasimirValue, ← Complex.ofReal_sub]
  congr 1
  simp only [lam', hr', hk', η]
  simp only [← R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱, two_nsmul, map_add, map_neg,
    map_sub, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply]
  ring

/-- For a lowest compact type at the parameter `lam + 2ρ` and a finite
factor of lowest weight `-2ρ`, the trace Casimir on the translated
bottom compact highest weight acts by the scalar for `lam`. -/
theorem lift_traceCasimir_apply_of_two_rho_bottomTensor
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + 2 • rho Δ)) dV)
    (hF : R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-(2 • rho Δ)) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f)
    (ha : ∀ y : V, UniversalEnvelopingAlgebra.lift ℂ dV
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) y =
        R.compactCartanCasimirValue Δ (lam + 2 • rho Δ) • y)
    {x : V ⊗[ℂ] F} (hx₀ : x ≠ 0)
    (hx : x ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF)
      (R.compactCartanLowestKTypeWeight Δ lam)) :
    UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF)
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) x =
      R.compactCartanCasimirValue Δ lam • x := by
  let r := rho Δ
  let ν := R.compactCartanLowestKTypeWeight Δ lam
  let ν₀ := R.compactCartanLowestKTypeWeight Δ (lam + 2 • r)
  let η := -(2 • r)
  have hνadd : ν₀ + η = ν := by
    dsimp only [ν₀, η, ν, compactCartanLowestKTypeWeight]
    abel
  have hr := R.rho_isImaginary h𝔱 hΔ
  have hk := R.compactRho_isImaginary h𝔱 hΔ
  have hν₀ (X : 𝔱) : (ν₀ X).re = 0 := by
    simp [ν₀, r, compactCartanLowestKTypeWeight, two_nsmul, hlam X, hr X, hk X]
  have hν (X : 𝔱) : ((ν₀ + η) X).re = 0 := by
    rw [hνadd]
    simp [ν, compactCartanLowestKTypeWeight, two_nsmul, hlam X, hr X, hk X]
  have hfw : f ∈ R.compactCartanWeightSpace dF η := hline ▸ Submodule.mem_span_singleton_self f
  have hb := R.traceCasimirNoncompactAction_apply_of_two_rho_bottom h𝔱 hΔ dF hfw hfn
  have h := R.lift_traceCasimir_apply_of_bottomTensorHighestWeight h𝔱 dV dF hΔ hV hF hf
    hline hJ hε hJf hν₀ hν ha hb hx₀ (hνadd ▸ hx)
  dsimp only at h
  rw [h, hνadd]
  congr 1
  simp only [compactCartanCasimirValue, ← Complex.ofReal_sub, ← Complex.ofReal_add]
  congr 1
  simp only [ν, compactCartanLowestKTypeWeight,
    ← R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱, two_nsmul, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho Δ) lam,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho (R.compactPositiveRoots Δ)) lam,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho (R.compactPositiveRoots Δ)) (rho Δ)]
  ring

end Langlands.RealReductive.RealReductiveGroup
