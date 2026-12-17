import Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
import Langlands.Representation.RealReductive.CompactCartanWeightSubquotient
import Langlands.Representation.RealReductive.CompactCartanTensorComplements
import Langlands.LinearAlgebra.LocallyFiniteHermitian
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport

/-! # Detection of the bottom weight by downward translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra LieModule

universe u v w s

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ L

open private isRealRegular_of_sortedWeightBasis from
  Langlands.Representation.RealReductive.CompactCartanShiftSpectrum

/-- A nonzero generalized block at the dominant target forces the finite factor
of a downward translation to contain its prescribed bottom weight. -/
theorem compactCartanWeightSpace_ne_bot_of_translation [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam μ : W} (him : ∀ X, (lam X).re = 0) (hd : R.IsDominant 𝔱 Δ lam)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : HasSpecifiedInfinitesimalCharacter R dV (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)))
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF)
    (hγ : generalizedEigenspace (tensorLieAction dV dF)
      (R.compactCartanCentralCharacter h𝔱 hΔ lam) ≠ ⊥) :
    R.compactCartanWeightSpace dF (-μ) ≠ ⊥ := by
  have hchamber := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hchamber
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let hC : IsSplitCartan H := R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱.1
  let ν := R.complexCartanForm (lam + μ - rho Δ)
  have hν (z : R.envelopingCenter) (v : V) : UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v =
      S.highestWeightCharacter hC.isLieAbelian ν z • v := by
    have he : R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ) =
        S.highestWeightCharacter hC.isLieAbelian ν :=
      R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb _
    rw [hV z, he, Algebra.algebraMap_eq_smul_one]
    rfl
  obtain ⟨I, _, b, wt, hwt⟩ := R.exists_basis_of_compactCartanWeightSpaces_span dF hF.1
  let η (i : I) := R.complexCartanForm (wt i)
  have heigen (i : I) (Y : H) : dF Y (b i) = η i Y • b i :=
    mem_lieHomWeightSpace.mp (R.compactCartanWeightSpace_eq_lieHomWeightSpace dF (wt i) ▸ hwt i) Y
  have hweyl := exists_perm_weightBasis b η heigen hC
  obtain ⟨i, hi⟩ := exists_eq_highestWeightCharacter_of_tensor_of_centralAction S hC
    (isRealRegular_of_sortedWeightBasis R S) dV dF ν hν b η heigen hweyl (R.compactCartanCentralCharacter h𝔱 hΔ lam) hγ
  have hne : R.compactCartanWeightSpace dF (wt i) ≠ ⊥ := fun h =>
    b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ hwt i))
  obtain ⟨roots, hroots, hwt_eq⟩ := hF.2 (wt i) hne
  have hsum : ν + η i = R.complexCartanForm (lam + roots.sum - rho Δ) := by
    change R.complexCartanLinearExtension (lam + μ - rho Δ) + R.complexCartanLinearExtension (wt i) =
      R.complexCartanLinearExtension (lam + roots.sum - rho Δ)
    rw [← map_add, hwt_eq]
    congr 1
    abel
  have heq : R.compactCartanCentralCharacter h𝔱 hΔ lam =
      R.compactCartanCentralCharacter h𝔱 hΔ (lam + roots.sum) := by
    refine hi.trans ?_
    rw [hsum, R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb]
  have hnil := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive h𝔱 hΔ him hd hroots
    (DFunLike.congr_fun heq.symm R.traceCasimir)
  rwa [hwt_eq, hnil, List.sum_nil, add_zero] at hne

open LieAlgebra Langlands.Archimedean
open Langlands.LinearAlgebra (projection_commute_of_invariant)
open scoped TensorProduct
open private mem_complexCartanSubalgebra_of_zeroRoot from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private isSemisimple_of_eigenbasis from
  Langlands.Representation.RealReductive.CompactCartanTensorComplements

/-- A finite-dimensional module spanned by its compact Cartan weights is completely
reducible. The central radical acts semisimply in a Cartan weight basis. -/
theorem exists_complexLieAlgebra_invariant_complement [FiniteDimensional ℂ V]
    (h𝔱 : R.IsCompactCartan 𝔱) (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hspan : (⨆ η : W, R.compactCartanWeightSpace d η) = ⊤)
    (S : Submodule ℂ V) (hS : ∀ X x, x ∈ S → d X x ∈ S) :
    ∃ T : Submodule ℂ V, IsCompl S T ∧ ∀ X x, x ∈ T → d X x ∈ T := by
  obtain ⟨I, _, b, wt, hb⟩ := R.exists_basis_of_compactCartanWeightSpaces_span d hspan
  have hss (z : L) (hz : z ∈ center ℂ (L)) : (d z).IsSemisimple := by
    have hr : z ∈ R.rootSpace 𝔱 0 := by
      apply (R.mem_rootSpace 𝔱).mpr
      intro X
      simpa only [LinearMap.zero_apply, zero_smul] using
        (LieModule.mem_maxTrivSubmodule ℂ (L) (L) z).mp hz
          ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
    let Z : H := ⟨z, mem_complexCartanSubalgebra_of_zeroRoot R h𝔱.1 hr⟩
    apply isSemisimple_of_eigenbasis (d z) b (fun i => R.complexCartanForm (wt i) Z)
    intro i
    exact mem_lieHomWeightSpace.mp
      (R.compactCartanWeightSpace_eq_lieHomWeightSpace d (wt i) ▸ hb i) Z
  let := R.hasCentralRadical_complexLieAlgebra
  let : LieRingModule R.complexLieAlgebra V :=
    { bracket := fun X x => d X x
      add_lie := fun X Y x => by
        change d (X + Y) x = d X x + d Y x
        rw [map_add, LinearMap.add_apply]
      lie_add := fun X x y => (d X).map_add x y
      leibniz_lie := fun X Y x => by
        change d X (d Y x) = d ⁅X, Y⁆ x + d Y (d X x)
        rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply, sub_add_cancel] }
  let : LieModule ℂ R.complexLieAlgebra V :=
    { smul_lie := fun c X x => by
        change d (c • X) x = c • d X x
        rw [map_smul, LinearMap.smul_apply]
      lie_smul := fun c X x => (d X).map_smul c x }
  let S' : LieSubmodule ℂ R.complexLieAlgebra V := { S with lie_mem := fun {X x} hx => hS X x hx }
  obtain ⟨T, hT⟩ := Langlands.Algebra.WeylCompleteReducibility.exists_isCompl hss S'
  exact ⟨T.toSubmodule, LieSubmodule.isCompl_toSubmodule.mpr hT, fun X _ hx => T.lie_mem hx⟩

/-- The cyclic submodule of a multiplicity-one weight vector has no proper
nonzero invariant submodule. Invariant projections act by a scalar on the
weight line and hence on its entire enveloping orbit. -/
theorem cyclicLieSubmodule_simple_of_weightLine [FiniteDimensional ℂ V]
    (h𝔱 : R.IsCompactCartan 𝔱) (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hspan : (⨆ η : W, R.compactCartanWeightSpace d η) = ⊤)
    {η : W} {f : V} (hline : R.compactCartanWeightSpace d η = ℂ ∙ f)
    (S : Submodule ℂ V) (hS : ∀ X x, x ∈ S → d X x ∈ S)
    (hle : S ≤ cyclicLieSubmodule d f) : S = ⊥ ∨ S = cyclicLieSubmodule d f := by
  obtain ⟨T, hST, hT⟩ := R.exists_complexLieAlgebra_invariant_complement h𝔱 d hspan S hS
  let p := S.projection T hST
  have hp (Y : L) (x : V) : p (d Y x) = d Y (p x) :=
    projection_commute_of_invariant hST (d Y) (hS Y) (hT Y) x
  have hf : f ∈ R.compactCartanWeightSpace d η := hline.symm ▸ Submodule.mem_span_singleton_self f
  have hpf : p f ∈ R.compactCartanWeightSpace d η := by
    apply R.mem_compactCartanWeightSpace.mpr
    intro X
    rw [← hp, R.mem_compactCartanWeightSpace.mp hf, map_smul]
  rw [hline] at hpf
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hpf
  have hscalar (y : V) (hy : y ∈ cyclicLieSubmodule d f) : p y = a • y := by
    obtain ⟨b, hb⟩ := hy
    change UniversalEnvelopingAlgebra.lift ℂ d b f = y at hb
    rw [← hb, lift_apply_map_of_intertwines d d p hp, ← ha, map_smul]
  by_cases ha₀ : a = 0
  · left
    refine eq_bot_iff.mpr fun y hy => ?_
    have hy₀ := hscalar y (hle hy)
    rw [S.projection_apply_of_mem_left hST hy, ha₀, zero_smul] at hy₀
    exact (Submodule.mem_bot ℂ).mpr hy₀
  · right
    exact le_antisymm hle fun y hy => (S.smul_mem_iff ha₀).mp
      ((hscalar y hy) ▸ S.projection_apply_mem hST y)

/-- A submodule inherits the lower bound on the compact Cartan weights,
including the assertion that its Cartan weight spaces span. -/
theorem hasPositiveRootShiftWeights_of_submodule [FiniteDimensional ℂ F]
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ F} {η : W} (hF : R.HasPositiveRootShiftWeights Δ η d)
    {S : Submodule ℂ F} (e : L →ₗ⁅ℂ⁆ Module.End ℂ S)
    (he : ∀ (Y : L) (x : S), (e Y x : F) = d Y x) :
    R.HasPositiveRootShiftWeights Δ η e := by
  obtain ⟨I, _, b, wt, hb⟩ := R.exists_basis_of_compactCartanWeightSpaces_span d hF.1
  have hS (X : 𝔱) (x : F) (hx : x ∈ S) : d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x ∈ S := by
    rw [← show (e _ ⟨x, hx⟩ : F) = _ from he ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) ⟨x, hx⟩]
    exact Subtype.property _
  have hs := (R.compactCartanWeightSpaces_of_subquotient b wt hb hS (e := e)
    LinearMap.id Function.surjective_id (fun _ x => Subtype.ext (he _ x).symm)).1
  refine ⟨top_unique (hs ▸ iSup_le fun i => le_iSup _ (wt i)), fun ν hn => hF.2 ν ?_⟩
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hx' : (x : F) ∈ R.compactCartanWeightSpace d ν := by
    apply R.mem_compactCartanWeightSpace.mpr
    intro X
    rw [← he, R.mem_compactCartanWeightSpace.mp hx]
    rfl
  exact fun h => hx₀ (Subtype.ext ((Submodule.mem_bot ℂ).mp (h ▸ hx')))

/-- A submodule disjoint from the cyclic bottom factor contributes zero to
the translated block, even when the target parameter is singular. -/
theorem generalizedEigenspace_eq_bot_of_disjoint_bottom [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam μ : W} (him : ∀ X, (lam X).re = 0) (hd : R.IsDominant 𝔱 Δ lam)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) {dF : L →ₗ⁅ℂ⁆ Module.End ℂ F}
    (hV : HasSpecifiedInfinitesimalCharacter R dV (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)))
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF)
    {f : F} (hline : R.compactCartanWeightSpace dF (-μ) = ℂ ∙ f)
    {S : Submodule ℂ F} (hs : Disjoint (cyclicLieSubmodule dF f) S)
    (e : L →ₗ⁅ℂ⁆ Module.End ℂ S) (he : ∀ (Y : L) (x : S), (e Y x : F) = dF Y x) :
    generalizedEigenspace (tensorLieAction dV e) (R.compactCartanCentralCharacter h𝔱 hΔ lam) = ⊥ := by
  by_contra hn
  have hb := R.compactCartanWeightSpace_ne_bot_of_translation h𝔱 hΔ him hd dV e hV
    (R.hasPositiveRootShiftWeights_of_submodule hF e he) hn
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hx' : (x : F) ∈ R.compactCartanWeightSpace dF (-μ) := by
    apply R.mem_compactCartanWeightSpace.mpr
    intro X
    rw [← he, R.mem_compactCartanWeightSpace.mp hx]
    rfl
  rw [hline] at hx'
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx'
  have hxcyc : (x : F) ∈ cyclicLieSubmodule dF f :=
    ha ▸ Submodule.smul_mem _ a (mem_cyclicLieSubmodule dF f)
  exact hx₀ (Subtype.ext (Submodule.disjoint_def.mp hs x hxcyc x.property))

/-- A generator of the one-dimensional bottom weight space in a module
spanned by weights above `η` in the positive-root order. -/
def IsCompactCartanBottomVector (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (η : 𝔱 →ₗ[ℝ] ℂ)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ F) (f : F) : Prop :=
  f ≠ 0 ∧ R.HasPositiveRootShiftWeights Δ η d ∧ R.compactCartanWeightSpace d η = ℂ ∙ f

/-- The positive cone contains no nonempty sum representing zero. -/
theorem eq_nil_of_positive_root_sum_eq_zero (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {roots : List (𝔱 →ₗ[ℝ] ℂ)} (hr : ∀ α ∈ roots, α ∈ Δ) (hz : roots.sum = 0) :
    roots = [] := by
  obtain ⟨X, -, rfl⟩ := hΔ
  let ev : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  by_contra hn
  have hp : 0 < ev roots.sum := by
    rw [map_list_sum]
    refine List.sum_pos _ ?_ (by simpa using hn)
    intro x hx
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hx
    exact (hr α hα).2
  rw [hz, map_zero] at hp
  exact lt_irrefl _ hp

/-- A bottom vector is killed by the negative root spaces. -/
theorem IsCompactCartanBottomVector.negative_root_apply {R : RealReductiveGroup A G}
    {t : LieSubalgebra ℝ R.lieAlgebra} {P : Set (t →ₗ[ℝ] ℂ)} {η : t →ₗ[ℝ] ℂ}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F} {f : F}
    (hf : R.IsCompactCartanBottomVector P η d f) (hP : R.IsPositiveSystem t P)
    (α : t →ₗ[ℝ] ℂ) (hα : α ∈ P) (Y : R.complexLieAlgebra) (hY : Y ∈ R.rootSpace t (-α)) :
    d Y f = 0 := by
  have hw : f ∈ R.compactCartanWeightSpace d η := hf.2.2.symm ▸ Submodule.mem_span_singleton_self f
  have hm := R.mem_compactCartanWeightSpace_root_apply hw hY
  by_contra hn
  obtain ⟨roots, hr, hsum⟩ := hf.2.1.2 _ (fun h => hn ((Submodule.mem_bot ℂ).mp (h ▸ hm)))
  have hz : (α :: roots).sum = 0 := by rw [List.sum_cons, ← add_left_cancel hsum, add_neg_cancel]
  have hnil := R.eq_nil_of_positive_root_sum_eq_zero hP (roots := α :: roots) (by
    intro β hβ
    rcases List.mem_cons.mp hβ with rfl | h
    · exact hα
    · exact hr _ h) hz
  contradiction

end Langlands.RealReductive.RealReductiveGroup
