import Langlands.Representation.RealReductive.CentralizerRealReductiveStatement
import Langlands.Representation.RealReductive.ParabolicContraction
import Langlands.Representation.RealReductive.SplitComponentIntegralWeights
import Langlands.Representation.RealReductive.SplitComponentZeroGroup

/-! # The polynomial hulls and split factor of the Levi centralizer -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem leviHullEquations_polynomial : P.leviHullEquations ⊆ polynomialFunctions 𝔸 := by
  rintro p (hp | hp)
  · exact R.equations_le hp
  · obtain ⟨X, hX⟩ := Set.mem_iUnion.mp hp
    obtain ⟨ℓ, rfl⟩ := hX
    exact dual_mem_polynomialFunctions
      (ℓ.comp (LinearMap.mulRight ℝ (X : 𝔸) - LinearMap.mulLeft ℝ (X : 𝔸)))

private theorem leviHull_mem_iff_equations (u : 𝔸ˣ) :
    u ∈ P.leviHull ↔ ∀ p ∈ P.leviHullEquations, p (u : 𝔸) = 0 := by
  rw [P.mem_leviHull]
  constructor
  · rintro ⟨hu, hcomm⟩ p (hp | hp)
    · exact (R.mem_hull u).mp hu p hp
    · obtain ⟨X, hX⟩ := Set.mem_iUnion.mp hp
      obtain ⟨ℓ, rfl⟩ := hX
      change ℓ ((u : 𝔸) * (X : 𝔸) - (X : 𝔸) * (u : 𝔸)) = 0
      rw [(hcomm X X.property).eq, sub_self, map_zero]
  · intro h
    refine ⟨(R.mem_hull u).mpr fun p hp => h p (Or.inl hp), fun X hX => ?_⟩
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro ℓ
    exact h _ (Or.inr (Set.mem_iUnion.mpr ⟨⟨X, hX⟩, ℓ, rfl⟩))

private theorem dagger_mem_leviHull {u : 𝔸ˣ} (hu : u ∈ P.leviHull) :
    R.dagger.units u ∈ P.leviHull := by
  refine ⟨R.dagger_mem_hull u hu.1, fun X hX => ?_⟩
  change (R.dagger.units u : 𝔸) * X = X * (R.dagger.units u : 𝔸)
  simpa only [AlgebraInvolution.units_val, R.dagger.apply_mul, P.dagger_eq X hX] using
    (congrArg R.dagger (hu.2 X hX).eq).symm

private theorem mem_leviSubgroup_iff_toUnits_mem_leviHull (g : G) :
    g ∈ P.leviSubgroup ↔ R.toUnits g ∈ P.leviHull := by
  rw [← P.toUnits_mem_leviUnits_iff, P.mem_leviUnits, P.mem_leviHull]
  have hg : R.toUnits g ∈ R.toUnits.range := ⟨g, rfl⟩
  simp only [R.toUnits_mem_hull, hg, true_and]

private theorem isOpen_image_in_hull {S : Subgroup G} {C : Set 𝔸ˣ}
    (hle : C ⊆ R.hull) (hS : ∀ g : G, g ∈ S ↔ R.toUnits g ∈ C) :
    IsOpen (Subtype.val ⁻¹' (R.toUnits '' (S : Set G)) : Set C) := by
  let includeHull (u : C) : R.hull := ⟨u, hle u.property⟩
  have he : (Subtype.val ⁻¹' (R.toUnits '' (S : Set G)) : Set C) =
      includeHull ⁻¹' (R.toUnits.range.subgroupOf R.hull : Set R.hull) := by
    ext u
    change (∃ g ∈ S, R.toUnits g = (u : 𝔸ˣ)) ↔ ∃ g, R.toUnits g = (u : 𝔸ˣ)
    exact ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩,
      fun ⟨g, h⟩ => ⟨g, (hS g).mpr (h.symm ▸ u.property), h⟩⟩
  rw [he]
  exact R.isOpen_range.preimage (continuous_subtype_val.subtype_mk _)

private theorem dagger_mem_subgroup_image {S : Subgroup G} {C : Set 𝔸ˣ}
    (hC : ∀ u ∈ C, R.dagger.units u ∈ C) (hS : ∀ g : G, g ∈ S ↔ R.toUnits g ∈ C)
    (g : G) (hg : g ∈ S) : ∃ g' ∈ S, R.toUnits g' = R.dagger.units (R.toUnits g) := by
  obtain ⟨g', hg'⟩ := R.dagger_mem_range g
  refine ⟨g', (hS g').mpr ?_, hg'⟩
  rw [hg']
  exact hC _ ((hS g).mp hg)

private theorem isOpen_leviImage :
    IsOpen (Subtype.val ⁻¹' (R.toUnits '' (P.leviSubgroup : Set G)) : Set P.leviHull) :=
  isOpen_image_in_hull (fun _ hu => hu.1) P.mem_leviSubgroup_iff_toUnits_mem_leviHull

private theorem dagger_mem_leviImage (g : G) (hg : g ∈ P.leviSubgroup) :
    ∃ g' ∈ P.leviSubgroup, R.toUnits g' = R.dagger.units (R.toUnits g) :=
  dagger_mem_subgroup_image (fun _ => P.dagger_mem_leviHull)
    P.mem_leviSubgroup_iff_toUnits_mem_leviHull g hg

/-- The hull equations and image conditions for the centralizer of the split component. -/
theorem leviHull_spec : P.leviHullEquations ⊆ polynomialFunctions 𝔸 ∧
    (∀ u : 𝔸ˣ, u ∈ P.leviHull ↔ ∀ p ∈ P.leviHullEquations, p (u : 𝔸) = 0) ∧
    (∀ u ∈ P.leviHull, R.dagger.units u ∈ P.leviHull) ∧
    (∀ g : G, g ∈ P.leviSubgroup ↔ R.toUnits g ∈ P.leviHull) ∧
    IsOpen (Subtype.val ⁻¹' (R.toUnits '' (P.leviSubgroup : Set G)) : Set P.leviHull) ∧
    ∀ g ∈ P.leviSubgroup, ∃ g' ∈ P.leviSubgroup,
      R.toUnits g' = R.dagger.units (R.toUnits g) :=
  ⟨P.leviHullEquations_polynomial, P.leviHull_mem_iff_equations, fun _ => P.dagger_mem_leviHull,
    P.mem_leviSubgroup_iff_toUnits_mem_leviHull, P.isOpen_leviImage, P.dagger_mem_leviImage⟩

private def leviRealization : RealReductiveGroup 𝔸 P.leviSubgroup where
  dagger := R.dagger
  dagger_isPositive := R.dagger_isPositive
  toUnits := R.toUnits.comp P.leviSubgroup.subtype
  isEmbedding := R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  equations := P.leviHullEquations
  equations_le := P.leviHullEquations_polynomial
  hull := P.leviHull
  mem_hull := P.leviHull_mem_iff_equations
  dagger_mem_hull := fun _ => P.dagger_mem_leviHull
  range_le := by
    rintro _ ⟨g, rfl⟩
    exact (P.mem_leviSubgroup_iff_toUnits_mem_leviHull g).mp g.property
  isOpen_range := by
    change IsOpen (Subtype.val ⁻¹' (Set.range (R.toUnits ∘ Subtype.val)) : Set P.leviHull)
    rw [Set.range_comp, Subtype.range_coe_subtype]
    exact P.isOpen_leviImage
  dagger_mem_range g := by
    obtain ⟨g', hg', h⟩ := P.dagger_mem_leviImage g g.property
    exact ⟨⟨g', hg'⟩, h⟩

private theorem mem_leviRealization_lieAlgebra {X : 𝔸} :
    X ∈ P.leviRealization.lieAlgebra ↔
      X ∈ R.lieAlgebra ∧ ∀ H ∈ P.splitPart, Commute X H := by
  rw [P.leviRealization.mem_lieAlgebra, R.mem_lieAlgebra]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro t
      obtain ⟨g, hg⟩ := h t
      exact ⟨(g : G), hg⟩
    · intro H hH
      have he (t : ℝ) : Commute (NormedSpace.exp (t • X)) H := by
        obtain ⟨g, hg⟩ := h t
        change (R.toUnits (g : G) : 𝔸) = NormedSpace.exp (t • X) at hg
        rw [← hg]
        exact ((P.mem_leviSubgroup_iff_toUnits_mem_leviHull g).mp g.property).2 H hH
      have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
        simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
      have hl := hd.mul_const H
      rw [show (fun t : ℝ => NormedSpace.exp (t • X) * H) =
        (fun t : ℝ => H * NormedSpace.exp (t • X)) from funext fun t => (he t).eq] at hl
      exact hl.unique (hd.const_mul H)
  · rintro ⟨h, hc⟩ t
    obtain ⟨g, hg⟩ := h t
    have hzg : g ∈ P.leviSubgroup :=
      (P.mem_leviSubgroup_iff_toUnits_mem_leviHull g).mpr
        ⟨R.toUnits_mem_hull g, fun H hH => by rw [hg]; exact ((hc H hH).smul_left t).exp_left⟩
    exact ⟨⟨g, hzg⟩, hg⟩

private theorem mem_leviRealization_lieSplitComponent {X : P.leviRealization.lieAlgebra} :
    X ∈ P.leviRealization.lieSplitComponent ↔ (X : 𝔸) ∈ P.splitPart := by
  rw [P.leviRealization.mem_lieSplitComponent_iff_commute]
  constructor
  · rintro ⟨hdag, hc⟩
    apply P.mem_splitPart _ (P.mem_leviRealization_lieAlgebra.mp X.property).1 hdag
    intro Y hY hYcomm
    exact (hc ⟨Y, P.mem_leviRealization_lieAlgebra.mpr
      ⟨hY, fun H hH => (hYcomm H hH).symm⟩⟩).eq
  · intro hX
    exact ⟨P.dagger_eq _ hX, fun Y => ((P.mem_leviRealization_lieAlgebra.mp Y.property).2 _ hX).symm⟩

private def toLeviLie (X : P.splitPart) : P.leviRealization.lieAlgebra :=
  ⟨X, P.mem_leviRealization_lieAlgebra.mpr
    ⟨P.splitPart_le X.property, fun H hH => P.commute X X.property H hH⟩⟩

private def leviSplitEquiv : P.splitPart ≃ₗ[ℝ] P.leviRealization.lieSplitComponent := by
  let f : P.splitPart →ₗ[ℝ] P.leviRealization.lieSplitComponent :=
    { toFun := fun X => ⟨P.toLeviLie X, P.mem_leviRealization_lieSplitComponent.mpr X.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearEquiv.ofBijective f
    ⟨fun _ _ h => Subtype.ext (congrArg (fun X : P.leviRealization.lieSplitComponent =>
      ((X : P.leviRealization.lieAlgebra) : 𝔸)) h),
      fun X => ⟨⟨X.val, P.mem_leviRealization_lieSplitComponent.mp X.property⟩, rfl⟩⟩

private theorem coe_leviSplitEquiv (X : P.splitPart) :
    ((P.leviSplitEquiv X : P.leviRealization.lieAlgebra) : 𝔸) = X := rfl

private theorem leviSplitBasisFamily {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart) :
    P.leviRealization.splitBasisFamily (b.map P.leviSplitEquiv) = P.splitBasisFamily b := by
  funext i
  simp only [RealReductiveGroup.splitBasisFamily, Module.Basis.map_apply, coe_leviSplitEquiv,
    splitBasisFamily]

/-- The parabolic split space has a basis with integral weights in the regular representation. -/
theorem exists_integralSplitBasis :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ P.splitPart), P.IsIntegralWeightBasis b := by
  obtain ⟨d, b, hb⟩ := P.leviRealization.exists_integralWeightBasis
  let b₀ := b.map P.leviSplitEquiv.symm
  refine ⟨d, b₀, ?_⟩
  have he : b₀.map P.leviSplitEquiv = b := by
    ext i
    simp [b₀]
  simpa only [IsIntegralWeightBasis, RealReductiveGroup.IsIntegralWeightBasis,
    ← P.leviSplitBasisFamily b₀, he] using hb

private theorem mem_leviHull_of_mem_zeroLeviHull {d : ℕ} {b : Module.Basis (Fin d) ℝ P.splitPart}
    {u : 𝔸ˣ} (hu : u ∈ P.zeroLeviHull b) : u ∈ P.leviHull := by
  refine ⟨hu.1, fun X hX => ?_⟩
  let F : P.splitPart →ₗ[ℝ] 𝔸 :=
    (LinearMap.mulLeft ℝ (u : 𝔸) - LinearMap.mulRight ℝ (u : 𝔸)).comp P.splitPart.subtype
  have hF : F = 0 := b.ext fun i => sub_eq_zero.mpr (hu.2 i).1.eq
  exact sub_eq_zero.mp (LinearMap.congr_fun hF ⟨X, hX⟩)

private theorem zeroHull_leviRealization {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart) :
    P.leviRealization.zeroHull (b.map P.leviSplitEquiv) = P.zeroLeviHull b := by
  unfold RealReductiveGroup.zeroHull
  rw [P.leviSplitBasisFamily b]
  ext u
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨P.mem_leviHull_of_mem_zeroLeviHull h, h.2⟩⟩

private theorem commute_leviSplitBasis {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart)
    (g : P.leviSubgroup) (i : Fin d) : Commute (P.leviRealization.toUnits g : 𝔸)
      (P.leviRealization.splitBasisFamily (b.map P.leviSplitEquiv) i) := by
  rw [P.leviSplitBasisFamily b]
  exact ((P.mem_leviSubgroup_iff_toUnits_mem_leviHull g).mp g.property).2 _ (b i).property

private theorem mem_zeroLeviSubgroup_iff_toUnits_mem_zeroLeviHull {d : ℕ}
    (b : Module.Basis (Fin d) ℝ P.splitPart) (hb : P.IsIntegralWeightBasis b) (g : G) :
    g ∈ P.zeroLeviSubgroup ↔ R.toUnits g ∈ P.zeroLeviHull b := by
  have hInt : P.leviRealization.IsIntegralWeightBasis (b.map P.leviSplitEquiv) := by
    simpa only [IsIntegralWeightBasis, RealReductiveGroup.IsIntegralWeightBasis,
      P.leviSplitBasisFamily b] using hb
  have hmem (hg : g ∈ P.leviSubgroup) : (⟨g, hg⟩ : P.leviSubgroup) ∈ P.leviRealization.zeroGroup ↔
      R.toUnits g ∈ P.zeroLeviHull b := by
    rw [P.leviRealization.mem_zeroGroup_iff_toUnits_mem_zeroHull _ (P.commute_leviSplitBasis b) hInt,
      P.zeroHull_leviRealization b]
    rfl
  exact ⟨fun ⟨hg, h⟩ => (hmem hg).mp h, fun h =>
    let hg := (P.mem_leviSubgroup_iff_toUnits_mem_leviHull g).mpr (P.mem_leviHull_of_mem_zeroLeviHull h)
    ⟨hg, (hmem hg).mpr h⟩⟩

/-- The character-square hull of the subgroup defined by all continuous real characters. -/
theorem zeroLeviHull_spec {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart)
    (hb : P.IsIntegralWeightBasis b) : P.zeroLeviHullEquations b ⊆ polynomialFunctions 𝔸 ∧
    (∀ u : 𝔸ˣ, u ∈ P.zeroLeviHull b ↔ ∀ p ∈ P.zeroLeviHullEquations b, p (u : 𝔸) = 0) ∧
    (1 : 𝔸ˣ) ∈ P.zeroLeviHull b ∧
    (∀ u ∈ P.zeroLeviHull b, ∀ v ∈ P.zeroLeviHull b, u * v ∈ P.zeroLeviHull b) ∧
    (∀ u ∈ P.zeroLeviHull b, u⁻¹ ∈ P.zeroLeviHull b) ∧
    (∀ u ∈ P.zeroLeviHull b, R.dagger.units u ∈ P.zeroLeviHull b) ∧
    (∀ g : G, g ∈ P.zeroLeviSubgroup ↔ R.toUnits g ∈ P.zeroLeviHull b) ∧
    IsOpen (Subtype.val ⁻¹' (R.toUnits '' (P.zeroLeviSubgroup : Set G)) : Set (P.zeroLeviHull b)) ∧
    ∀ g ∈ P.zeroLeviSubgroup, ∃ g' ∈ P.zeroLeviSubgroup,
      R.toUnits g' = R.dagger.units (R.toUnits g) := by
  have hmem := P.mem_zeroLeviSubgroup_iff_toUnits_mem_zeroLeviHull b hb
  have hdagger (u : 𝔸ˣ) (hu : u ∈ P.zeroLeviHull b) : R.dagger.units u ∈ P.zeroLeviHull b :=
    involution_mem_characterSquareHull R.dagger R.dagger_isPositive R.dagger_mem_hull
      (fun i => P.dagger_eq _ (b i).property) hu
  exact ⟨characterSquareEquations_polynomial R.equations_le, mem_characterSquareHull_iff R.mem_hull,
    one_mem_characterSquareHull, fun _ hu _ hv => mul_mem_characterSquareHull hu hv,
    fun _ hu => inv_mem_characterSquareHull hu, hdagger, hmem,
    isOpen_image_in_hull (fun _ hu => hu.1) hmem, dagger_mem_subgroup_image hdagger hmem⟩

private def splitTraceCoordinates {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart) :
    P.splitPart ≃ₗ[ℝ] (Fin d → ℝ) := by
  let F : P.splitPart →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi fun i =>
    (regularTrace 𝔸).comp ((LinearMap.mulLeft ℝ (P.splitBasisFamily b i)).comp P.splitPart.subtype)
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro X hX
    let L : P.splitPart →ₗ[ℝ] ℝ :=
      (regularTrace 𝔸).comp ((LinearMap.mulRight ℝ (X : 𝔸)).comp P.splitPart.subtype)
    have hL : L = 0 := b.ext fun i => congrFun hX i
    have hzero : regularTrace 𝔸 ((X : 𝔸) * X) = 0 := LinearMap.congr_fun hL X
    by_contra hn
    have h := R.dagger_isPositive (X : 𝔸) (fun hz => hn (Subtype.ext hz))
    rw [P.dagger_eq _ X.property, ← regularTrace_apply, hzero] at h
    exact (lt_irrefl _ h)
  have hdim : Module.finrank ℝ P.splitPart = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin]
  exact LinearEquiv.ofBijective F
    ⟨hF, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hF⟩

/-- Character logarithms recover the split factor in the multiplication homeomorphism
`M × A ≃ₜ Z_G(A)`. -/
theorem exists_leviProductHomeomorph :
    ∃ e : (P.zeroLeviSubgroup × P.splitSubgroup) ≃ₜ P.leviSubgroup,
      ∀ x : P.zeroLeviSubgroup × P.splitSubgroup, (e x : G) = (x.1 : G) * (x.2 : G) := by
  obtain ⟨d, b, hb⟩ := P.exists_integralSplitBasis
  let bZ := b.map P.leviSplitEquiv
  have hInt : P.leviRealization.IsIntegralWeightBasis bZ := by
    simpa only [bZ, IsIntegralWeightBasis, RealReductiveGroup.IsIntegralWeightBasis,
      P.leviSplitBasisFamily b] using hb
  let F := P.splitTraceCoordinates b
  let χ := P.leviRealization.splitWeightCharacter bZ (P.commute_leviSplitBasis b)
  let f (z : P.leviSubgroup) : Fin d → ℝ := fun i => characterLog (χ i) z
  have hf : Continuous f := continuous_pi fun i =>
    continuous_characterLog _ (P.leviRealization.continuous_splitWeightCharacter bZ
      (P.commute_leviSplitBasis b) i)
  have hM (z : P.leviSubgroup) : (z : G) ∈ P.zeroLeviSubgroup ↔ f z = 0 := by
    rw [P.mem_zeroLeviSubgroup_iff_toUnits_mem_zeroLeviHull b hb,
      ← P.zeroHull_leviRealization b]
    change P.leviRealization.toUnits z ∈ P.leviRealization.zeroHull bZ ↔ f z = 0
    rw [P.leviRealization.toUnits_mem_zeroHull_iff_characterLog bZ (P.commute_leviSplitBasis b)]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  let expA (X : P.splitPart) : P.splitSubgroup :=
    ⟨R.exp ⟨X, P.splitPart_le X.property⟩, P.exp_mem_splitSubgroup X.property⟩
  let intoZ (a : P.splitSubgroup) : P.leviSubgroup :=
    ⟨a, P.splitSubgroup_le_leviSubgroup a.property⟩
  have hexp (X : P.splitPart) : f (intoZ (expA X)) = F X := by
    let Y : P.leviRealization.pSpace :=
      ⟨P.toLeviLie X, P.leviRealization.mem_pSpace.mpr (P.dagger_eq _ X.property)⟩
    have hY : P.leviRealization.exp Y = intoZ (expA X) := by
      apply Subtype.ext
      apply R.toUnits_injective
      apply Units.ext
      change (P.leviRealization.toUnits (P.leviRealization.exp Y) : 𝔸) =
        (R.toUnits (R.exp ⟨X, P.splitPart_le X.property⟩) : 𝔸)
      rw [P.leviRealization.coe_toUnits_exp, R.coe_toUnits_exp]
      rfl
    rw [← hY]
    funext i
    change characterLog (χ i) (P.leviRealization.exp Y) = regularTrace 𝔸 (P.splitBasisFamily b i * X)
    simpa only [χ, bZ, Y, toLeviLie, Submodule.coe_mk, P.leviSplitBasisFamily b] using
      P.leviRealization.characterLog_splitWeightCharacter_exp bZ
        (P.commute_leviSplitBasis b) hInt i Y
  let a (z : P.leviSubgroup) := expA (F.symm (f z))
  have ha : Continuous fun z => (a z : G) :=
    R.continuous_exp.comp ((continuous_subtype_val.comp
      ((IsModuleTopology.continuous_of_linearMap F.symm.toLinearMap).comp hf)).subtype_mk _)
  have hfa (z : P.leviSubgroup) : f (intoZ (a z)) = f z :=
    (hexp _).trans (F.apply_symm_apply _)
  have ha_self (y : P.splitSubgroup) : a (intoZ y) = y := by
    obtain ⟨Y, hY, he⟩ := P.mem_splitSubgroup.mp y.property
    let X : P.splitPart := ⟨Y, hY⟩
    have hy : expA X = y := Subtype.ext he
    change expA (F.symm (f (intoZ y))) = y
    rw [← hy, hexp, F.symm_apply_apply]
  have hm (z : P.leviSubgroup) : (z : G) * (a z : G)⁻¹ ∈ P.zeroLeviSubgroup := by
    apply (hM (z * (intoZ (a z))⁻¹)).mpr
    funext i
    change characterLog (χ i) (z * (intoZ (a z))⁻¹) = 0
    rw [characterLog_mul, characterLog_inv]
    change f z i + -f (intoZ (a z)) i = 0
    rw [hfa, add_neg_cancel]
  let mulZ (x : P.zeroLeviSubgroup × P.splitSubgroup) : P.leviSubgroup :=
    ⟨(x.1 : G) * (x.2 : G), P.leviSubgroup.mul_mem x.1.property.1
      (P.splitSubgroup_le_leviSubgroup x.2.property)⟩
  have ha_mul (x : P.zeroLeviSubgroup × P.splitSubgroup) : a (mulZ x) = x.2 := by
    let m : P.leviSubgroup := ⟨x.1, x.1.property.1⟩
    have hx : f m = 0 := (hM m).mp x.1.property
    have he : f (mulZ x) = f (intoZ x.2) := by
      funext i
      change characterLog (χ i) (m * intoZ x.2) = _
      rw [characterLog_mul]
      change f m i + f (intoZ x.2) i = f (intoZ x.2) i
      rw [hx, Pi.zero_apply, zero_add]
    change expA (F.symm (f (mulZ x))) = x.2
    rw [he]
    exact ha_self x.2
  refine ⟨{
    toFun := mulZ
    invFun := fun z => (⟨(z : G) * (a z : G)⁻¹, hm z⟩, a z)
    left_inv := fun x => Prod.ext (Subtype.ext (by
      change ((x.1 : G) * (x.2 : G)) * (a (mulZ x) : G)⁻¹ = (x.1 : G)
      rw [ha_mul, mul_inv_cancel_right])) (ha_mul x)
    right_inv := fun z => Subtype.ext (inv_mul_cancel_right (z : G) (a z : G))
    continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    continuous_invFun := (continuous_subtype_val.mul ha.inv).subtype_mk hm |>.prodMk (ha.subtype_mk _)
  }, fun _ => rfl⟩

end Langlands.RealReductive.ParabolicPair
