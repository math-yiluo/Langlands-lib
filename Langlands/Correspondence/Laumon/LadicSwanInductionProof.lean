import Langlands.Correspondence.Laumon.LadicSwanInduction
import Langlands.Correspondence.Laumon.WildInertiaSubextension
import Langlands.Correspondence.Laumon.WildImageFiniteProof
import Langlands.WeilDeligne.InductionAlongFixedVectors
import Langlands.LocalFactor.Ramification.LocalConductorInductionProof
import Langlands.LocalFactor.Ramification.Herbrand.LocalQuotientProof
import Langlands.GaloisCohomology.Local.Arithmetic.Extension

/-!
# Proof of the ℓ-adic Swan induction formula

This module proves `Langlands.Henniart.Laumon.LadicSwanInductionStatement` as
`ladicSwanInduction`: for a finite extension `E ⊆ Ω` of a nonarchimedean local field `K` of
characteristic `p` and a continuous ℓ-adic representation `A` of `Gal(Ω/E)` with a finite model,
`sw_K(Ind A) = f (sw_E(A) + (δ + 1 − e) dim A)` for Laumon's Swan conductor `ladicSwan`.

The proof works at a finite Galois level `M ⊇ E` of `Ω/K` through which the wild inertia of `E`
acts on `A` (`wildImageFinite`); then the wild inertia of `K` acts on `Ind A` through
`Gal(M/K)`. Both Swan conductors are finite-level sums over the lower ramification groups
(`ladicSwan_eq_sum_finiteLevelLowerGroup`): with `G_j` the lower groups of `M/K`, `H_j` those of
`M/E` and `P_j`, `P'_j` the finite-level subgroups of the wild inertia groups,

`sw_K(Ind A) = Σ_{j ≥ 1} (|G_j| / |G_0|) (dim Ind A − dim (Ind A)^{P_j})`,
`sw_E(A) = Σ_{j ≥ 1} (|H_j| / |H_0|) (dim A − dim A^{P'_j})`.

Mackey's formula for invariants of the normal subgroups `P_j`
(`FiniteRepresentation.finrank_fixedVectors_induceAlong`) and `P_j ∩ Gal(Ω/E) = P'_j`
(`comap_restrictScalarsHom_finiteLevelLowerGroup`) give
`dim (Ind A)^{P_j} = [Gal(M/K) : Gal(M/E) G_j] dim A^{P'_j}` for `j ≥ 1`, and
`[Gal(M/K) : Gal(M/E) G_j] |G_j| = [E : K] |H_j|`. The remaining arithmetic,
`Σ_{j ≥ 1} [E : K] (|G_j| − |H_j|) / |G_0| = f (δ + 1 − e)` and `[E : K] |H_0| = f |G_0|`, is the
content of the finite-level formula `positiveCharFiniteConductorInduction` for the trivial
representation of `Gal(M/E)` over `ℚ`, a coefficient field of characteristic `0 ≠ p`
(`SwanInduction.level_arithmetic`). This is the route of Serre,
*Local Fields*, VI §2, Proposition 4, carried out on the wild inertia groups, whose images in
`Gal(M/K)` are the groups `G_j`, `j ≥ 1`; the whole inertia group may act on `A` with infinite
image.
-/

noncomputable section

universe uK uΩ uV

open Module IsLocalRing ValuativeRel
open scoped Langlands.ClassFieldTheory.Local
open Langlands.Ramification.Local Langlands.ClassFieldTheory.Local
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

namespace Langlands.Henniart.Laumon

namespace SwanInduction

section GroupIndex

/-- For an injective `φ : J →* G` into a finite group and a normal subgroup `N` of `G`,
`[G : φ(J) N] · |N| = [G : φ(J)] · |φ⁻¹ N|`. -/
theorem index_sup_mul_card {G J : Type*} [Group G] [Group J] [Finite G] (φ : J →* G)
    (hφ : Function.Injective φ) (N : Subgroup G) [N.Normal] :
    (φ.range ⊔ N).index * Nat.card N = φ.range.index * Nat.card (N.comap φ) := by
  have : Finite J := Finite.of_injective φ hφ
  have hindex : (N.comap φ).index * (φ.range ⊔ N).index = N.index := by
    rw [Subgroup.index_comap, ← Subgroup.relIndex_sup_right]
    exact Subgroup.relIndex_mul_index le_sup_right
  have hcard : Nat.card φ.range = Nat.card J :=
    Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv.symm
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (N.comap φ).index_ne_zero_of_finite)
  calc (N.comap φ).index * ((φ.range ⊔ N).index * Nat.card N) = Nat.card G := by
        rw [← mul_assoc, hindex, Subgroup.index_mul_card]
    _ = φ.range.index * Nat.card φ.range := (Subgroup.index_mul_card _).symm
    _ = (N.comap φ).index * (φ.range.index * Nat.card (N.comap φ)) := by
        rw [hcard, ← Subgroup.index_mul_card (N.comap φ)]
        ac_rfl

/-- If `f` is surjective and its kernel lies in `X`, then `[G : X ⊔ Y] = [Q : f(X) ⊔ f(Y)]`. -/
theorem index_sup_eq_index_map_sup {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) {X : Subgroup G} (hX : f.ker ≤ X) (Y : Subgroup G) :
    (X ⊔ Y).index = (X.map f ⊔ Y.map f).index := by
  calc (X ⊔ Y).index = (((X ⊔ Y).map f).comap f).index := by
        rw [Subgroup.comap_map_eq, sup_eq_left.mpr (hX.trans le_sup_left)]
    _ = ((X ⊔ Y).map f).index := Subgroup.index_comap_of_surjective (H := (X ⊔ Y).map f) hf
    _ = (X.map f ⊔ Y.map f).index := by rw [Subgroup.map_sup]

end GroupIndex

section ConductorSums

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  {L : Type*} [Field L] [Algebra K₀ L] [FiniteDimensional K₀ L]
  (T : LocalField.TopologicalData K₀ L) (F : Type*) [Field F] [Algebra K₀ F] [Algebra F L]
  [IsScalarTower K₀ F L]
  {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k (L ≃ₐ[F] L) V)

omit [FiniteDimensional K₀ L] in
/-- The `i`th Artin summand of a finite-extension conductor. -/
theorem conductorTerm_eq (i : ℕ) :
    letI := integerAction T F
    Ramification.conductorTerm T.Integers (L ≃ₐ[F] L) ρ i =
      (lowerGroupOrder T F i : ℚ) / lowerGroupOrder T F 0 *
        ((finrank k V : ℚ) - finrank k (fixedVectors ρ (lowerRamificationGroup T F i))) := by
  let := integerAction T F
  unfold Ramification.conductorTerm Ramification.fixedCodimension
  rw [Nat.cast_sub (Submodule.finrank_le _)]
  rfl

/-- The Swan conductor of a finite extension as a sum over `1 ≤ j < N`, for `G_N = 1`. -/
theorem swanConductor_eq_sum_Ico {N : ℕ} (hN : lowerRamificationGroup T F N = ⊥) :
    swanConductor T F ρ = ∑ j ∈ Finset.Ico 1 N,
      (lowerGroupOrder T F j : ℚ) / lowerGroupOrder T F 0 *
        ((finrank k V : ℚ) - finrank k (fixedVectors ρ (lowerRamificationGroup T F j))) := by
  let := integerAction T F
  have := QuotientBridge.integerAction_faithful T F
  have : IsNoetherianRing T.Integers := by
    let := T.topology
    let := T.valuativeRel
    let := T.localField
    infer_instance
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite K₀ F L
  have hb : ∀ i ≥ N, Ramification.lowerGroup T.Integers (L ≃ₐ[F] L) i = ⊥ := fun i hi =>
    eq_bot_iff.mpr ((lowerRamificationGroup_antitone T F hi).trans hN.le)
  have h := Ramification.swanConductor_eq_sum_range T.Integers (L ≃ₐ[F] L) ρ N hb
  rw [show swanConductor T F ρ = Ramification.swanConductor T.Integers (L ≃ₐ[F] L) ρ from rfl, h]
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  rw [Finset.sum_Ico_eq_sum_range]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ, Ramification.conductorTerm_eq_zero _ _ (hb (M + 1) le_rfl),
    add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conductorTerm_eq, add_comm 1 i]

/-- The Artin conductor is the codimension of the inertia invariants plus the Swan
conductor. -/
theorem artinConductor_eq_tame_add_swanConductor :
    artinConductor T F ρ =
      ((finrank k V : ℚ) - finrank k (fixedVectors ρ (lowerRamificationGroup T F 0))) +
        swanConductor T F ρ := by
  let := integerAction T F
  have := QuotientBridge.integerAction_faithful T F
  have : IsNoetherianRing T.Integers := by
    let := T.topology
    let := T.valuativeRel
    let := T.localField
    infer_instance
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite K₀ F L
  rw [show artinConductor T F ρ = Ramification.artinConductor T.Integers (L ≃ₐ[F] L) ρ from rfl,
    show swanConductor T F ρ = Ramification.swanConductor T.Integers (L ≃ₐ[F] L) ρ from rfl,
    Ramification.artinConductor_eq_tame_add_swan]
  unfold Ramification.fixedCodimension
  rw [Nat.cast_sub (Submodule.finrank_le _)]
  rfl

end ConductorSums

section Level

variable {K : Type uK} [Field K] {Ω : Type uΩ} [Field Ω] [Algebra K Ω]
  (E : IntermediateField K Ω) {M : FiniteGaloisIntermediateField K Ω}
  (h : ∀ x : E, algebraMap E Ω x ∈ M.toIntermediateField)

include h in
theorem le_of_forall_algebraMap_mem : E ≤ M.toIntermediateField := fun x hx => h ⟨x, hx⟩

/-- The inclusion of `E` in a finite Galois level `M ⊇ E`, as an algebra structure. -/
abbrev levelAlgebra : Algebra E M :=
  (IntermediateField.inclusion (le_of_forall_algebraMap_mem E h)).toRingHom.toAlgebra

theorem levelAlgebra_isScalarTower :
    letI := levelAlgebra E h
    IsScalarTower K E M := by
  let := levelAlgebra E h
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The identity of carriers `M ≃ extendFiniteGalois h` as an `E`-algebra equivalence. -/
def levelEquiv :
    letI := levelAlgebra E h
    M ≃ₐ[E] extendFiniteGalois h := by
  letI := levelAlgebra E h
  exact { extendFiniteGaloisEquiv h with commutes' := fun _ => rfl }

/-- In `Gal(M/K)`, the automorphisms over `E` for the level algebra are the image of
`levelRestriction`. -/
theorem range_restrictScalarsHom_levelAlgebra :
    letI := levelAlgebra E h
    letI := levelAlgebra_isScalarTower E h
    (AlgEquiv.restrictScalarsHom K : (M ≃ₐ[E] M) →* (M ≃ₐ[K] M)).range =
      (levelRestriction h).range := by
  let := levelAlgebra E h
  let := levelAlgebra_isScalarTower E h
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨AlgEquiv.autCongr (levelEquiv E h) σ, AlgEquiv.ext fun _ => rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨AlgEquiv.autCongr (levelEquiv E h).symm τ, AlgEquiv.ext fun _ => rfl⟩

include h in
/-- The automorphisms of `Ω` fixing `M` fix `E`. -/
theorem ker_absoluteFiniteRestriction_le_range :
    (absoluteFiniteRestriction K Ω M).toMonoidHom.ker ≤
      (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)).range := by
  intro g hg
  rw [range_restrictScalarsHom_intermediateField]
  intro x
  have hx : (x : Ω) ∈ M.toIntermediateField := h x
  have h1 := congrArg (fun σ : Gal(M/K) => (σ ⟨x, hx⟩ : Ω)) (MonoidHom.mem_ker.mp hg)
  change (absoluteFiniteRestriction K Ω M g ⟨x, hx⟩ : Ω) = x at h1
  rw [absoluteFiniteRestriction_apply_coe] at h1
  exact h1

variable [IsSepClosure K Ω]

/-- Restriction to `M` carries `Gal(Ω/E)` onto the image of `levelRestriction`. -/
theorem map_range_restrictScalarsHom :
    (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)).range.map
        (absoluteFiniteRestriction K Ω M).toMonoidHom =
      (levelRestriction h).range := by
  ext g
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨_, levelRestriction_absoluteFiniteRestriction h τ⟩
  · rintro ⟨g', rfl⟩
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := E)
      (K₁ := extendFiniteGalois h) (E := Ω) g'
    exact ⟨_, ⟨τ, rfl⟩, (levelRestriction_absoluteFiniteRestriction h τ).symm⟩

end Level

section LevelLower

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E] {M : FiniteGaloisIntermediateField K Ω}
  (h : ∀ x : E, algebraMap E Ω x ∈ M.toIntermediateField)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K E] in
/-- `[Gal(M/K) : Gal(M/E)] = [E : K]`. -/
theorem index_range_levelRestriction : (levelRestriction h).range.index = finrank K E := by
  rw [← index_range_restrictScalarsHom_intermediateField K E]
  have := index_sup_eq_index_map_sup (f := (absoluteFiniteRestriction K Ω M).toMonoidHom)
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) (E := Ω))
    (ker_absoluteFiniteRestriction_le_range E h) ⊥
  rw [sup_bot_eq, Subgroup.map_bot, sup_bot_eq, map_range_restrictScalarsHom E h] at this
  exact this.symm

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension K E]

omit [FiniteDimensional K E] in
/-- The lower groups of `M/E` are the preimages of those of `M/K` under `levelRestriction`. -/
theorem comap_levelRestriction_lowerRamificationGroup (i : ℕ) :
    (lowerRamificationGroup (localTopologicalData K M) K i).comap (levelRestriction h) =
      lowerRamificationGroup (localTopologicalData E (extendFiniteGalois h)) E i := by
  ext g
  exact levelRestriction_mem_lowerRamificationGroup_iff h g i

omit [FiniteDimensional K E] in
/-- `[Gal(M/K) : Gal(M/E) G_i] · |G_i| = [E : K] · |H_i|`. -/
theorem index_sup_mul_lowerGroupOrder (i : ℕ) :
    ((levelRestriction h).range ⊔ lowerRamificationGroup (localTopologicalData K M) K i).index *
        lowerGroupOrder (localTopologicalData K M) K i =
      finrank K E * lowerGroupOrder (localTopologicalData E (extendFiniteGalois h)) E i := by
  have := index_sup_mul_card (levelRestriction h) (levelRestriction_injective h)
    (lowerRamificationGroup (localTopologicalData K M) K i)
  rw [comap_levelRestriction_lowerRamificationGroup, index_range_levelRestriction E h] at this
  exact this

end LevelLower

section Arithmetic

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]

set_option maxHeartbeats 800000 in
/-- The weights of the finite-level formula: for a finite Galois level `M ⊇ E` of `Ω/K`, with
`G_j` the lower groups of `M/K` and `H_j` those of `M/E` (each field with its own
realization), the different exponent `δ` of `E/K` satisfies
`Σ_{1 ≤ j < N} [E : K] (|G_j| − |H_j|) / |G_0| = f (δ + 1 − e)` whenever `G_N = 1`, and
`[E : K] |H_0| = f |G_0|`. They are read off from
`positiveCharFiniteConductorInduction` for the trivial representation over `ℚ`, whose
characteristic `0` differs from `p` as that theorem requires. -/
theorem level_arithmetic (p : ℕ) [Fact p.Prime] [CharP K p] (S : LocalField.TopologicalData K E)
    (M : FiniteGaloisIntermediateField K Ω)
    (h : ∀ x : E, algebraMap E Ω x ∈ M.toIntermediateField) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.valuativeExtension
    letI := S.localField
    ∃ δ : ℕ, differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ ∧
      (∀ N : ℕ, lowerRamificationGroup (localTopologicalData K M) K N = ⊥ →
        ∑ j ∈ Finset.Ico 1 N, (finrank K E : ℚ) *
            ((lowerGroupOrder (localTopologicalData K M) K j : ℚ) -
              lowerGroupOrder (localTopologicalData E (extendFiniteGalois h)) E j) /
            lowerGroupOrder (localTopologicalData K M) K 0 =
          (localResidueDegree K E : ℚ) * ((δ : ℚ) + 1 - localRamificationFactor K E)) ∧
      (finrank K E : ℚ) * lowerGroupOrder (localTopologicalData E (extendFiniteGalois h)) E 0 =
        localResidueDegree K E * lowerGroupOrder (localTopologicalData K M) K 0 := by
  let := S.topology
  let := S.valuativeRel
  let := S.valuativeExtension
  let := S.localField
  let := levelAlgebra E h
  have := levelAlgebra_isScalarTower E h
  set T := localTopologicalData K M
  set T' := localTopologicalData E (extendFiniteGalois h)
  obtain ⟨δ, hδ, hforms⟩ :=
    Ramification.Local.positiveCharFiniteConductorInduction.{uK, uΩ, uΩ, 0, 0} p K E M S T
  refine ⟨δ, hδ, ?_⟩
  let φ := AlgEquiv.restrictScalarsHom (S := E) (A := M) K
  let H := (levelRestriction h).range
  have hrange : φ.range = H := range_restrictScalarsHom_levelAlgebra E h
  have hcard : ∀ i : ℕ, ((H ⊔ lowerRamificationGroup T K i).index : ℚ) *
      lowerGroupOrder T K i = (finrank K E : ℚ) * lowerGroupOrder T' E i := fun i => by
    exact_mod_cast index_sup_mul_lowerGroupOrder E h i
  have hn : H.index = finrank K E := index_range_levelRestriction E h
  have hef : (localRamificationFactor K E : ℚ) * localResidueDegree K E = finrank K E := by
    exact_mod_cast localRamificationFactor_mul_residueDegree K E
      (GaloisCohomology.Local.continuous_algebraMap K E)
  -- The trivial representation of `Gal(M/E)` on `ℚ`.
  let ρ₀ := Representation.trivial ℚ (M ≃ₐ[E] M) ℚ
  have hp : ringChar ℚ ≠ p := by
    rw [ringChar.eq_zero]
    exact (Fact.out : p.Prime).ne_zero.symm
  obtain ⟨hA, hS⟩ := hforms ℚ ℚ hp ρ₀
  have hfixK : ∀ i : ℕ, (finrank ℚ (fixedVectors (Representation.coind φ ρ₀)
      (lowerRamificationGroup T K i)) : ℚ) = (H ⊔ lowerRamificationGroup T K i).index := by
    intro i
    rw [InducedFixedVectors.finrank_fixedVectors_coind, InducedFixedVectors.fixedVectors_trivial,
      finrank_top, finrank_self, mul_one, hrange]
  have hdim : (finrank ℚ (Representation.coindV φ ρ₀) : ℚ) = H.index := by
    have := InducedFixedVectors.finrank_fixedVectors_coind φ ρ₀ ⊥
    rw [InducedFixedVectors.fixedVectors_bot, finrank_top, sup_bot_eq,
      InducedFixedVectors.fixedVectors_trivial, finrank_top, finrank_self, mul_one, hrange] at this
    exact_mod_cast this
  have hfixE : ∀ i : ℕ, finrank ℚ (fixedVectors ρ₀ (lowerRamificationGroup T E i)) = 1 := by
    intro i
    rw [InducedFixedVectors.fixedVectors_trivial, finrank_top, finrank_self]
  have hcomap : ∀ i : ℕ, (lowerRamificationGroup T K i).comap φ = lowerRamificationGroup T E i :=
    fun i => by
      ext σ
      rfl
  have hbotE : ∀ N : ℕ, lowerRamificationGroup T K N = ⊥ →
      lowerRamificationGroup T E N = ⊥ := by
    intro N hN
    rw [← hcomap, hN, MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff φ).mpr (AlgEquiv.restrictScalarsHom_injective K)
  obtain ⟨N₀, hN₀⟩ := exists_lowerRamificationGroup_eq_bot T K
  have hswE : swanConductor T E ρ₀ = 0 := by
    rw [swanConductor_eq_sum_Ico T E ρ₀ (hbotE N₀ (hN₀ N₀ le_rfl))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hfixE, finrank_self]
    simp
  have hartE : artinConductor T E ρ₀ = 0 := by
    rw [artinConductor_eq_tame_add_swanConductor, hswE, hfixE, finrank_self]
    simp
  rw [hswE, zero_add, finrank_self, Nat.cast_one, mul_one] at hS
  rw [hartE, zero_add, finrank_self, Nat.cast_one, mul_one] at hA
  have htame := artinConductor_eq_tame_add_swanConductor T K (Representation.coind φ ρ₀)
  rw [hdim, hfixK] at htame
  have hA' : ((H.index : ℚ) - (H ⊔ lowerRamificationGroup T K 0).index) +
      localResidueDegree K E * ((δ : ℚ) + 1 - localRamificationFactor K E) =
      localResidueDegree K E * δ := by
    rw [← hS, ← htame]
    exact hA
  have hg0 : (lowerGroupOrder T K 0 : ℚ) ≠ 0 := by
    exact_mod_cast (lowerGroupOrder_pos T K 0).ne'
  constructor
  · intro N hN
    rw [swanConductor_eq_sum_Ico T K _ hN] at hS
    rw [← hS]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdim, hfixK, hn, div_mul_eq_mul_div]
    congr 1
    linear_combination hcard j
  · have h0 := hcard 0
    have hc0 : ((H ⊔ lowerRamificationGroup T K 0).index : ℚ) = localResidueDegree K E := by
      rw [hn] at hA'
      linear_combination -hA' - hef
    rw [hc0] at h0
    linear_combination -h0

end Arithmetic

section Final

/-- The termwise identity of the final computation: if `c a = n b` and `n h₀ = f g₀`, then
`(a / g₀) (n D − c d) = n (a − b) / g₀ · D + f (b / h₀) (D − d)`. -/
theorem term_identity {a b c n f g₀ h₀ D d : ℝ} (hg₀ : g₀ ≠ 0) (hh₀ : h₀ ≠ 0)
    (hc : c * a = n * b) (hr : n * h₀ = f * g₀) :
    a / g₀ * (n * D - c * d) = n * (a - b) / g₀ * D + f * (b / h₀ * (D - d)) := by
  have hf : f = n * h₀ / g₀ := (eq_div_iff hg₀).mpr hr.symm
  have e1 : a / g₀ * (n * D - c * d) = (n * a * D - (c * a) * d) / g₀ := by ring
  rw [e1, hc, hf]
  field_simp
  ring

/-- In a discrete valuation ring the powers of the maximal ideal are pairwise distinct. -/
theorem pow_maximalIdeal_injective (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : Function.Injective (fun n : ℕ => maximalIdeal R ^ n) :=
  (Ideal.pow_right_strictAnti _ (IsDiscreteValuationRing.not_a_field R)
    (Ideal.IsMaximal.ne_top inferInstance)).injective

end Final

end SwanInduction

open SwanInduction in
/-- **The ℓ-adic Swan conductor of an induced representation** (Serre, *Local Fields*, VI §2,
Proposition 4 and its corollary, in Laumon's ℓ-adic setting). -/
theorem ladicSwanInduction : LadicSwanInductionStatement.{uK, uΩ, uV} := by
  intro p _ K _ _ _ _ _ Ω _ _ _ E _ S
  let := S.topology
  let := S.valuativeRel
  let := S.valuativeExtension
  let := S.localField
  obtain ⟨δ, hδ, -, -⟩ :=
    level_arithmetic E p S (galoisClosure E) (algebraMap_mem_galoisClosure E)
  refine ⟨δ, hδ, ?_⟩
  intro ℓ _ hℓ A hcont hdef
  -- `ℓ` is invertible in the residue field of `E`.
  have hℓE : ((ℓ : ℕ) : 𝓀[E]) ≠ 0 := by
    intro h0
    apply hℓ
    apply (algebraMap 𝓀[K] 𝓀[E]).injective
    rw [map_natCast, h0, map_zero]
  -- A finite Galois level `M ⊇ E` through which wild inertia of `E` acts on `A`.
  obtain ⟨⟨L', hL'⟩, -, -⟩ := wildImageFinite.{uΩ, uΩ, uΩ, uV} E Ω ℓ hℓE (Ω ≃ₐ[E] Ω)
    (MonoidHom.id _) Topology.IsEmbedding.id (fun x _ => ⟨x, rfl⟩) A hcont hdef
  obtain ⟨M, h, -, hLM⟩ := exists_finiteGalois_ge (⊥ : FiniteGaloisIntermediateField K Ω) L'
  obtain ⟨δM, hδM, hsum, hratio⟩ := level_arithmetic E p S M h
  obtain rfl : δM = δ := pow_maximalIdeal_injective S.Integers (hδM.symm.trans hδ)
  set ι : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω) := AlgEquiv.restrictScalarsHom K
  set W := FiniteRepresentation.induceAlong ι (restrictScalarsHom_injective_intermediateField K E) A
  set T := localTopologicalData K M
  set T' := localTopologicalData E (extendFiniteGalois h)
  obtain ⟨N, hN⟩ := exists_lowerRamificationGroup_eq_bot T K
  have hNK : lowerRamificationGroup T K N = ⊥ := hN N le_rfl
  have hNE : lowerRamificationGroup T' E N = ⊥ := by
    rw [← comap_levelRestriction_lowerRamificationGroup E h, hNK, MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff _).mpr (levelRestriction_injective h)
  -- Wild inertia of `E` acts on `A` through `Gal(M/E)`.
  have hLA : ∀ g : Ω ≃ₐ[E] Ω, MonoidHom.id _ g ∈ localWildInertia E Ω →
      absoluteFiniteRestriction E Ω (extendFiniteGalois h) (MonoidHom.id _ g) = 1 →
        A.representation g = 1 := by
    intro g hg h1
    refine hL' g hg ?_
    have h2 := absoluteFiniteRestriction_mem_map_of_le (⊥ : Subgroup (Ω ≃ₐ[E] Ω)) hLM (σ := g)
      (by rw [Subgroup.map_bot]; exact Subgroup.mem_bot.mpr h1)
    rw [Subgroup.map_bot, Subgroup.mem_bot] at h2
    exact h2
  -- Fixed vectors of the induced representation.
  have hfix : ∀ j : ℤ, finrank (PadicAlgCl ℓ)
      (fixedVectors W.representation (finiteLevelLowerGroup K Ω M j)) =
      (ι.range ⊔ finiteLevelLowerGroup K Ω M j).index * finrank (PadicAlgCl ℓ)
        (fixedVectors A.representation (finiteLevelLowerGroup E Ω (extendFiniteGalois h) j)) := by
    intro j
    rw [FiniteRepresentation.finrank_fixedVectors_induceAlong,
      comap_restrictScalarsHom_finiteLevelLowerGroup h j]
  have hrank : finrank (PadicAlgCl ℓ) W = finrank K E * finrank (PadicAlgCl ℓ) A := by
    have := FiniteRepresentation.rank_induceAlong ι
      (restrictScalarsHom_injective_intermediateField K E) A
    rw [index_range_restrictScalarsHom_intermediateField] at this
    exact this
  have hAN : fixedVectors A.representation
      (finiteLevelLowerGroup E Ω (extendFiniteGalois h) N) = ⊤ := by
    have := fixedVectors_finiteLevelLowerGroup_eq_top hLA hNE (j := N) le_rfl
    rwa [Subgroup.comap_id] at this
  -- Wild inertia of `K` acts on `W` through `Gal(M/K)`.
  have hWN : fixedVectors W.representation (finiteLevelLowerGroup K Ω M N) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle : finiteLevelLowerGroup K Ω M N ≤ ι.range := by
      intro g hg
      apply ker_absoluteFiniteRestriction_le_range E h
      have h2 : (absoluteFiniteRestriction K Ω M).toMonoidHom g ∈
          lowerRamificationGroupInt T K N := hg.2
      rw [lowerRamificationGroupInt_natCast, hNK, Subgroup.mem_bot] at h2
      exact h2
    rw [hfix N, sup_eq_left.mpr hle, hAN, finrank_top, hrank,
      index_range_restrictScalarsHom_intermediateField]
  have hLW : ∀ g : Ω ≃ₐ[K] Ω, MonoidHom.id _ g ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω M (MonoidHom.id _ g) = 1 → W.representation g = 1 := by
    intro g hg h1
    refine (FiniteImageSplitting.fixedVectors_eq_top_iff.mp hWN) g ⟨hg, ?_⟩
    change (absoluteFiniteRestriction K Ω M g) ∈ lowerRamificationGroupInt T K N
    rw [show absoluteFiniteRestriction K Ω M g = 1 from h1]
    exact one_mem _
  -- Both Swan conductors at the finite level.
  have hswW : ladicSwan (MonoidHom.id (Ω ≃ₐ[K] Ω)) W = ∑ j ∈ Finset.Ico 1 N,
      (lowerGroupOrder T K j : ℝ) / lowerGroupOrder T K 0 *
        ((finrank (PadicAlgCl ℓ) W : ℝ) - finrank (PadicAlgCl ℓ)
          (fixedVectors W.representation (finiteLevelLowerGroup K Ω M j))) :=
    ladicSwan_eq_sum_finiteLevelLowerGroup (f := MonoidHom.id (Ω ≃ₐ[K] Ω)) (A := W)
      (L := M) (fun x _ => ⟨x, rfl⟩) hLW hNK
  have hswA : ladicSwan (MonoidHom.id (Ω ≃ₐ[E] Ω)) A = ∑ j ∈ Finset.Ico 1 N,
      (lowerGroupOrder T' E j : ℝ) / lowerGroupOrder T' E 0 *
        ((finrank (PadicAlgCl ℓ) A : ℝ) - finrank (PadicAlgCl ℓ)
          (fixedVectors A.representation (finiteLevelLowerGroup E Ω (extendFiniteGalois h) j))) :=
    ladicSwan_eq_sum_finiteLevelLowerGroup (f := MonoidHom.id (Ω ≃ₐ[E] Ω)) (A := A)
      (L := extendFiniteGalois h) (fun x _ => ⟨x, rfl⟩) hLA hNE
  rw [hswW, hswA]
  -- The indices `[Gal(Ω/K) : Gal(Ω/E) P_j]` for `j ≥ 1`.
  have hc : ∀ j : ℕ, 1 ≤ j → (ι.range ⊔ finiteLevelLowerGroup K Ω M j).index =
      ((levelRestriction h).range ⊔ lowerRamificationGroup T K j).index := by
    intro j hj
    rw [index_sup_eq_index_map_sup (f := (absoluteFiniteRestriction K Ω M).toMonoidHom)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) (E := Ω))
      (ker_absoluteFiniteRestriction_le_range E h), map_range_restrictScalarsHom E h,
      map_finiteLevelLowerGroup K Ω M (by exact_mod_cast hj), lowerRamificationGroupInt_natCast]
  have hsumR := congrArg (Rat.cast : ℚ → ℝ) (hsum N hNK)
  push_cast at hsumR
  have hratioR : (finrank K E : ℝ) * lowerGroupOrder T' E 0 =
      localResidueDegree K E * lowerGroupOrder T K 0 := by
    exact_mod_cast hratio
  have hg0 : (lowerGroupOrder T K 0 : ℝ) ≠ 0 := by
    exact_mod_cast (lowerGroupOrder_pos T K 0).ne'
  have hh0 : (lowerGroupOrder T' E 0 : ℝ) ≠ 0 := by
    exact_mod_cast (lowerGroupOrder_pos T' E 0).ne'
  set D : ℝ := (finrank (PadicAlgCl ℓ) A : ℝ)
  have hterm : ∀ j ∈ Finset.Ico 1 N,
      (lowerGroupOrder T K j : ℝ) / lowerGroupOrder T K 0 *
          ((finrank (PadicAlgCl ℓ) W : ℝ) - finrank (PadicAlgCl ℓ)
            (fixedVectors W.representation (finiteLevelLowerGroup K Ω M j))) =
        (finrank K E : ℝ) * ((lowerGroupOrder T K j : ℝ) - lowerGroupOrder T' E j) /
            lowerGroupOrder T K 0 * D +
          localResidueDegree K E * ((lowerGroupOrder T' E j : ℝ) / lowerGroupOrder T' E 0 *
            (D - finrank (PadicAlgCl ℓ) (fixedVectors A.representation
              (finiteLevelLowerGroup E Ω (extendFiniteGalois h) j)))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [hrank, hfix j, hc j hj1]
    push_cast
    exact term_identity hg0 hh0 (by exact_mod_cast index_sup_mul_lowerGroupOrder E h j) hratioR
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hsumR]
  ring

end Langlands.Henniart.Laumon
