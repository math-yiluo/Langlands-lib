import Langlands.Representation.Jacquet.StandardAverageTestFunctional

/-! # Dual-identity data from a map on smooth functionals

Let `D` be a linear map from the smooth dual of `ρ` to the smooth dual of an irreducible
representation `σ` of the standard Levi points `M_J(F)`, invariant under the opposite unipotent
radical and covariant under `M_J(F)`, whose values at the vectors `σ(φ x) E(v)` are a nonzero
constant `g` times `L(v, ℓ, x)`. If for one nonzero smooth functional `w` on `σ` and one compact
open subgroup `Q` the functional `ℓ_Q = w ∘ E ∘ e_Q` satisfies `D(ℓ_Q)(E v) = g w(E v)`, then
`AverageTestDualIdentity` holds (`averageTestDualIdentity_of_oppositeMap`): the set `S = {w}`
separates the vectors of `σ` up to translation because `σ` is irreducible, and the averages
over a basis member `K₁ ⊆ Q` give the same image under `D` as the average over `Q`. -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.BruhatTits.SpecialCompact

section Separation

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

omit [IsTopologicalGroup H] in
/-- **Separation in an irreducible representation.** A nonzero smooth functional `w` on an
irreducible representation `σ` does not vanish on the orbit of a nonzero vector `y`: the vectors
whose orbit lies in the kernel of `w` form a subrepresentation. -/
theorem exists_smoothDualPairing_ne_zero_of_isIrreducible (σ : Representation ℂ H W)
    [σ.IsIrreducible] (w : SmoothDual σ) (hw : w ≠ 0) (y : W) (hy : y ≠ 0) :
    ∃ m : H, smoothDualPairing σ w (σ m y) ≠ 0 := by
  by_contra h
  push Not at h
  let S : Subrepresentation σ :=
    ⟨⨅ m : H, LinearMap.ker (smoothDualPairing σ w ∘ₗ σ m), fun g y' hy' => by
      rw [Submodule.mem_iInf] at hy' ⊢
      intro m
      have h' := hy' (m * g)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_mul, Module.End.mul_apply] at h'
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact h'⟩
  have hyS : y ∈ S.toSubmodule := by
    rw [Submodule.mem_iInf]
    intro m
    exact h m
  rcases eq_bot_or_eq_top S with hS | hS
  · have hy0 : y ∈ (⊥ : Subrepresentation σ).toSubmodule := hS ▸ hyS
    exact hy ((Submodule.mem_bot ℂ).mp hy0)
  · apply hw
    apply Subtype.ext
    apply LinearMap.ext
    intro y'
    have hy' : y' ∈ S.toSubmodule := by
      rw [hS]
      exact Submodule.mem_top
    rw [Submodule.mem_iInf] at hy'
    have h1 := hy' 1
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_one, Module.End.one_apply] at h1
    change smoothDualPairing σ w y' = smoothDualPairing σ 0 y'
    rw [map_zero, LinearMap.zero_apply]
    exact h1

end Separation

section Averaging

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) (hρ : IsSmooth ρ)

/-- The average over an open compact subgroup depends only on the subgroup. -/
theorem averageMap_congr_subgroup {K K' : OpenSubgroup H} (h : K = K')
    (hK : IsCompact (K : Set H)) (hK' : IsCompact (K' : Set H)) :
    Compact.averageMap ρ hρ K hK = Compact.averageMap ρ hρ K' hK' := by
  subst h
  rfl

/-- Averaging over an open compact subgroup `K` commutes with the translation by an element `p`
normalizing `K`. -/
theorem averageMap_translate_of_normalizes (K : OpenSubgroup H) (hK : IsCompact (K : Set H))
    (p : H) (hp : ∀ k, k ∈ K ↔ p⁻¹ * k * p ∈ K) (v : V) :
    Compact.averageMap ρ hρ K hK (ρ p v) = ρ p (Compact.averageMap ρ hρ K hK v) := by
  have hc : Jacquet.conjOpenSubgroup p K = K := by
    ext k
    rw [Jacquet.mem_conjOpenSubgroup]
    exact (hp k).symm
  have hK' : IsCompact (Jacquet.conjOpenSubgroup p K : Set H) := by
    rw [hc]
    exact hK
  have h := Jacquet.averageMap_conj ρ hρ p K hK hK' v
  rw [← averageMap_congr_subgroup ρ hρ hc.symm hK hK'] at h
  exact h

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- If `K₁ ≤ K0` is normal in `K0`, every element of `K0` normalizes `K₁`. -/
theorem mem_iff_conj_mem_of_subgroupOf_normal {K₁ K0 : Subgroup H} (hle : K₁ ≤ K0)
    (hN : (K₁.subgroupOf K0).Normal) {p : H} (hp : p ∈ K0) (k : H) :
    k ∈ K₁ ↔ p⁻¹ * k * p ∈ K₁ := by
  have key : ∀ a ∈ K0, ∀ x ∈ K₁, a * x * a⁻¹ ∈ K₁ := by
    intro a ha x hx
    have h := hN.conj_mem ⟨x, hle hx⟩ (Subgroup.mem_subgroupOf.mpr hx) ⟨a, ha⟩
    exact Subgroup.mem_subgroupOf.mp h
  constructor
  · intro hk
    have h := key p⁻¹ (K0.inv_mem hp) k hk
    rwa [inv_inv] at h
  · intro hk
    have h := key p hp _ hk
    have e : p * (p⁻¹ * k * p) * p⁻¹ = k := by group
    rwa [e] at h

end Averaging

section Transfer

open Langlands.Jacquet Langlands.HarishChandraSchwartz

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

attribute [local instance] standardCasselmanIsAffine standardCasselmanTopology
  standardCasselmanTopologicalGroup standardConstantTermT2Field standardConstantTermLocallyCompact
  standardConstantTermNonarchimedean

variable {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} {J : Set (characterLattice S)}
  {K0 : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
  (hB : CompactOpenNormalBasis K0 B)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {q : A.toGrp ⟶ S.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν J A q)

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (rationalPoints G) V) (hρ : IsSmooth ρ)

set_option hygiene false in
local notation "Mstd" => standardLeviPoints i ν J

/-- **The compact-average test functional of an open compact subgroup.** For a smooth
representation `σ` of `M_J(F)`, a linear map `E : V → σ`, a smooth functional `w` on `σ` and an
open compact subgroup `Q`, the linear form `v ↦ w(E(e_Q v))`, where `e_Q` is the average over `Q`;
it is fixed by `Q`. -/
def compactAverageTestFunctional (σ : SmoothRep.{0, u, uV} ℂ Mstd) (E : V →ₗ[ℂ] σ)
    (w : SmoothDual σ.representation) (Q : OpenSubgroup (rationalPoints G))
    (hQc : IsCompact (Q : Set (rationalPoints G))) : SmoothDual ρ :=
  ⟨smoothDualPairing σ.representation w ∘ₗ E ∘ₗ Compact.averageMap ρ hρ Q hQc, Q, fun k => by
    ext v
    change smoothDualPairing σ.representation w
        (E (Compact.averageMap ρ hρ Q hQc (ρ (k : rationalPoints G)⁻¹ v))) = _
    exact congrArg (fun y => smoothDualPairing σ.representation w (E y))
      (Compact.orbitMean_apply (ρ.comp Q.toSubgroup.subtype)
        ⟨(k : rationalPoints G)⁻¹, Q.inv_mem k.2⟩ v)⟩

theorem compactAverageTestFunctional_apply (σ : SmoothRep.{0, u, uV} ℂ Mstd) (E : V →ₗ[ℂ] σ)
    (w : SmoothDual σ.representation) (Q : OpenSubgroup (rationalPoints G))
    (hQc : IsCompact (Q : Set (rationalPoints G))) (v : V) :
    smoothDualPairing ρ (compactAverageTestFunctional ρ hρ σ E w Q hQc) v =
      smoothDualPairing σ.representation w (E (Compact.averageMap ρ hρ Q hQc v)) :=
  rfl

set_option maxHeartbeats 1600000 in
/-- **Dual-identity data from a map on smooth functionals.** Let `σ` be an admissible
irreducible smooth representation of `M_J(F)` on which the split component acts by a unitary
character, `E : V → σ` surjective with `E(ρ(m u) x) = δ^{1/2}(m) σ(m) E(x)`, and `D` a linear
map from the smooth dual of `ρ` to that of `σ`, invariant under the opposite unipotent radical
and with `D(ρ^∨(m) ℓ) = c(m) σ^∨(m) D(ℓ)` on `M_J(F)`, such that
`D(ℓ)(σ(φ x) E(v)) = g L(v, ℓ, x)` with `g ≠ 0`. Let `w ≠ 0` be a smooth functional on `σ` and
`Q ≤ K0` an open compact subgroup whose points are products `ū (m u')` with `ū` in the opposite
radical, `m ∈ Q ∩ M_J(F)` and `m u' ∈ Q`, on whose Levi points `δ` and `c` are trivial. If the
functional `ℓ_Q = w ∘ E ∘ e_Q` satisfies `D(ℓ_Q)(E v) = g w(E v)` for every `v`, then
`AverageTestDualIdentity` holds with `S = {w}`. -/
theorem averageTestDualIdentity_of_oppositeMap
    (σ : SmoothRep.{0, u, uV} ℂ Mstd) (E : V →ₗ[ℂ] σ)
    (hσ : IsAdmissible σ.representation) (hirr : σ.representation.IsIrreducible)
    (hscalar : ∃ ψ : rationalPoints A.toGrp →* ℂˣ, (∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1) ∧
      ∀ a y, σ.representation (standardComponentHom hA a) y = ((ψ a : ℂˣ) : ℂ) • y)
    (hE : ∀ (m : Mstd) (u : rationalPoints G),
      u ∈ standardUnipotentPoints i ν J → ∀ x : V,
        E (ρ ((m : rationalPoints G) * u) x) =
          standardHalfModulus i ν J m • σ.representation m (E x))
    (hEs : Function.Surjective E)
    (D : SmoothDual ρ →ₗ[ℂ] SmoothDual σ.representation)
    (hDrad : ∀ u ∈ standardOppositeUnipotentPoints i ν J, ∀ ℓ,
      D (smoothContragredient ρ u ℓ) = D ℓ)
    (c : Mstd → ℂ)
    (hDlevi : ∀ (m : Mstd) ℓ,
      D (smoothContragredient ρ (m : rationalPoints G) ℓ) =
        c m • smoothContragredient σ.representation m (D ℓ))
    (g : ℂ) (hg : g ≠ 0)
    {X : Type*} (φ : X → Mstd) (L : V → SmoothDual ρ → X → ℂ)
    (hcoef : ∀ v ℓ x, smoothDualPairing σ.representation (D ℓ)
      (σ.representation (φ x) (E v)) = g * L v ℓ x)
    (w : SmoothDual σ.representation) (hw : w ≠ 0)
    (Q : OpenSubgroup (rationalPoints G)) (hQc : IsCompact (Q : Set (rationalPoints G)))
    (hQK : Q.toSubgroup ≤ K0)
    (hQfac : ∀ k ∈ Q, ∃ u ∈ standardOppositeUnipotentPoints i ν J,
      ∃ m : Mstd, (m : rationalPoints G) ∈ Q ∧
        ∃ u' ∈ standardUnipotentPoints i ν J, (m : rationalPoints G) * u' ∈ Q ∧
          k = u * ((m : rationalPoints G) * u'))
    (hQδ : ∀ m : Mstd, (m : rationalPoints G) ∈ Q →
      standardHalfModulus i ν J m = 1 ∧ c m = 1)
    (ℓQ : SmoothDual ρ)
    (hℓQ : ∀ v, smoothDualPairing ρ ℓQ v =
      smoothDualPairing σ.representation w (E (Compact.averageMap ρ hρ Q hQc v)))
    (hid : ∀ v, smoothDualPairing σ.representation (D ℓQ) (E v) =
      g * smoothDualPairing σ.representation w (E v)) :
    AverageTestDualIdentity hB hA ρ hρ φ L := by
  have := hirr
  -- `D ℓ_Q = g w`, since `E` is surjective.
  have hDQ : D ℓQ = g • w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := hEs y
    change smoothDualPairing σ.representation (D ℓQ) (E v) =
      smoothDualPairing σ.representation (g • w) (E v)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact hid v
  -- `ℓ_Q` is fixed by `Q`.
  have hℓQfix : ∀ k ∈ Q, smoothContragredient ρ k ℓQ = ℓQ := by
    intro k hk
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change smoothDualPairing ρ (smoothContragredient ρ k ℓQ) v = smoothDualPairing ρ ℓQ v
    rw [smoothDualPairing_action, hℓQ, hℓQ]
    have h1 : Compact.averageMap ρ hρ Q hQc (ρ k⁻¹ v) = Compact.averageMap ρ hρ Q hQc v :=
      Compact.orbitMean_apply (ρ.comp Q.toSubgroup.subtype) ⟨k⁻¹, Q.inv_mem hk⟩ v
    rw [h1]
  -- `w` is fixed by `Q ∩ M_J(F)`.
  have hwfix : ∀ m : Mstd, (m : rationalPoints G) ∈ Q →
      smoothContragredient σ.representation m w = w := by
    intro m hm
    have h1 := hDlevi m ℓQ
    rw [hℓQfix _ hm, (hQδ m hm).2, one_smul, hDQ, map_smul] at h1
    exact (smul_right_injective _ hg h1).symm
  -- A basis member inside `Q`.
  obtain ⟨K₁, hK₁B, hK₁Q⟩ := hB.2.mem_iff.mp (Q.isOpen.mem_nhds Q.one_mem)
  have hle : basisOpenSubgroup hB hK₁B ≤ Q := fun x hx => hK₁Q hx
  have hcomm : ∀ p ∈ Q, ∀ v,
      Compact.averageMap ρ hρ (basisOpenSubgroup hB hK₁B) (hB.1 K₁ hK₁B).2.2.2 (ρ p v) =
        ρ p (Compact.averageMap ρ hρ (basisOpenSubgroup hB hK₁B) (hB.1 K₁ hK₁B).2.2.2 v) :=
    fun p hp v => averageMap_translate_of_normalizes ρ hρ _ _ p
      (fun k => mem_iff_conj_mem_of_subgroupOf_normal (hB.1 K₁ hK₁B).1 (hB.1 K₁ hK₁B).2.1
        (hQK hp) k) v
  -- The test functional at `K₁` is fixed by the points `m u'` of `Q`.
  have hℓ₁p : ∀ m : Mstd, (m : rationalPoints G) ∈ Q →
      ∀ u' ∈ standardUnipotentPoints i ν J, (m : rationalPoints G) * u' ∈ Q →
        smoothContragredient ρ ((m : rationalPoints G) * u')
            (averageTestFunctional hB ρ hρ σ E w hK₁B) =
          averageTestFunctional hB ρ hρ σ E w hK₁B := by
    intro m hm u' hu' hp
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change smoothDualPairing ρ (smoothContragredient ρ _
        (averageTestFunctional hB ρ hρ σ E w hK₁B)) v =
      smoothDualPairing ρ (averageTestFunctional hB ρ hρ σ E w hK₁B) v
    rw [smoothDualPairing_action, averageTestFunctional_apply, averageTestFunctional_apply,
      averageTestLinear_apply, averageTestLinear_apply, hcomm _ (Q.inv_mem hp)]
    have hu'' : (m : rationalPoints G) * u'⁻¹ * (m : rationalPoints G)⁻¹ ∈
        standardUnipotentPoints i ν J :=
      (Subgroup.mem_normalizer_iff.mp
        (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν J m.2) u'⁻¹).mp
        ((standardUnipotentPoints i ν J).inv_mem hu')
    have e : ((m : rationalPoints G) * u')⁻¹ =
        ((m⁻¹ : Mstd) : rationalPoints G) *
          ((m : rationalPoints G) * u'⁻¹ * (m : rationalPoints G)⁻¹) := by
      rw [Subgroup.coe_inv]
      group
    have hm' : ((m⁻¹ : Mstd) : rationalPoints G) ∈ Q := Q.inv_mem hm
    rw [e, hE _ _ hu'', (hQδ m⁻¹ hm').1, one_smul]
    rw [show smoothDualPairing σ.representation w (σ.representation m⁻¹
        (E (Compact.averageMap ρ hρ (basisOpenSubgroup hB hK₁B) (hB.1 K₁ hK₁B).2.2.2 v))) =
        smoothDualPairing σ.representation (smoothContragredient σ.representation m w)
          (E (Compact.averageMap ρ hρ (basisOpenSubgroup hB hK₁B) (hB.1 K₁ hK₁B).2.2.2 v))
        from (smoothDualPairing_action m w _).symm, hwfix m hm]
  -- `D` of the test functional at `K₁` is invariant under `Q`.
  have hDq : ∀ k : Q, D (smoothContragredient ρ k.val
      (averageTestFunctional hB ρ hρ σ E w hK₁B)) =
        D (averageTestFunctional hB ρ hρ σ E w hK₁B) := by
    intro k
    obtain ⟨u, hu, m, hm, u', hu', hp, hk⟩ := hQfac k.val k.2
    rw [hk, map_mul, Module.End.mul_apply, hDrad u hu, hℓ₁p m hm u' hu' hp]
  have hD1 := map_averageMap_of_forall_eq (smoothContragredient ρ)
    (isSmooth_smoothContragredient ρ) Q hQc D (averageTestFunctional hB ρ hρ σ E w hK₁B)
    (D (averageTestFunctional hB ρ hρ σ E w hK₁B)) hDq
  -- The average over `Q` of the test functional at `K₁` is `ℓ_Q`.
  have hQavg : Compact.averageMap (smoothContragredient ρ) (isSmooth_smoothContragredient ρ)
      Q hQc (averageTestFunctional hB ρ hρ σ E w hK₁B) = ℓQ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change smoothDualPairing ρ (Compact.averageMap (smoothContragredient ρ)
        (isSmooth_smoothContragredient ρ) Q hQc (averageTestFunctional hB ρ hρ σ E w hK₁B)) v =
      smoothDualPairing ρ ℓQ v
    have havg := Compact.averageMap_mem_fixedVectors (smoothContragredient ρ)
      (isSmooth_smoothContragredient ρ) Q hQc (averageTestFunctional hB ρ hρ σ E w hK₁B)
    have hfix := Compact.averageMap_mem_fixedVectors ρ hρ Q hQc v
    rw [← smoothDualPairing_averageMap ρ hρ Q hQc havg v, hℓQ]
    refine map_averageMap_of_forall_eq (smoothContragredient ρ)
      (isSmooth_smoothContragredient ρ) Q hQc
      ((smoothDualPairing ρ).flip (Compact.averageMap ρ hρ Q hQc v))
      (averageTestFunctional hB ρ hρ σ E w hK₁B) _ (fun k => ?_)
    change smoothDualPairing ρ (smoothContragredient ρ k.val
      (averageTestFunctional hB ρ hρ σ E w hK₁B)) (Compact.averageMap ρ hρ Q hQc v) = _
    have hk : ρ k.val⁻¹ (Compact.averageMap ρ hρ Q hQc v) =
        Compact.averageMap ρ hρ Q hQc v := hfix ⟨k.val⁻¹, Q.inv_mem k.2⟩
    rw [smoothDualPairing_action, hk, averageTestFunctional_apply, averageTestLinear_apply]
    exact congrArg (fun y => smoothDualPairing σ.representation w (E y))
      (Compact.averageMap_id ρ hρ _ _ _ (mem_fixedVectors_of_le ρ hle hfix))
  have hD₁ : D (averageTestFunctional hB ρ hρ σ E w hK₁B) = g • w := by
    rw [← hD1, hQavg, hDQ]
  refine ⟨σ, E, hσ, hscalar, hE, ?_, {w}, ?_, ?_⟩
  · intro v hv ℓ x
    have h := hcoef v ℓ x
    rw [hv, map_zero, map_zero, zero_eq_mul] at h
    exact h.resolve_left hg
  · intro y hy
    obtain ⟨m, hm⟩ := exists_smoothDualPairing_ne_zero_of_isIrreducible σ.representation w hw y hy
    exact ⟨w, Set.mem_singleton w, m, hm⟩
  · intro w' hw'
    rw [Set.mem_singleton_iff] at hw'
    subst hw'
    refine ⟨K₁, hK₁B, fun m hm => hwfix m (hK₁Q hm), fun m hm => (hQδ m (hK₁Q hm)).1,
      fun v x => ?_⟩
    have h := hcoef v (averageTestFunctional hB ρ hρ σ E w' hK₁B) x
    rw [hD₁, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_left_cancel₀ hg h).symm

end Transfer

end Langlands.BruhatTits.SpecialCompact
