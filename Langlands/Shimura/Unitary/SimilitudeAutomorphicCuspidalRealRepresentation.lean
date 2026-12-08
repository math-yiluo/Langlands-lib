import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalClosure
import Langlands.Shimura.Unitary.MultiplierCpowTwist
import Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphicMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule
import Langlands.Shimura.PEL.HarrisRealMaximalCompact
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRepresentation

/-! # Harris real representations on closures of irreducible modules of forms

See `SimilitudeAutomorphicCuspidalRealRepresentation.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology Manifold ContDiff
  InnerProductSpace Matrix
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors InfiniteAdelicGroupPoints
open Langlands.Geometry.Manifold

section Generic

/-- A vector finite for a subgroup `H` is finite for the whole group when finitely many
elements `r j` satisfy `G = ⋃ⱼ H r j`. -/
theorem isFiniteVector_of_cosetRepresentatives {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) {m : ℕ} (r : Fin m → G)
    (hr : ∀ x, ∃ j, x * (r j)⁻¹ ∈ H) {v : V}
    (hv : FiniteVectors.IsFiniteVector (ρ.comp H.subtype) v) :
    FiniteVectors.IsFiniteVector ρ v := by
  have hle : FiniteVectors.orbitSpan ρ v ≤
      ⨆ j, (FiniteVectors.orbitSpan (ρ.comp H.subtype) v).map (ρ (r j)⁻¹) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := hr x⁻¹
    have hh : r j * x ∈ H := by simpa [mul_inv_rev] using H.inv_mem hj
    refine Submodule.mem_iSup_of_mem j ⟨ρ (r j * x) v,
      FiniteVectors.action_mem_orbitSpan (ρ.comp H.subtype) ⟨_, hh⟩ v, ?_⟩
    change ρ (r j)⁻¹ (ρ (r j * x) v) = ρ x v
    rw [← Module.End.mul_apply, ← _root_.map_mul, inv_mul_cancel_left]
  have : Module.Finite ℂ (FiniteVectors.orbitSpan (ρ.comp H.subtype) v) := hv
  exact Submodule.finiteDimensional_of_le hle

/-- A vector whose orbit lies in a finite-dimensional subspace is a finite vector. -/
theorem isFiniteVector_of_forall_mem {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (S : Submodule ℂ V) [FiniteDimensional ℂ S] {v : V}
    (hS : ∀ g, ρ g v ∈ S) : FiniteVectors.IsFiniteVector ρ v := by
  have hle : FiniteVectors.orbitSpan ρ v ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact hS g
  exact Submodule.finiteDimensional_of_le hle

/-- The twist `g ↦ χ(g) ρ(g)` of a representation by a character. -/
def characterTwist {G V : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (χ : G →* ℂˣ) (ρ : G →* (V →L[ℂ] V)) : G →* (V →L[ℂ] V) where
  toFun g := (χ g : ℂ) • ρ g
  map_one' := by rw [_root_.map_one, _root_.map_one, Units.val_one, one_smul]
  map_mul' g h := by
    rw [_root_.map_mul, _root_.map_mul, Units.val_mul, smul_mul_smul_comm]

theorem characterTwist_apply {G V : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (χ : G →* ℂˣ) (ρ : G →* (V →L[ℂ] V)) (g : G) (v : V) :
    characterTwist χ ρ g v = (χ g : ℂ) • ρ g v :=
  rfl

/-- A vector is finite when the images of its translates under an injective linear map lie in
a fixed finite-dimensional subspace. -/
theorem isFiniteVector_of_injective {G V V' : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (ρ : Representation ℂ G V) (T : V →ₗ[ℂ] V')
    (hT : Function.Injective T) (O : Submodule ℂ V') [FiniteDimensional ℂ O] {v : V}
    (hO : ∀ g, T (ρ g v) ∈ O) : FiniteVectors.IsFiniteVector ρ v := by
  have : FiniteDimensional ℂ (O.comap T) :=
    Module.Finite.of_injective ((T.domRestrict (O.comap T)).codRestrict O fun x => x.2)
      fun x y h => Subtype.ext (hT (congrArg Subtype.val h))
  exact isFiniteVector_of_forall_mem ρ (O.comap T) hO

/-- Let `χ` be trivial on a subgroup `H₀ ≤ Kc`, and let finitely many `r j ∈ Km` satisfy
`Km = ⋃ⱼ (H₀ ∩ Km) r j`. A vector finite under the twist `χ ρ` restricted to `Kc` is finite
under `ρ` restricted to `Km`. -/
theorem isFiniteVector_of_characterTwist_cosets {G V : Type*} [Group G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (χ : G →* ℂˣ) (ρ : G →* (V →L[ℂ] V)) (Kc H₀ Km : Subgroup G)
    (hH₀ : H₀ ≤ Kc) (hχ : ∀ g ∈ H₀, χ g = 1) {m : ℕ} (r : Fin m → Km)
    (hr : ∀ x : Km, ∃ j, x * (r j)⁻¹ ∈ H₀.subgroupOf Km) {v : V}
    (hv : FiniteVectors.IsFiniteVector
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (characterTwist χ ρ)).comp
        Kc.subtype) v) :
    FiniteVectors.IsFiniteVector
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ).comp Km.subtype) v := by
  refine isFiniteVector_of_cosetRepresentatives _ (H₀.subgroupOf Km) r hr ?_
  have hle : FiniteVectors.orbitSpan
      (((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ).comp Km.subtype).comp
        (H₀.subgroupOf Km).subtype) v ≤
      FiniteVectors.orbitSpan
        ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (characterTwist χ ρ)).comp
          Kc.subtype) v := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hx : ((x : Km) : G) ∈ H₀ := Subgroup.mem_subgroupOf.mp x.2
    have h := FiniteVectors.action_mem_orbitSpan
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (characterTwist χ ρ)).comp
        Kc.subtype) ⟨_, hH₀ hx⟩ v
    change (χ ((x : Km) : G) : ℂ) • ρ ((x : Km) : G) v ∈ _ at h
    rw [hχ _ hx, Units.val_one, one_smul] at h
    exact h
  have : Module.Finite ℂ (FiniteVectors.orbitSpan
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (characterTwist χ ρ)).comp
        Kc.subtype) v) := hv
  exact Submodule.finiteDimensional_of_le hle

/-- If every translate of `T v` under `ρ'` is the image under `T` of a translate of a
`ρ`-finite vector `v`, then `T v` is `ρ'`-finite. -/
theorem isFiniteVector_of_forall_exists {G G' V V' : Type*} [Monoid G] [Monoid G']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (ρ : Representation ℂ G V)
    (ρ' : Representation ℂ G' V') (T : V →ₗ[ℂ] V') {v : V}
    (hv : FiniteVectors.IsFiniteVector ρ v) (h : ∀ g', ∃ g, ρ' g' (T v) = T (ρ g v)) :
    FiniteVectors.IsFiniteVector ρ' (T v) := by
  have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := hv
  refine isFiniteVector_of_forall_mem ρ' ((FiniteVectors.orbitSpan ρ v).map T) fun g' => ?_
  obtain ⟨g, hg⟩ := h g'
  rw [hg]
  exact Submodule.mem_map_of_mem (FiniteVectors.action_mem_orbitSpan ρ g v)

theorem compSubtype_apply {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : G →* (V →L[ℂ] V)) (K : Subgroup G) (k : K) (v : V) :
    ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ).comp K.subtype) k v =
      ρ k v :=
  rfl

/-- A vector is `K`-finite when the images under an injective linear map of its
`K`-translates lie in a fixed finite-dimensional subspace. -/
theorem isFiniteVector_compSubtype_of_injective {G V V' : Type*} [Group G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [AddCommGroup V'] [Module ℂ V'] (ρ : G →* (V →L[ℂ] V)) (K : Subgroup G)
    (T : V →ₗ[ℂ] V') (hT : Function.Injective T) (O : Submodule ℂ V') [FiniteDimensional ℂ O]
    {v : V} (hO : ∀ k ∈ K, T (ρ k v) ∈ O) :
    FiniteVectors.IsFiniteVector
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ).comp K.subtype) v :=
  isFiniteVector_of_injective _ T hT O fun k => hO k k.2

/-- Let `ρ` act on a subspace `S` and let `ρ (f k)` restrict `π k` for `k ∈ K'`, where `f`
maps `K'` into `K`. A `K`-finite vector of `ρ` is `K'`-finite for `π`. -/
theorem isFiniteVector_normCompactRepresentation_of_restrict {G G' H : Type*} [Group G] [Group G']
    [NormedAddCommGroup H] [NormedSpace ℂ H] (π : G' →* (H →L[ℂ] H)) (S : Submodule ℂ H)
    (ρ : G →* (S →L[ℂ] S)) (K : Subgroup G) (K' : Subgroup G') (f : G' → G)
    (hf : ∀ k ∈ K', f k ∈ K) (hρ : ∀ k x, (ρ (f k) x : H) = π k x) {v : S}
    (hv : FiniteVectors.IsFiniteVector
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ).comp K.subtype) v) :
    FiniteVectors.IsFiniteVector (Langlands.Archimedean.normCompactRepresentation K' π)
      (v : H) :=
  isFiniteVector_of_forall_exists _ _ S.subtype hv fun k => ⟨⟨f k, hf k k.2⟩, (hρ k v).symm⟩

/-- The twist of a continuous representation by a continuous character is continuous. -/
theorem isContinuousRepresentation_characterTwist {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (χ : G →* ℂˣ)
    (ρ : G →* (H →L[ℂ] H)) (hχ : Continuous fun g => (χ g : ℂ))
    (hρ : Langlands.Archimedean.IsContinuousRepresentation ρ) :
    Langlands.Archimedean.IsContinuousRepresentation (characterTwist χ ρ) :=
  (hχ.comp continuous_fst).smul hρ

/-- The twist `χ ρ` agrees with `π` at `f k` when `χ (f k) = 1` and `ρ (f k)` restricts
`π k` to the subspace `S`. -/
theorem coe_characterTwist_of_restrict {G G' H : Type*} [Group G] [Group G']
    [NormedAddCommGroup H] [NormedSpace ℂ H] (χ : G →* ℂˣ) (π : G' →* (H →L[ℂ] H))
    (S : Submodule ℂ H) (ρ : G →* (S →L[ℂ] S)) (f : G' → G)
    (hρ : ∀ k x, (ρ (f k) x : H) = π k x) {k : G'} (hχ : χ (f k) = 1) (x : S) :
    ((characterTwist χ ρ (f k) x : S) : H) = π k x := by
  rw [characterTwist_apply, Submodule.coe_smul, hχ, Units.val_one, one_smul, hρ]

/-- Let `P : H → V'` be injective with `P (ρ (j k) x) = σ k (P x)` for a continuous
homomorphism `j : K → Kc`. If every vector of `H` with `σ`-finite image maps into an admissible
subrepresentation `S` of `σ`, then `ρ` is admissible for `Kc`: composing with `P` embeds the
`Kc`-intertwiners from `τ` into the `K`-intertwiners from `τ ∘ j` into `S`. -/
theorem isAdmissible_of_subrepresentation {G K H V' : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [AddCommGroup V'] [Module ℂ V'] (ρ : G →* (H →L[ℂ] H)) (Kc : Subgroup G) (j : K →* Kc)
    (hj : Continuous j) (σ : Representation ℂ K V') (P : H →ₗ[ℂ] V')
    (hP : Function.Injective P) (hρ : ∀ k x, P (ρ (j k) x) = σ k (P x))
    (S : Subrepresentation σ)
    (hS : ∀ x, FiniteVectors.IsFiniteVector σ (P x) → P x ∈ S.toSubmodule)
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule S.toRepresentation) :
    Langlands.Archimedean.IsAdmissible ρ Kc := by
  intro d τ hτ
  have hfin : FiniteDimensional ℂ
      (Langlands.Archimedean.gkIntertwiners S.toRepresentation d (τ.comp j)) :=
    hadm d (τ.comp j) (hτ.comp hj)
  have hmem (T : Langlands.Archimedean.intertwiners ρ Kc d τ) (x : Fin d → ℂ) :
      P (T.val x) ∈ S.toSubmodule := by
    apply hS
    refine isFiniteVector_of_forall_mem σ (LinearMap.range (P ∘ₗ T.val)) fun k =>
      LinearMap.mem_range.mpr ⟨τ (j k) *ᵥ x, ?_⟩
    rw [LinearMap.comp_apply, T.property (j k) x]
    exact hρ k (T.val x)
  let F : Langlands.Archimedean.intertwiners ρ Kc d τ →ₗ[ℂ]
      Langlands.Archimedean.gkIntertwiners S.toRepresentation d (τ.comp j) :=
    { toFun := fun T => ⟨(P ∘ₗ T.val).codRestrict S.toSubmodule (hmem T), fun k x => by
        apply Subtype.ext
        change P (T.val (τ (j k) *ᵥ x)) = σ k (P (T.val x))
        rw [T.property (j k) x]
        exact hρ k (T.val x)⟩
      map_add' := fun T T' => Subtype.ext (LinearMap.ext fun x => Subtype.ext (map_add P _ _))
      map_smul' := fun c T => Subtype.ext (LinearMap.ext fun x => Subtype.ext (map_smul P c _)) }
  have hF : Function.Injective F := fun T T' h => Subtype.ext (LinearMap.ext fun x => hP
    (congrArg (fun B : Langlands.Archimedean.gkIntertwiners S.toRepresentation d (τ.comp j) =>
      ((B : (Fin d → ℂ) →ₗ[ℂ] S.toSubmodule) x : V')) h))
  exact FiniteDimensional.of_injective (V₂ :=
    Langlands.Archimedean.gkIntertwiners S.toRepresentation d (τ.comp j)) F hF

/-- The corestriction of a continuous homomorphism to a subgroup containing its image is
continuous. -/
theorem continuous_codRestrict {K G : Type*} [Group K] [Group G] [TopologicalSpace K]
    [TopologicalSpace G] (f : K →* G) (Kc : Subgroup G) (hf : ∀ k, f k ∈ Kc)
    (hfc : Continuous f) : Continuous (f.codRestrict Kc hf) :=
  hfc.subtype_mk hf

/-- The product rule at `0` for a scalar factor equal to `1` at `0`. -/
theorem hasDerivAt_smul_of_eq_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {c : ℝ → ℂ} {f : ℝ → H} {c' : ℂ} {f' v : H} (hc : HasDerivAt c c' 0)
    (hf : HasDerivAt f f' 0) (hc0 : c 0 = 1) (hf0 : f 0 = v) :
    HasDerivAt (fun t => c t • f t) (f' + c' • v) 0 := by
  have h := hc.smul hf
  rw [hc0, one_smul, hf0] at h
  exact h

/-- An element of the finite-vector subrepresentation is a finite vector. -/
theorem isFiniteVector_of_mem_subrepresentation {G V : Type*} [Monoid G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (x : (FiniteVectors.subrepresentation ρ).toSubmodule) :
    FiniteVectors.IsFiniteVector ρ x :=
  x.2

section BijectionEquiv

variable {V₁ V₂ V₃ : Type*} [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
  [AddCommMonoid V₃] [Module ℂ V₃] (Γ : V₁ →ₗ[ℂ] V₂) (Λ : V₁ →ₗ[ℂ] V₃)
  (hΓ : Function.Bijective Γ) (hΛ : Function.Bijective Λ)

/-- The linear equivalence `Λ ∘ Γ⁻¹` of two linear bijections out of the same space. -/
def bijectionEquiv : V₂ ≃ₗ[ℂ] V₃ :=
  (LinearEquiv.ofBijective Γ hΓ).symm.trans (LinearEquiv.ofBijective Λ hΛ)

theorem bijectionEquiv_apply (v : V₁) : bijectionEquiv Γ Λ hΓ hΛ (Γ v) = Λ v := by
  change LinearEquiv.ofBijective Λ hΛ
    ((LinearEquiv.ofBijective Γ hΓ).symm (LinearEquiv.ofBijective Γ hΓ v)) = Λ v
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem bijectionEquiv_symm_apply (v : V₁) : (bijectionEquiv Γ Λ hΓ hΛ).symm (Λ v) = Γ v := by
  rw [LinearEquiv.symm_apply_eq, bijectionEquiv_apply]

/-- `Λ ∘ Γ⁻¹` intertwines two actions that `Γ` and `Λ` carry to the same moves on `V₁`. -/
theorem bijectionEquiv_intertwines {G : Type*} [Monoid G] (ρ₂ : Representation ℂ G V₂)
    (ρ₃ : Representation ℂ G V₃) (h : ∀ g v, ∃ w, ρ₂ g (Γ v) = Γ w ∧ ρ₃ g (Λ v) = Λ w) (g : G)
    (x : V₂) : bijectionEquiv Γ Λ hΓ hΛ (ρ₂ g x) = ρ₃ g (bijectionEquiv Γ Λ hΓ hΛ x) := by
  obtain ⟨v, rfl⟩ := hΓ.2 x
  obtain ⟨w, h1, h2⟩ := h g v
  rw [h1, bijectionEquiv_apply, bijectionEquiv_apply, h2]

end BijectionEquiv

section FinitePartLie

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℂ L]
  {V VA : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [AddCommGroup VA] [Module ℂ VA]
  (K : Subgroup G) (ρ : G →* (V →L[ℂ] V)) (M : Submodule ℂ VA)

/-- The `K`-finite vectors of a representation by bounded operators on a Hilbert space, as a
subrepresentation of the restriction of the underlying linear action to `K`. -/
abbrev boundedFinitePart :=
  FiniteVectors.subrepresentation
    ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ).comp K.subtype)

variable (ψ : (boundedFinitePart K ρ).toSubmodule ≃ₗ[ℂ] M)

/-- A Lie action on `M`, transported along `ψ` to the `K`-finite vectors of `ρ`. -/
def finitePartLie (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ M) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (boundedFinitePart K ρ).toSubmodule :=
  ψ.symm.lieConj.toLieHom.comp ξ

theorem finitePartLie_apply (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ M) (X : L)
    (x : (boundedFinitePart K ρ).toSubmodule) :
    finitePartLie K ρ M ψ ξ X x = ψ.symm (ξ X (ψ x)) :=
  rfl

/-- If `ψ` intertwines the `K`-action on the finite vectors with `τ`, the transported Lie
action makes the finite vectors a `(𝔤, K)`-module whenever `(τ, ξ)` is one. -/
theorem isGKModule_finitePartLie [TopologicalSpace G]
    {P : Langlands.Archimedean.HarishChandraPair K L} (τ : Representation ℂ K M)
    (hψ : ∀ k x, ψ ((boundedFinitePart K ρ).toRepresentation k x) = τ k (ψ x))
    {ξ : L →ₗ⁅ℂ⁆ Module.End ℂ M} (h : P.IsGKModule τ ξ) :
    P.IsGKModule (boundedFinitePart K ρ).toRepresentation (finitePartLie K ρ M ψ ξ) :=
  KottwitzReal.isGKModule_of_equiv ψ hψ h

end FinitePartLie

/-- A curve in a Hilbert space has a derivative when its image under a norm-preserving
complex-linear map has the image of the candidate derivative as its derivative. -/
theorem hasDerivAt_of_norm_map_eq {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Module ℂ H] [IsScalarTower ℝ ℂ H]
    (j : V →ₗ[ℂ] H) (hj : ∀ x, ‖j x‖ = ‖x‖) {f : ℝ → V} {v : V} {t : ℝ}
    (h : HasDerivAt (fun u => j (f u)) (j v) t) : HasDerivAt f v t := by
  have hcomm : ∀ u, j (f u - f t - (u - t) • v) = j (f u) - j (f t) - (u - t) • j v := by
    intro u
    rw [map_sub, map_sub, LinearMap.map_smul_of_tower]
  have h1 := Asymptotics.isLittleO_norm_left.mpr (hasDerivAt_iff_isLittleO.mp h)
  refine hasDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_norm_left.mp ?_)
  refine h1.congr_left fun u => ?_
  rw [← hcomm, hj]

section Twist

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Twisting by a character preserves topological irreducibility. -/
theorem isTopologicallyIrreducible_characterTwist (χ : G →* ℂˣ) (ρ : G →* (H →L[ℂ] H))
    (h : Langlands.Archimedean.IsTopologicallyIrreducible ρ) :
    Langlands.Archimedean.IsTopologicallyIrreducible (characterTwist χ ρ) := by
  refine ⟨h.1, fun Z hZc hZinv => h.2 Z hZc fun g w hw => ?_⟩
  have h2 := Z.smul_mem ((χ g : ℂ)⁻¹) (hZinv g w hw)
  rwa [characterTwist_apply, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul] at h2

/-- Precomposition with a surjective homomorphism preserves topological irreducibility. -/
theorem isTopologicallyIrreducible_comp_of_surjective {G' : Type*} [Group G']
    (ρ : G →* (H →L[ℂ] H)) (f : G' →* G) (hf : Function.Surjective f)
    (h : Langlands.Archimedean.IsTopologicallyIrreducible ρ) :
    Langlands.Archimedean.IsTopologicallyIrreducible (ρ.comp f) := by
  refine ⟨h.1, fun Z hZc hZinv => h.2 Z hZc fun g w hw => ?_⟩
  obtain ⟨g', rfl⟩ := hf g
  exact hZinv g' w hw

/-- The twist of a unitary representation is unitary where the character is trivial. -/
theorem inner_characterTwist (χ : G →* ℂˣ) (ρ : G →* (H →L[ℂ] H))
    (hρ : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w) {g : G} (hg : χ g = 1) (v w : H) :
    inner ℂ (characterTwist χ ρ g v) (characterTwist χ ρ g w) = inner ℂ v w := by
  rw [characterTwist_apply, characterTwist_apply, hg, Units.val_one, one_smul, one_smul, hρ]

/-- The twist of a topologically irreducible unitary representation of a group on a Hilbert
space by a character has a central character. -/
theorem exists_centralCharacter_characterTwist [CompleteSpace H] (χ : G →* ℂˣ)
    (ρ : G →* (H →L[ℂ] H)) (hρ : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (hirr : Langlands.Archimedean.IsTopologicallyIrreducible ρ) :
    ∃ c : Subgroup.center G →* ℂˣ, ∀ (z : Subgroup.center G) (x : H),
      characterTwist χ ρ z x = (c z : ℂ) • x := by
  have hscalar (z : Subgroup.center G) : ∃ a : ℂ, ∀ x, characterTwist χ ρ z x = a • x := by
    obtain ⟨b, hb⟩ := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute ρ hρ hirr
      (ρ z) fun g => by
        change ρ z * ρ g = ρ g * ρ z
        rw [← _root_.map_mul, ← _root_.map_mul, Subgroup.mem_center_iff.mp z.2 g]
    refine ⟨(χ z : ℂ) * b, fun x => ?_⟩
    rw [characterTwist_apply, hb, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul]
  choose a ha using hscalar
  have : Nontrivial H := hirr.1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have huniq (b b' : ℂ) (h : b • x₀ = b' • x₀) : b = b' := smul_left_injective ℂ hx₀ h
  let f : Subgroup.center G →* ℂ :=
    { toFun := a
      map_one' := huniq _ _ (by
        rw [← ha, one_smul, Subgroup.coe_one, _root_.map_one]
        rfl)
      map_mul' := fun z w => huniq _ _ (by
        rw [← ha, mul_smul, ← ha, ← ha, Subgroup.coe_mul, _root_.map_mul]
        rfl) }
  exact ⟨f.toHomUnits, fun z x => ha z x⟩

/-- A representation on a closed subspace `S`, given by restricting operators `π g`, is
topologically irreducible when `S ≠ 0` and every closed `π`-invariant subspace of `S` is `0`
or `S`. -/
theorem isTopologicallyIrreducible_of_forall_closed {G H : Type*} [Group G] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (π : G → (H →L[ℂ] H)) (S : Submodule ℂ H) (hS : IsClosed (S : Set H))
    (ρ : G →* (S →L[ℂ] S)) (hρ : ∀ g x, (ρ g x : H) = π g x) (hne : S ≠ ⊥)
    (h : ∀ Z : Submodule ℂ H, IsClosed (Z : Set H) → Z ≤ S → (∀ g x, x ∈ Z → π g x ∈ Z) →
      Z = ⊥ ∨ Z = S) :
    Langlands.Archimedean.IsTopologicallyIrreducible ρ := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hne, fun Z hZc hZinv => ?_⟩
  let Z' : Submodule ℂ H := Z.map S.subtype
  have hZ'c : IsClosed (Z' : Set H) := by
    rw [Submodule.map_coe]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ hZc
  have hZ'le : Z' ≤ S := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hZ'inv : ∀ g x, x ∈ Z' → π g x ∈ Z' := by
    rintro g _ ⟨z, hz, rfl⟩
    exact ⟨_, hZinv g z hz, hρ g z⟩
  rcases h Z' hZ'c hZ'le hZ'inv with h' | h'
  · left
    rw [eq_bot_iff]
    intro z hz
    have hz' : (z : H) ∈ Z' := ⟨z, hz, rfl⟩
    rw [h', Submodule.mem_bot] at hz'
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hz')
  · right
    rw [eq_top_iff]
    intro z _
    have hz' : (z : H) ∈ Z' := by
      rw [h']
      exact z.2
    obtain ⟨z', hz'Z, hzz⟩ := hz'
    rwa [← Subtype.ext hzz]

/-- A representation on a subspace `S`, given by restricting the operators `π (f g)` of a
continuous representation `π` along a continuous map `f`, is continuous. -/
theorem isContinuousRepresentation_of_restrict {G G' H : Type*} [Group G] [Group G']
    [TopologicalSpace G] [TopologicalSpace G'] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (π : G →* (H →L[ℂ] H)) (hπ : Langlands.Archimedean.IsContinuousRepresentation π)
    (S : Submodule ℂ H) (ρ : G' →* (S →L[ℂ] S)) (f : G' → G) (hf : Continuous f)
    (hρ : ∀ g x, (ρ g x : H) = π (f g) x) :
    Langlands.Archimedean.IsContinuousRepresentation ρ := by
  refine continuous_induced_rng.mpr ?_
  have hc : Continuous fun p : G' × S => π (f p.1) (p.2 : H) :=
    hπ.comp ((hf.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  exact hc.congr fun p => (hρ p.1 p.2).symm

end Twist

end Generic

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

set_option quotPrecheck false

local notation "η" => D.multiplierCpowOnPoints
local notation "e∞" => D.infiniteAdelicPointsContinuousEquiv

section Multiplier

omit [IsScalarTower E K A] in
/-- The complex-power multiplier twist is trivial on the real points of multiplier `±1`. -/
theorem multiplierCpowOnPoints_normOne (s : ℂ) {g : D.rationalInvolution.Points ℝ}
    (hg : g ∈ KottwitzReal.normOne D.rationalInvolution) : η s (g, 1) = 1 := by
  apply Units.ext
  have hsq : ((((D.rationalInvolution.baseChange ℝ).multiplier g : ℝˣ) : ℝ)) ^ 2 = 1 := by
    have h : (KottwitzReal.multiplier D.rationalInvolution g) ^ 2 = 1 := hg
    have h' := congrArg (fun x : ℝˣ => (x : ℝ)) h
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h'
    exact h'
  have habs : |(((D.rationalInvolution.baseChange ℝ).multiplier g : ℝˣ) : ℝ)| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs]; exact hsq)
  rw [multiplierCpowOnPoints_apply, multiplierNorm_real, habs, Real.sqrt_one,
    Complex.ofReal_one, Complex.one_cpow, Units.val_one]

omit [IsScalarTower E K A] in
/-- The real component of the complex-power multiplier twist is continuous. -/
theorem continuous_multiplierCpowOnPoints_real (s : ℂ) :
    Continuous fun g : D.rationalInvolution.Points ℝ => (η s (g, 1) : ℂ) := by
  have hν : Continuous fun g : D.rationalInvolution.Points ℝ =>
      (((D.rationalInvolution.baseChange ℝ).multiplier g : ℝˣ) : ℝ) :=
    Units.continuous_val.comp (Points.continuous_multiplier D.rationalInvolution ℝ)
  have hpos (g : D.rationalInvolution.Points ℝ) :
      Real.sqrt |(((D.rationalInvolution.baseChange ℝ).multiplier g : ℝˣ) : ℝ)| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr (Units.ne_zero _))).ne'
  have hlog : Continuous fun g : D.rationalInvolution.Points ℝ =>
      Real.log (Real.sqrt |(((D.rationalInvolution.baseChange ℝ).multiplier g : ℝˣ) : ℝ)|) :=
    (hν.abs.sqrt).log hpos
  simp_rw [D.multiplierCpowOnPoints_real]
  exact (Complex.continuous_ofReal.comp hlog).mul continuous_const |>.cexp

omit [IsScalarTower E K A] in
/-- The real component `g ↦ |ν(g)|^{s/2}` of the complex-power multiplier twist. -/
def multiplierCpowReal (s : ℂ) : D.rationalInvolution.Points ℝ →* ℂˣ :=
  (η s).comp (MonoidHom.inl (D.rationalInvolution.Points ℝ) D.rationalInvolution.FiniteAdelicPoints)

omit [IsScalarTower E K A] in
theorem multiplierCpowReal_apply (s : ℂ) (g : D.rationalInvolution.Points ℝ) :
    D.multiplierCpowReal s g = η s (g, 1) :=
  rfl

omit [IsScalarTower E K A] in
theorem multiplierCpowReal_normOne (s : ℂ) {g : D.rationalInvolution.Points ℝ}
    (hg : g ∈ KottwitzReal.normOne D.rationalInvolution) : D.multiplierCpowReal s g = 1 :=
  D.multiplierCpowOnPoints_normOne s hg

omit [IsScalarTower E K A] in
theorem continuous_multiplierCpowReal (s : ℂ) :
    Continuous fun g : D.rationalInvolution.Points ℝ => (D.multiplierCpowReal s g : ℂ) :=
  D.continuous_multiplierCpowOnPoints_real s

end Multiplier

section ClosureRepresentation

variable (hD : D.IsDivision) (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme)
  (hrho : IsClosedSubgroup rho) (hN : 0 < N)
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
  (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
    D.infiniteRealMaximalCompact C)

local notation "GG" => D.rationalGroupScheme
local notation "μ₀" => canonicalMeasure ℚ D.rationalGroupScheme
local notation "Forms₁" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1
local notation "Kinf" =>
  K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "Φ₁" => D.cuspidalL2Map C hD hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
  hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le
local notation "κ₁" => D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
local notation "πA" => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_ad C)
local notation "ρA" => D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_commute C)
local notation "π∞" => (canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme)
  hG).comp (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "ρK" => Langlands.Archimedean.normCompactRepresentation
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom)
  ((canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme) hG).comp
    (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom)

/-! ### `K_∞` on forms of trivial positive real character -/

/-- On forms of trivial positive real character, every element of `K_∞` acts as an element of
the compact group `K_∞ ∩ K₀`. -/
theorem exists_cuspidalKAction_eq (k : D.archimedeanCentralizer C) :
    ∃ k' : Kinf, ∀ φ : Forms₁, ρA k φ = κ₁ k' φ := by
  obtain ⟨k₀, hk₀, t, ht, hk⟩ := D.exists_archimedeanCompact_mul_positiveRealScalar C k.2
  have hk₀K : k₀ ∈ D.archimedeanCentralizer C := hk₀.1
  have hrK : D.realScalar t ht.ne' ∈ D.archimedeanCentralizer C := by
    have : D.realScalar t ht.ne' = k₀⁻¹ * k := by rw [hk, inv_mul_cancel_left]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hk₀K) k.2
  have hmem : e∞.symm k₀ ∈ Kinf := by
    rw [hK₀inf]
    apply D.infiniteArchimedeanCompact_le_infiniteRealMaximalCompact C
    change e∞ (e∞.symm k₀) ∈ D.archimedeanCompact C
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hk₀
  refine ⟨⟨_, hmem⟩, fun φ => ?_⟩
  have hsplit : k = ⟨k₀, hk₀K⟩ * ⟨D.realScalar t ht.ne', hrK⟩ := Subtype.ext hk
  have hr : ρA ⟨D.realScalar t ht.ne', hrK⟩ φ = φ := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change ((D.automorphicKAction C ⟨D.realScalar t ht.ne', hrK⟩ φ.1 : D.automorphicForms C) :
      D.AdelicPoints → ℂ) p = φ.1.1 p
    rw [automorphicKAction_apply_coe]
    exact D.automorphicCharacterForms_one_realScalar C φ t ht p
  rw [hsplit, _root_.map_mul, Module.End.mul_apply, hr]
  exact (D.cuspidalKAction_eq_automorphicCharacterKAction C hD hsmooth rho hPD hG hrho hN hK₀
    hK₀inf ⟨k₀, hk₀K⟩ ⟨_, hmem⟩ rfl φ).symm

/-- A `K_∞ ∩ K₀`-stable space of forms of trivial positive real character is `K_∞`-stable. -/
theorem automorphicCharacterKAction_mem (W : Submodule ℂ Forms₁)
    (hWK : ∀ (k : Kinf), ∀ φ ∈ W, κ₁ k φ ∈ W) (k : D.archimedeanCentralizer C) {φ : Forms₁}
    (hφ : φ ∈ W) : ρA k φ ∈ W := by
  obtain ⟨k', hk'⟩ := D.exists_cuspidalKAction_eq C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k
  rw [hk']
  exact hWK k' φ hφ

/-! ### Right translation on the closure -/

variable (s : ℂ) (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)))
  (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
    (canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter hG) V)
  (W : Submodule ℂ (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1))
  (hWV : W ≤ V.comap (D.cuspidalL2Map C hD hsmooth
    (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
    hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le))
  (hW : Automorphic.PlaceComponent.IsIrreducible
    (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1)
    (D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf)
    (D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
      (D.positiveRealScalarStabilizer_ad C)) W)
  (hWadm : Automorphic.PlaceComponent.IsAdmissible
    (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1)
    (D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf) W)

/-- Right translation by the real points `GG(ℝ)` on the closure of `Φ(W)`. -/
def cuspidalClosureAction :
    InfiniteAdelicGroupPoints ℚ GG →*
      ((W.map Φ₁).topologicalClosure →L[ℂ] (W.map Φ₁).topologicalClosure) where
  toFun g := ((π∞ g).comp (W.map Φ₁).topologicalClosure.subtypeL).codRestrict _ fun x =>
    D.cuspidalL2Map_closure_invariant C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV W hWV
      hW.2.1.1 hW.2.1.2 hWadm g x.2
  map_one' := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change π∞ 1 (x : Lp ℂ 2 μ₀) = x
    rw [_root_.map_one]
    rfl
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change π∞ (g * h) (x : Lp ℂ 2 μ₀) = π∞ g (π∞ h x)
    rw [_root_.map_mul]
    rfl

local notation "cA" => D.cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV W
  hWV hW hWadm

theorem coe_cuspidalClosureAction (g : InfiniteAdelicGroupPoints ℚ GG) (x : (W.map Φ₁).topologicalClosure) :
    ((cA g x : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀) = π∞ g x :=
  rfl

/-- The representation of `GG(ℝ)` on the closure of `Φ(W)`: right translation twisted by the
character `g ↦ |ν(g)|^{s/2}`. -/
def cuspidalRealAction :
    D.rationalInvolution.Points ℝ →*
      ((W.map Φ₁).topologicalClosure →L[ℂ] (W.map Φ₁).topologicalClosure) :=
  characterTwist (D.multiplierCpowReal s) ((cA).comp e∞.symm.toMulEquiv.toMonoidHom)

local notation "rA" => D.cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W
  hWV hW hWadm

theorem coe_cuspidalRealAction (g : D.rationalInvolution.Points ℝ) (x : (W.map Φ₁).topologicalClosure) :
    ((rA g x : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀) =
      (D.multiplierCpowReal s g : ℂ) • π∞ (e∞.symm g) x :=
  rfl

/-- `Φ` intertwines `K_∞` with right translation by its image in the infinite adelic points. -/
theorem cuspidalL2Map_automorphicCharacterKAction (k : D.archimedeanCentralizer C) (φ : Forms₁) :
    π∞ (e∞.symm k) (Φ₁ φ) = Φ₁ (ρA k φ) := by
  have := (D.compactCanonicalRationalQuotients C hD).2
  exact (D.cuspidalL2Map_kAction C hD hsmooth
    (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
    hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le k φ).symm

/-! ### Properties of the twisted action -/

/-- Right translation by the infinite adelic points is unitary on the closure of `Φ(W)`. -/
theorem inner_cuspidalClosureAction (g : InfiniteAdelicGroupPoints ℚ GG)
    (v w : (W.map Φ₁).topologicalClosure) : inner ℂ (cA g v) (cA g w) = inner ℂ v w := by
  change inner ℂ (π∞ g (v : Lp ℂ 2 μ₀)) (π∞ g (w : Lp ℂ 2 μ₀)) =
    inner ℂ (v : Lp ℂ 2 μ₀) (w : Lp ℂ 2 μ₀)
  exact inner_canonicalL2RightAction hG _ _ _

/-- Right translation by the infinite adelic points is topologically irreducible on the closure
of `Φ(W)`. -/
theorem isTopologicallyIrreducible_cuspidalClosureAction :
    Langlands.Archimedean.IsTopologicallyIrreducible cA := by
  have hne : (W.map Φ₁).topologicalClosure ≠ ⊥ := by
    intro hbot
    apply hW.1
    rw [eq_bot_iff]
    intro φ hφ
    have h1 : Φ₁ φ ∈ (W.map Φ₁).topologicalClosure :=
      (W.map Φ₁).le_topologicalClosure ⟨φ, hφ, rfl⟩
    rw [hbot, Submodule.mem_bot] at h1
    exact (Submodule.mem_bot ℂ).mpr
      (D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
        (h1.trans (map_zero _).symm))
  exact isTopologicallyIrreducible_of_forall_closed (fun g => π∞ g) _
    (W.map Φ₁).isClosed_topologicalClosure cA (fun _ _ => rfl) hne fun Z hZc hZle hZinv =>
      D.cuspidalL2Map_closure_irreducible C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W hW hWadm
        Z hZc hZle hZinv

/-- The twisted action is topologically irreducible. -/
theorem isTopologicallyIrreducible_cuspidalRealAction :
    Langlands.Archimedean.IsTopologicallyIrreducible rA :=
  isTopologicallyIrreducible_characterTwist _ _
    (isTopologicallyIrreducible_comp_of_surjective _ _ e∞.symm.toMulEquiv.surjective
      (D.isTopologicallyIrreducible_cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀
        hK₀inf V hV W hWV hW hWadm))

/-- The twisted action is jointly continuous. -/
theorem isContinuousRepresentation_cuspidalRealAction :
    Langlands.Archimedean.IsContinuousRepresentation rA := by
  have h : Langlands.Archimedean.IsContinuousRepresentation
      ((cA).comp e∞.symm.toMulEquiv.toMonoidHom) :=
    isContinuousRepresentation_of_restrict π∞ (D.isContinuousRepresentation_infinite hG)
      (W.map Φ₁).topologicalClosure ((cA).comp e∞.symm.toMulEquiv.toMonoidHom) e∞.symm
      e∞.symm.continuous fun _ _ => rfl
  exact isContinuousRepresentation_characterTwist (D.multiplierCpowReal s) _
    (D.continuous_multiplierCpowReal s) h

/-- The twisted action is unitary on the real points of multiplier `±1`. -/
theorem inner_cuspidalRealAction_normOne {g : D.rationalInvolution.Points ℝ}
    (hg : g ∈ KottwitzReal.normOne D.rationalInvolution) (x y : (W.map Φ₁).topologicalClosure) :
    ⟪rA g x, rA g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_characterTwist _ _
    (fun g v w => D.inner_cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV W
      hWV hW hWadm (e∞.symm g) v w) (D.multiplierCpowReal_normOne s hg) x y

/-- The twisted action has a central character. -/
theorem exists_centralCharacter_cuspidalRealAction :
    ∃ c : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ,
      KottwitzReal.HasCentralCharacter D.rationalInvolution
        (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp rA) c := by
  have : CompleteSpace (W.map Φ₁).topologicalClosure :=
    (W.map Φ₁).isClosed_topologicalClosure.completeSpace_coe
  have hunit (g : D.rationalInvolution.Points ℝ) (v w : (W.map Φ₁).topologicalClosure) :
      inner ℂ (cA (e∞.symm g) v) (cA (e∞.symm g) w) = inner ℂ v w :=
    D.inner_cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV W hWV hW hWadm
      (e∞.symm g) v w
  have hirr : Langlands.Archimedean.IsTopologicallyIrreducible
      ((cA).comp e∞.symm.toMulEquiv.toMonoidHom) :=
    isTopologicallyIrreducible_comp_of_surjective _ _ e∞.symm.toMulEquiv.surjective
      (D.isTopologicallyIrreducible_cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀
        hK₀inf V hV W hWV hW hWadm)
  have key : ∃ c : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ,
      ∀ (z : Subgroup.center (D.rationalInvolution.Points ℝ)) (x : (W.map Φ₁).topologicalClosure),
        rA z x = (c z : ℂ) • x :=
    exists_centralCharacter_characterTwist _ _ hunit hirr
  obtain ⟨c, hc⟩ := key
  exact ⟨c, hc⟩

/-! ### The `K_∞`-finite vectors of the twisted action -/

private theorem cuspidalL2Map_automorphicCharacterKAction_mem_orbitSpan
    (k : D.archimedeanCentralizer C) (φ : Forms₁) :
    π∞ (e∞.symm k) (Φ₁ φ) ∈ FiniteVectors.orbitSpan ρK (Φ₁ φ) := by
  obtain ⟨k', hk'⟩ := D.exists_cuspidalKAction_eq C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k
  rw [D.cuspidalL2Map_automorphicCharacterKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf,
    hk' φ, D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
  exact FiniteVectors.action_mem_orbitSpan ρK k' _

/-- A `K_∞`-finite vector of the twisted action is finite for `K_∞ ∩ K₀` acting on `L²([GG])`.
The character is trivial on `K_c = K_∞ ∩ ker ν`, and finitely many cosets of `K_c` cover the
maximal compact subgroup `K_max ⊇ K_c` whose preimage is `K_∞ ∩ K₀`. -/
theorem isFiniteVector_of_isFiniteVector_cuspidalRealAction {v : (W.map Φ₁).topologicalClosure}
    (hv : FiniteVectors.IsFiniteVector
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp rA).comp
        (D.archimedeanCentralizer C).subtype) v) :
    FiniteVectors.IsFiniteVector ρK (v : Lp ℂ 2 μ₀) := by
  obtain ⟨m, r, hr⟩ := KottwitzReal.exists_harrisRealMaximalCompact_cosetRepresentatives D C
  have hχ : ∀ g ∈ D.archimedeanCentralizer C ⊓ (KottwitzReal.multiplier D.rationalInvolution).ker,
      D.multiplierCpowReal s g = 1 := by
    intro g hg
    apply D.multiplierCpowReal_normOne s
    change (KottwitzReal.multiplier D.rationalInvolution g) ^ 2 = 1
    rw [MonoidHom.mem_ker.mp hg.2, one_pow]
  have h1 := isFiniteVector_of_characterTwist_cosets (D.multiplierCpowReal s)
    ((cA).comp e∞.symm.toMulEquiv.toMonoidHom) (D.archimedeanCentralizer C) _
    (KottwitzReal.harrisRealMaximalCompact D C) inf_le_left hχ r (fun x => (hr x).exists) hv
  have hρ (k : InfiniteAdelicGroupPoints ℚ GG) (x : (W.map Φ₁).topologicalClosure) :
      ((((cA).comp e∞.symm.toMulEquiv.toMonoidHom) (e∞ k) x : (W.map Φ₁).topologicalClosure) :
        Lp ℂ 2 μ₀) = π∞ k x := by
    have hk : e∞.symm (e∞ k) = k := e∞.symm_apply_apply k
    exact (congrArg (fun g => ((cA g x : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀)) hk).trans
      (D.coe_cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV W hWV hW
        hWadm k x)
  have hf : ∀ k ∈ Kinf, e∞ k ∈ KottwitzReal.harrisRealMaximalCompact D C :=
    fun k hk => hK₀inf.le hk
  exact isFiniteVector_normCompactRepresentation_of_restrict π∞ (W.map Φ₁).topologicalClosure
    ((cA).comp e∞.symm.toMulEquiv.toMonoidHom) (KottwitzReal.harrisRealMaximalCompact D C) Kinf
    e∞ hf hρ h1

/-- The image `Φ(φ)` of a form `φ ∈ W` is a `K_∞`-finite vector of the twisted action. -/
theorem isFiniteVector_cuspidalRealAction_of_mem {φ : Forms₁} (hφ : φ ∈ W) :
    FiniteVectors.IsFiniteVector
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp rA).comp
        (D.archimedeanCentralizer C).subtype)
      (⟨Φ₁ φ, (W.map Φ₁).le_topologicalClosure (Submodule.mem_map_of_mem hφ)⟩ :
        (W.map Φ₁).topologicalClosure) := by
  have hO : FiniteDimensional ℂ (FiniteVectors.orbitSpan ρK (Φ₁ φ)) :=
    (D.cuspidalL2Map_mem_finite C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ).2.1
  let x : (W.map Φ₁).topologicalClosure :=
    ⟨Φ₁ φ, (W.map Φ₁).le_topologicalClosure (Submodule.mem_map_of_mem hφ)⟩
  have hmem : ∀ k ∈ D.archimedeanCentralizer C, (W.map Φ₁).topologicalClosure.subtype (rA k x) ∈
        FiniteVectors.orbitSpan ρK (Φ₁ φ) := by
    intro k hk
    rw [Submodule.subtype_apply,
      D.coe_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm]
    exact Submodule.smul_mem _ _
      (D.cuspidalL2Map_automorphicCharacterKAction_mem_orbitSpan C hD hsmooth rho hPD hG hrho hN
        hK₀ hK₀inf ⟨k, hk⟩ φ)
  exact isFiniteVector_compSubtype_of_injective rA (D.archimedeanCentralizer C)
    (W.map Φ₁).topologicalClosure.subtype Subtype.val_injective
    (FiniteVectors.orbitSpan ρK (Φ₁ φ)) hmem

/-- **Finite part.** The `K_∞`-finite vectors of the twisted action are exactly `Φ(W)`. -/
theorem isFiniteVector_cuspidalRealAction_iff (v : (W.map Φ₁).topologicalClosure) :
    FiniteVectors.IsFiniteVector
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp rA).comp
        (D.archimedeanCentralizer C).subtype) v ↔ (v : Lp ℂ 2 μ₀) ∈ W.map Φ₁ := by
  constructor
  · intro hv
    exact D.mem_map_of_mem_closure_of_isFiniteVector C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W
      hW.2.1.1 hWadm v.2
      (D.isFiniteVector_of_isFiniteVector_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀
        hK₀inf s V hV W hWV hW hWadm hv)
  · rintro ⟨φ, hφ, hv⟩
    have hv' : v = ⟨Φ₁ φ, (W.map Φ₁).le_topologicalClosure (Submodule.mem_map_of_mem hφ)⟩ :=
      Subtype.ext hv.symm
    rw [hv']
    exact D.isFiniteVector_cuspidalRealAction_of_mem C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V
      hV W hWV hW hWadm hφ

/-! ### Admissibility -/

/-- The twisted action is admissible for the maximal compact subgroup `K_max` of `GG(ℝ)`. On
`K_max` the character is trivial, and every `K_max`-intertwiner from a finite-dimensional
representation lands in `K_∞ ∩ K₀`-finite vectors, hence in `Φ(W)`. -/
theorem isAdmissible_cuspidalRealAction_harrisRealMaximalCompact :
    Langlands.Archimedean.IsAdmissible rA (KottwitzReal.harrisRealMaximalCompact D C) := by
  have hf : ∀ k : Kinf, e∞ k ∈ KottwitzReal.harrisRealMaximalCompact D C :=
    fun k => hK₀inf.le k.2
  have hρ (k : InfiniteAdelicGroupPoints ℚ GG) (x : (W.map Φ₁).topologicalClosure) :
      ((((cA).comp e∞.symm.toMulEquiv.toMonoidHom) (e∞ k) x : (W.map Φ₁).topologicalClosure) :
        Lp ℂ 2 μ₀) = π∞ k x := by
    have hk : e∞.symm (e∞ k) = k := e∞.symm_apply_apply k
    exact (congrArg (fun g => ((cA g x : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀)) hk).trans
      (D.coe_cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV W hWV hW
        hWadm k x)
  have hχ (k : Kinf) : D.multiplierCpowReal s (e∞ k) = 1 :=
    D.multiplierCpowReal_normOne s (KottwitzReal.harrisRealMaximalCompact_le_normOne D C (hf k))
  have hj := continuous_codRestrict (e∞.toMulEquiv.toMonoidHom.comp (Subgroup.subtype Kinf))
    (KottwitzReal.harrisRealMaximalCompact D C) hf (e∞.continuous.comp continuous_subtype_val)
  exact isAdmissible_of_subrepresentation rA (KottwitzReal.harrisRealMaximalCompact D C)
    ((e∞.toMulEquiv.toMonoidHom.comp (Subgroup.subtype Kinf)).codRestrict
      (KottwitzReal.harrisRealMaximalCompact D C) hf) hj
    ρK (W.map Φ₁).topologicalClosure.subtype Subtype.val_injective
    (fun k x => coe_characterTwist_of_restrict (D.multiplierCpowReal s) π∞
      (W.map Φ₁).topologicalClosure ((cA).comp e∞.symm.toMulEquiv.toMonoidHom) e∞ hρ (hχ k) x)
    (D.cuspidalMapSubrepresentation C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W hW.2.1.1)
    (fun x hx => D.mem_map_of_mem_closure_of_isFiniteVector C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf W hW.2.1.1 hWadm x.2 hx)
    (D.isAdmissibleGKModule_cuspidalMapSubrepresentation C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf W hW.2.1.1 hWadm)

/-- **Admissibility.** The twisted action is admissible for `K_∞`. -/
theorem isAdmissible_cuspidalRealAction :
    Langlands.Archimedean.IsAdmissible rA (D.archimedeanCentralizer C) :=
  KottwitzReal.isAdmissible_archimedeanCentralizer_of_harrisRealMaximalCompact D C rA
    (D.isAdmissible_cuspidalRealAction_harrisRealMaximalCompact C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf s V hV W hWV hW hWadm)

/-! ### The `(𝔤, K_∞)`-module of `K_∞`-finite vectors -/

/-- Twisting by `|ν|_𝔸^{s/2}` maps forms of trivial positive real character to automorphic
forms. -/
def cuspidalTwistMap : Forms₁ →ₗ[ℂ] D.automorphicForms C :=
  D.multiplierCpowTwistAutomorphicForms C s ∘ₗ
    (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1).subtype

theorem cuspidalTwistMap_injective : Function.Injective (D.cuspidalTwistMap C s) := by
  intro φ ψ h
  apply Subtype.ext
  have h1 := congrArg (D.multiplierCpowTwistAutomorphicForms C (-s)) h
  change D.multiplierCpowTwistAutomorphicForms C (-s)
      (D.multiplierCpowTwistAutomorphicForms C s (φ : D.automorphicForms C)) =
    D.multiplierCpowTwistAutomorphicForms C (-s)
      (D.multiplierCpowTwistAutomorphicForms C s (ψ : D.automorphicForms C)) at h1
  rwa [D.multiplierCpowTwistAutomorphicForms_add C, D.multiplierCpowTwistAutomorphicForms_add C,
    neg_add_cancel, D.multiplierCpowTwistAutomorphicForms_zero C,
    D.multiplierCpowTwistAutomorphicForms_zero C] at h1

/-- `K_∞` acts on twisted forms by the twisted action. -/
theorem automorphicKAction_cuspidalTwistMap (k : D.archimedeanCentralizer C) (φ : Forms₁) :
    D.automorphicKAction C k (D.cuspidalTwistMap C s φ) =
      D.cuspidalTwistMap C s ((D.multiplierCpowReal s k : ℂ) • ρA k φ) :=
  (D.multiplierCpowTwistAutomorphicForms_kAction C s k φ).trans
    (map_smul (D.cuspidalTwistMap C s) _ (ρA k φ)).symm

/-- `𝔤` acts on twisted forms by the action shifted by `λₛ`. -/
theorem automorphicLie_cuspidalTwistMap (X : D.complexLieAlgebra) (φ : Forms₁) :
    D.automorphicLie C X (D.cuspidalTwistMap C s φ) =
      D.cuspidalTwistMap C s (πA X φ + D.multiplierCpowLieCharacter C s X • φ) :=
  D.multiplierCpowTwistAutomorphicForms_lie C s X φ

include hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf hW in
/-- The twist of `W` is stable under `K_∞` and `𝔤`. -/
theorem isStable_cuspidalTwist :
    Automorphic.PlaceComponent.IsStable (D.automorphicKAction C) (D.automorphicLie C)
      (W.map (D.cuspidalTwistMap C s)) := by
  constructor
  · intro k x hx
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hx
    exact ⟨_, W.smul_mem _ (D.automorphicCharacterKAction_mem C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf W hW.2.1.1 k hφ), (D.automorphicKAction_cuspidalTwistMap C s k φ).symm⟩
  · intro X x hx
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hx
    exact ⟨_, W.add_mem (hW.2.1.2 X φ hφ) (W.smul_mem _ hφ),
      (D.automorphicLie_cuspidalTwistMap C s X φ).symm⟩

local notation "F∞" => (boundedFinitePart (D.archimedeanCentralizer C) rA).toSubmodule

/-- `W` maps onto the `K_∞`-finite vectors of the twisted action by `φ ↦ Φ(φ)`. -/
def cuspidalFiniteMap : W →ₗ[ℂ] F∞ where
  toFun φ := ⟨⟨Φ₁ φ, (W.map Φ₁).le_topologicalClosure (Submodule.mem_map_of_mem φ.2)⟩,
    D.isFiniteVector_cuspidalRealAction_of_mem C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV
      W hWV hW hWadm φ.2⟩
  map_add' φ ψ := Subtype.ext (Subtype.ext (map_add Φ₁ (φ : Forms₁) ψ))
  map_smul' c φ := Subtype.ext (Subtype.ext (map_smul Φ₁ c (φ : Forms₁)))

local notation "Γ∞" => D.cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W
  hWV hW hWadm

theorem coe_cuspidalFiniteMap (φ : W) :
    (((Γ∞ φ : F∞) : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀) = Φ₁ φ :=
  rfl

theorem cuspidalFiniteMap_bijective : Function.Bijective Γ∞ := by
  constructor
  · intro φ ψ h
    exact Subtype.ext (D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      (congrArg (fun x : F∞ => ((x : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀)) h))
  · intro x
    have hfin := isFiniteVector_of_mem_subrepresentation
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp rA).comp
        (D.archimedeanCentralizer C).subtype) x
    have h2 := (D.isFiniteVector_cuspidalRealAction_iff C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf s V hV W hWV hW hWadm x.1).mp hfin
    obtain ⟨φ, hφ, hx⟩ := h2
    exact ⟨⟨φ, hφ⟩, Subtype.ext (Subtype.ext hx)⟩

/-- The identification of the `K_∞`-finite vectors with the twist of `W`. -/
def cuspidalFiniteEquiv : F∞ ≃ₗ[ℂ] W.map (D.cuspidalTwistMap C s) :=
  bijectionEquiv (V₁ := W) (V₂ := F∞) (V₃ := W.map (D.cuspidalTwistMap C s))
    Γ∞ (Submodule.equivMapOfInjective (D.cuspidalTwistMap C s)
      (D.cuspidalTwistMap_injective C s) W).toLinearMap
    (D.cuspidalFiniteMap_bijective C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW
      hWadm)
    (Submodule.equivMapOfInjective (D.cuspidalTwistMap C s)
      (D.cuspidalTwistMap_injective C s) W).bijective

local notation "ψ∞" => D.cuspidalFiniteEquiv C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W
  hWV hW hWadm
local notation "ρF" => (boundedFinitePart (D.archimedeanCentralizer C) rA).toRepresentation

/-- `K_∞` acts on the finite vector `Φ(φ)` through the twisted action on `φ`. -/
theorem cuspidalRealAction_cuspidalFiniteMap (k : D.archimedeanCentralizer C) (φ : W) :
    ρF k (Γ∞ φ) = Γ∞ ⟨(D.multiplierCpowReal s k : ℂ) • ρA k φ,
      W.smul_mem _ (D.automorphicCharacterKAction_mem C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W
        hW.2.1.1 k φ.2)⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  exact (D.coe_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm
    k (Γ∞ φ).1).trans ((congrArg (fun y : Lp ℂ 2 μ₀ => (D.multiplierCpowReal s k : ℂ) • y)
      (D.cuspidalL2Map_automorphicCharacterKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k
        φ)).trans (map_smul Φ₁ (D.multiplierCpowReal s k : ℂ) (ρA k φ)).symm)

/-- The identification of the finite vectors with the twist of `W` intertwines `K_∞`. -/
theorem cuspidalFiniteEquiv_intertwines (k : D.archimedeanCentralizer C) (x : F∞) :
    ψ∞ (ρF k x) = Automorphic.PlaceComponent.restrictCompact
      (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW) k (ψ∞ x) := by
  have key := bijectionEquiv_intertwines (V₁ := W) (V₂ := F∞)
    (V₃ := W.map (D.cuspidalTwistMap C s)) (G := D.archimedeanCentralizer C)
    Γ∞ (Submodule.equivMapOfInjective
      (D.cuspidalTwistMap C s) (D.cuspidalTwistMap_injective C s) W).toLinearMap
    (D.cuspidalFiniteMap_bijective C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW
      hWadm)
    (Submodule.equivMapOfInjective (D.cuspidalTwistMap C s)
      (D.cuspidalTwistMap_injective C s) W).bijective ρF
    (Automorphic.PlaceComponent.restrictCompact
      (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW))
    (fun k φ => ⟨_, D.cuspidalRealAction_cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf s V hV W hWV hW hWadm k φ,
      Subtype.ext (D.automorphicKAction_cuspidalTwistMap C s k φ)⟩) k x
  exact key

end ClosureRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData
