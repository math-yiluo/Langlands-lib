import Langlands.Representation.CompactMaschke
import Langlands.Representation.Archimedean.GKModuleDensity
import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Automorphic.CuspidalArchimedeanGenericComponentReduction

/-!
# Independent families in an admissible `(𝔤, K)`-module with an infinitesimal character

Let `(ρ, π)` be an action of a group `K` and of a complex Lie algebra `𝔤` on a complex vector
space `V`, and let `W ⊆ V` be a subspace that is admissible for `K`
(`Langlands.Automorphic.PlaceComponent.IsAdmissible`). Assume that, up to isomorphism, there are
only finitely many irreducible admissible `(𝔤, K)`-modules on which every element `z` of the
centre of `U(𝔤)` acts by a fixed scalar `c z` (Harish-Chandra's finiteness theorem), and that
`K` is a compact group times scalars on `W`: every `k ∈ K` acts on `W` as a scalar multiple of
an element `ι k₀` of the image of a compact group `K₀`. Then an independent family of nonzero
`(𝔤, K)`-stable subspaces of `W` on which every `z` acts by `c z` is finite
(`finite_of_iSupIndep_of_isAdmissible`).

The proof follows the argument behind Borel–Wallach, *Continuous cohomology, discrete
subgroups, and representations of reductive groups*, I.5.5: a nonzero vector `v` of a member
`M i` generates a stable subspace `N`; by Zorn's lemma `N` has a maximal stable subspace not
containing `v`, whose quotient `Q` is irreducible. The quotient is admissible because every
`K`-intertwiner into it lifts to `N ⊆ W` (`exists_lift_intertwiner_of_compact_mul_scalar`,
from Maschke's theorem for the compact group `K₀`), so `Q` is isomorphic to one of the finitely
many irreducible modules. Lifting a fixed `K`-type of that module gives a nonzero
`K`-intertwiner into `M i` from one of finitely many matrix representations; independence of the
`M i` makes these intertwiners linearly independent, and admissibility bounds their number.

Auxiliary results: the action of `𝔤` on a quotient by a stable subspace
(`quotientLieAction`), quotients of `(𝔤, K)`-modules (`isGKModule_quotient`), and the
compatibility of the action of `U(𝔤)` with intertwiners (`lift_apply_of_intertwines`).

See `GKModuleIndependentFamilyFinite.md`.
-/

noncomputable section

open Module
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uK₀ uL u uN uQ

open Langlands.Automorphic

/-! ### Lie algebra actions on quotients and the enveloping algebra -/

section QuotientLie

variable {L : Type uL} [LieRing L] [LieAlgebra ℂ L] {M : Type u} [AddCommGroup M] [Module ℂ M]

/-- The action of `L` on the quotient of `M` by an `L`-stable subspace `S`. -/
def quotientLieAction (π : L →ₗ⁅ℂ⁆ Module.End ℂ M) (S : Submodule ℂ M)
    (hS : ∀ X, S ≤ S.comap (π X)) : L →ₗ⁅ℂ⁆ Module.End ℂ (M ⧸ S) where
  toFun X := S.mapQ S (π X) (hS X)
  map_add' X Y := by
    ext x
    simp
  map_smul' c X := by
    ext x
    simp
  map_lie' {X Y} := by
    ext x
    simp [LieRing.of_associative_ring_bracket]

@[simp] theorem quotientLieAction_mk (π : L →ₗ⁅ℂ⁆ Module.End ℂ M) (S : Submodule ℂ M)
    (hS : ∀ X, S ≤ S.comap (π X)) (X : L) (x : M) :
    quotientLieAction π S hS X (Submodule.Quotient.mk x) = Submodule.Quotient.mk (π X x) :=
  rfl

/-- A linear map intertwining two actions of `L` intertwines the actions of the universal
enveloping algebra. -/
private theorem lift_apply_of_intertwines {M' : Type uQ} [AddCommGroup M'] [Module ℂ M']
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ M) (π' : L →ₗ⁅ℂ⁆ Module.End ℂ M') (f : M →ₗ[ℂ] M')
    (hf : ∀ X x, f (π X x) = π' X (f x)) (u : UniversalEnvelopingAlgebra ℂ L) (x : M) :
    f (UniversalEnvelopingAlgebra.lift ℂ π u x) =
      UniversalEnvelopingAlgebra.lift ℂ π' u (f x) := by
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℂ L t = u :=
    RingCon.mkₐ_surjective (α := ℂ) _ u
  induction t using TensorAlgebra.induction generalizing x with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | «ι» X =>
    change f (UniversalEnvelopingAlgebra.lift ℂ π (UniversalEnvelopingAlgebra.ι ℂ X) x) =
      UniversalEnvelopingAlgebra.lift ℂ π' (UniversalEnvelopingAlgebra.ι ℂ X) (f x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply, hf]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]

end QuotientLie

/-! ### Quotients of `(𝔤, K)`-modules -/

section QuotientGK

variable {K : Type uK} [Group K] [TopologicalSpace K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  (P : HarishChandraPair K L) {M : Type u} [AddCommGroup M] [Module ℂ M]
  {κ : Representation ℂ K M} {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- **Quotients of `(𝔤, K)`-modules.** The quotient of a `(𝔤, K)`-module by a subspace stable
under `K` and `𝔤` is a `(𝔤, K)`-module with the induced actions. -/
theorem isGKModule_quotient (h : P.IsGKModule κ π) (S : Submodule ℂ M)
    (hSκ : ∀ k, S ≤ S.comap (κ k)) (hSπ : ∀ X, S ≤ S.comap (π X)) :
    P.IsGKModule (κ.quotient S hSκ) (quotientLieAction π S hSπ) := by
  obtain ⟨hfin, hcont, hderiv, hcov⟩ := h
  refine ⟨fun q => ?_, fun q ℓ => ?_, fun γ X hγ q ℓ => ?_, fun k X q => ?_⟩
  · obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    have hx : Module.Finite ℂ (FiniteVectors.orbitSpan κ x) := hfin x
    have hle : FiniteVectors.orbitSpan (κ.quotient S hSκ) (S.mkQ x) ≤
        (FiniteVectors.orbitSpan κ x).map S.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact ⟨κ k x, FiniteVectors.action_mem_orbitSpan κ k x, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  · obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    exact hcont x (ℓ ∘ₗ S.mkQ)
  · obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    exact hderiv γ X hγ x (ℓ ∘ₗ S.mkQ)
  · obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    change S.mkQ (κ k (π X x)) = S.mkQ (π (P.ad k X) (κ k x))
    rw [hcov k X x]

end QuotientGK

/-! ### Lifting intertwiners for a compact group up to scalars -/

section Lift

variable {K : Type uK} [Group K] [TopologicalSpace K]
  {K₀ : Type uK₀} [Group K₀] [TopologicalSpace K₀] [IsTopologicalGroup K₀] [CompactSpace K₀]
  (ι : K₀ →* K) (hι : Continuous ι)
  {N : Type uN} [AddCommGroup N] [Module ℂ N] {N'' : Type uQ} [AddCommGroup N''] [Module ℂ N'']

include hι in
/-- **Lifting intertwiners through equivariant surjections.** Let `κ` be a representation of
`K` on `N` whose vectors lie in finite-dimensional stable subspaces and whose matrix
coefficients are continuous, and suppose that every `k ∈ K` acts on `N` as a scalar multiple of
`ι k₀` for some `k₀` in a compact group `K₀`. If `q : N → N''` is an equivariant surjection,
every `K`-intertwiner `ψ` from a matrix representation `τ` into `N''` lifts to a
`K`-intertwiner `ψ'` into `N` with `q ∘ ψ' = ψ`. -/
theorem exists_lift_intertwiner_of_compact_mul_scalar (κ : Representation ℂ K N)
    (κ'' : Representation ℂ K N'')
    (hfin : ∀ x : N, ∃ E : Submodule ℂ N, FiniteDimensional ℂ E ∧ x ∈ E ∧
      ∀ (k : K), ∀ y ∈ E, κ k y ∈ E)
    (hweak : ∀ (μ : N →ₗ[ℂ] ℂ) (x : N), Continuous fun k => μ (κ k x))
    (hsplit : ∀ k : K, ∃ (k₀ : K₀) (a : ℂ), ∀ x, κ k x = a • κ (ι k₀) x)
    (q : N →ₗ[ℂ] N'') (hqs : Function.Surjective q) (hq : ∀ k x, q (κ k x) = κ'' k (q x))
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (ψ : (Fin d → ℂ) →ₗ[ℂ] N'')
    (hψ : ∀ k x, ψ (τ k *ᵥ x) = κ'' k (ψ x)) :
    ∃ ψ' : (Fin d → ℂ) →ₗ[ℂ] N, (∀ k x, ψ' (τ k *ᵥ x) = κ k (ψ' x)) ∧ q ∘ₗ ψ' = ψ := by
  classical
  -- the range `T` of `ψ`, a finite-dimensional `K`-stable subspace, as a matrix representation
  let T : Submodule ℂ N'' := LinearMap.range ψ
  have hT : ∀ (k : K), ∀ w ∈ T, κ'' k w ∈ T := by
    rintro k _ ⟨x, rfl⟩
    exact ⟨τ k *ᵥ x, hψ k x⟩
  let b := Module.finBasis ℂ T
  let τ' := GKModuleDensity.matrixRep T hT b
  let incl := GKModuleDensity.inclusion T b
  have hincl : Function.Injective incl := by
    intro x y hxy
    exact b.equivFun.symm.injective (Subtype.ext hxy)
  -- a lift over the compact group `K₀`
  obtain ⟨s, hs, hqs'⟩ := CompactMaschke.exists_lift_intertwiner (κ.comp ι) (κ''.comp ι)
    (fun x => by
      obtain ⟨E, hE, hxE, hEs⟩ := hfin x
      exact ⟨E, hE, hxE, fun k y hy => hEs (ι k) y hy⟩)
    (fun μ x => (hweak μ x).comp hι) q (fun k x => hq (ι k) x) (τ'.comp ι) incl
    (fun k x => GKModuleDensity.inclusion_mem T hT b (ι k) x) (fun x => hqs _)
  -- the lift intertwines all of `K`
  have hs' : ∀ k y, s (τ' k *ᵥ y) = κ k (s y) := by
    intro k y
    obtain ⟨k₀, a, hk⟩ := hsplit k
    have hk'' : ∀ w, κ'' k w = a • κ'' (ι k₀) w := by
      intro w
      obtain ⟨x, rfl⟩ := hqs w
      rw [← hq, ← hq, hk, map_smul]
    have hτ' : τ' k *ᵥ y = a • (τ' (ι k₀) *ᵥ y) := by
      apply hincl
      rw [GKModuleDensity.inclusion_mem, map_smul, GKModuleDensity.inclusion_mem, hk'']
    rw [hτ', map_smul, hk]
    congr 1
    exact hs k₀ y
  -- coordinates of `ψ` in the basis `b`
  let e : (Fin d → ℂ) →ₗ[ℂ] (Fin (finrank ℂ T) → ℂ) :=
    b.equivFun.toLinearMap ∘ₗ ψ.rangeRestrict
  have he : ∀ x, incl (e x) = ψ x := by
    intro x
    simp [incl, e, GKModuleDensity.inclusion]
  have heτ : ∀ k x, e (τ k *ᵥ x) = τ' k *ᵥ e x := by
    intro k x
    apply hincl
    rw [he, GKModuleDensity.inclusion_mem, he, hψ]
  refine ⟨s ∘ₗ e, fun k x => ?_, ?_⟩
  · change s (e (τ k *ᵥ x)) = κ k (s (e x))
    rw [heτ, hs']
  · apply LinearMap.ext
    intro x
    change (q ∘ₗ s) (e x) = ψ x
    rw [hqs', he]

end Lift

/-! ### Irreducible quotients of cyclic submodules -/

section Cyclic

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {V : Type u} [AddCommGroup V] [Module ℂ V]

open PlaceComponent

/-- **An irreducible subquotient.** A nonzero vector `v` of a subspace `M'` stable under `K` and
`𝔤` lies in a stable subspace `N ⊆ M'` with a stable subspace `S` of `N` such that `N / S` is an
irreducible `(𝔤, K)`-module: `N` is the stable subspace generated by `v`, and `S` is a maximal
stable subspace of `N` not containing `v` (Zorn's lemma). -/
theorem exists_isIrreducibleGKModule_quotient (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {M' : Submodule ℂ V} (hM' : IsStable ρ π M') {v : V}
    (hv : v ∈ M') (hv0 : v ≠ 0) :
    ∃ (N : Submodule ℂ V) (hN : IsStable ρ π N), N ≤ M' ∧
      ∃ (S : Submodule ℂ N) (hSκ : ∀ k, S ≤ S.comap (restrictCompact hN k))
        (hSπ : ∀ X, S ≤ S.comap (restrictLie hN X)),
        IsIrreducibleGKModule ((restrictCompact hN).quotient S hSκ)
          (quotientLieAction (restrictLie hN) S hSπ) := by
  classical
  let N : Submodule ℂ V := sInf {S | IsStable ρ π S ∧ v ∈ S}
  have hN : IsStable ρ π N := by
    constructor
    · intro k x hx
      rw [Submodule.mem_sInf] at hx ⊢
      exact fun S hS => hS.1.1 k x (hx S hS)
    · intro X x hx
      rw [Submodule.mem_sInf] at hx ⊢
      exact fun S hS => hS.1.2 X x (hx S hS)
  have hvN : v ∈ N := Submodule.mem_sInf.mpr fun S hS => hS.2
  have hNmin : ∀ S : Submodule ℂ V, IsStable ρ π S → v ∈ S → N ≤ S :=
    fun S hS hvS => sInf_le ⟨hS, hvS⟩
  refine ⟨N, hN, hNmin M' hM' hv, ?_⟩
  let κN := restrictCompact hN
  let πN := restrictLie hN
  let v' : N := ⟨v, hvN⟩
  let 𝒮 : Set (Submodule ℂ N) :=
    {S | (∀ k, S ≤ S.comap (κN k)) ∧ (∀ X, S ≤ S.comap (πN X)) ∧ v' ∉ S}
  have hbot : (⊥ : Submodule ℂ N) ∈ 𝒮 := by
    refine ⟨fun k => bot_le, fun X => bot_le, ?_⟩
    rw [Submodule.mem_bot]
    intro h
    exact hv0 (congrArg Subtype.val h)
  have hchain : ∀ ch ⊆ 𝒮, IsChain (· ≤ ·) ch → ∀ y ∈ ch, ∃ ub ∈ 𝒮, ∀ z ∈ ch, z ≤ ub := by
    intro ch hch hc y hy
    have hne : ch.Nonempty := ⟨y, hy⟩
    have hdir : DirectedOn (· ≤ ·) ch := hc.directedOn
    refine ⟨sSup ch, ⟨fun k => ?_, fun X => ?_, fun hx => ?_⟩, fun z hz => le_sSup hz⟩
    · intro x hx
      obtain ⟨S', hS', hxS'⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx
      exact le_sSup hS' ((hch hS').1 k hxS')
    · intro x hx
      obtain ⟨S', hS', hxS'⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx
      exact le_sSup hS' ((hch hS').2.1 X hxS')
    · obtain ⟨S', hS', hxS'⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx
      exact (hch hS').2.2 hxS'
  obtain ⟨S, -, hSmax⟩ := zorn_le_nonempty₀ 𝒮 hchain ⊥ hbot
  obtain ⟨hSκ, hSπ, hvS⟩ := hSmax.prop
  refine ⟨S, hSκ, hSπ, ⟨⟨S.mkQ v', 0, ?_⟩⟩, ?_⟩
  · rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hvS
  intro T hTκ hTπ
  let T' : Submodule ℂ N := T.comap S.mkQ
  have hST' : S ≤ T' := by
    intro x hx
    change S.mkQ x ∈ T
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact T.zero_mem
  have hT'κ : ∀ k, T' ≤ T'.comap (κN k) := by
    intro k x hx
    exact hTκ k _ hx
  have hT'π : ∀ X, T' ≤ T'.comap (πN X) := by
    intro X x hx
    exact hTπ X _ hx
  by_cases hvT : v' ∈ T'
  · right
    have hstab : IsStable ρ π (T'.map N.subtype) := by
      refine ⟨fun k w hw => ?_, fun X w hw => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := hw
        exact ⟨κN k y, hT'κ k hy, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hw
        exact ⟨πN X y, hT'π X hy, rfl⟩
    have hle := hNmin _ hstab ⟨v', hvT, rfl⟩
    have hall : ∀ x : N, x ∈ T' := by
      intro x
      obtain ⟨y, hy, hyx⟩ := hle x.2
      rwa [show y = x from Subtype.ext hyx] at hy
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    exact hall x
  · left
    have hT'S : T' ≤ S := hSmax.2 ⟨hT'κ, hT'π, hvT⟩ hST'
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hT'S hq

end Cyclic

/-! ### Finiteness of independent families -/

section Main

variable {K : Type uK} [Group K] [TopologicalSpace K]
  {K₀ : Type uK₀} [Group K₀] [TopologicalSpace K₀] [IsTopologicalGroup K₀] [CompactSpace K₀]
  {L : Type uL} [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)
  {V : Type u} [AddCommGroup V] [Module ℂ V]

open PlaceComponent

/-- **Finiteness of independent families of `(𝔤, K)`-submodules.** Let `W` be a subspace of
`V` that is admissible for `K`, on which every `k ∈ K` acts as a scalar multiple of `ι₀ k₀` for
some `k₀` in a compact group `K₀`, and such that every stable subspace of `V` is a
`(𝔤, K)`-module. Assume that there are finitely many `(𝔤, K)`-modules `U j` such that every
irreducible admissible `(𝔤, K)`-module of universe `u` on which each central element `z` of
`U(𝔤)` acts by `c z` is isomorphic to some `U j`. Then an independent family of nonzero
subspaces of `W`, stable under `K` and `𝔤`, on which every `z` acts by `c z`, is indexed by a
finite type. -/
theorem finite_of_iSupIndep_of_isAdmissible (ι₀ : K₀ →* K) (hι₀ : Continuous ι₀)
    (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (W : Submodule ℂ V)
    (c : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) → ℂ)
    (hGK : ∀ (N : Submodule ℂ V) (hN : IsStable ρ π N),
      P.IsGKModule (restrictCompact hN) (restrictLie hN))
    (hadm : PlaceComponent.IsAdmissible ρ W)
    (hsplit : ∀ k : K, ∃ (k₀ : K₀) (a : ℂ), ∀ w ∈ W, ρ k w = a • ρ (ι₀ k₀) w)
    (hB : ∃ (m : ℕ) (U : Fin m → Type u) (_ : ∀ j, AddCommGroup (U j))
      (_ : ∀ j, Module ℂ (U j)) (ρU : ∀ j, Representation ℂ K (U j))
      (πU : ∀ j, L →ₗ⁅ℂ⁆ Module.End ℂ (U j)),
      (∀ j, P.IsGKModule (ρU j) (πU j) ∧ IsIrreducibleGKModule (ρU j) (πU j) ∧
        IsAdmissibleGKModule (ρU j)) ∧
      ∀ (M : Type u) [AddCommGroup M] [Module ℂ M] (ρM : Representation ℂ K M)
        (πM : L →ₗ⁅ℂ⁆ Module.End ℂ M),
        P.IsGKModule ρM πM → IsIrreducibleGKModule ρM πM → IsAdmissibleGKModule ρM →
        (∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
          UniversalEnvelopingAlgebra.lift ℂ πM z = c z • 1) →
        ∃ (j : Fin m) (e : M ≃ₗ[ℂ] U j), (∀ k x, e (ρM k x) = ρU j k (e x)) ∧
          ∀ X x, e (πM X x) = πU j X (e x))
    {ι : Type*} (M : ι → Submodule ℂ V) (hind : iSupIndep M) (hne : ∀ i, M i ≠ ⊥)
    (hMW : ∀ i, M i ≤ W) (hMs : ∀ i, IsStable ρ π (M i))
    (hcent : ∀ i, ∀ φ ∈ M i, ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
      UniversalEnvelopingAlgebra.lift ℂ π z φ = c z • φ) :
    Finite ι := by
  classical
  obtain ⟨m, U, _, _, ρU, πU, hU, hiso⟩ := hB
  -- a `K`-type of every `U j`
  have htype : ∀ j, ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ)
      (f : (Fin d → ℂ) →ₗ[ℂ] U j), Continuous τ ∧ (∀ k x, f (τ k *ᵥ x) = ρU j k (f x)) ∧
      f ≠ 0 := by
    intro j
    obtain ⟨hgk, hirr, -⟩ := hU j
    have : Nontrivial (U j) := hirr.1
    obtain ⟨w, hw⟩ := exists_ne (0 : U j)
    let F := FiniteVectors.orbitSpan (ρU j) w
    have hF : ∀ (k : K), ∀ y ∈ F, ρU j k y ∈ F := fun k y hy =>
      (FiniteVectors.orbitSubrepresentation (ρU j) w).apply_mem_toSubmodule k hy
    have : Module.Finite ℂ F := hgk.1 w
    let b := Module.finBasis ℂ F
    refine ⟨_, GKModuleDensity.matrixRep F hF b, GKModuleDensity.inclusion F b,
      GKModuleDensity.continuous_matrixRep F hF b hgk.2.1,
      GKModuleDensity.inclusion_mem F hF b, ?_⟩
    intro h0
    apply hw
    have := congrArg (fun g : (Fin _ → ℂ) →ₗ[ℂ] U j =>
      g (b.equivFun ⟨w, FiniteVectors.self_mem_orbitSpan _ w⟩)) h0
    simpa [GKModuleDensity.inclusion] using this
  choose d τ f hτc hfτ hf0 using htype
  -- every member receives a nonzero intertwiner from one of the `K`-types
  have hclaim : ∀ i, ∃ j, ∃ T : (Fin (d j) → ℂ) →ₗ[ℂ] V,
      T ∈ PlaceComponent.intertwiners ρ W (d j) (τ j) ∧ T ≠ 0 ∧ ∀ x, T x ∈ M i := by
    intro i
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne i)
    obtain ⟨N, hN, hNM, S, hSκ, hSπ, hirr⟩ :=
      exists_isIrreducibleGKModule_quotient ρ π (hMs i) hv hv0
    have hNW : N ≤ W := hNM.trans (hMW i)
    let κN := restrictCompact hN
    let πN := restrictLie hN
    let κQ := κN.quotient S hSκ
    let πQ := quotientLieAction πN S hSπ
    have hgkN : P.IsGKModule κN πN := hGK N hN
    have hgkQ : P.IsGKModule κQ πQ := isGKModule_quotient P hgkN S hSκ hSπ
    -- intertwiners into the quotient lift to `N`
    have hlift : ∀ {d' : ℕ} (τ' : K →* Matrix (Fin d') (Fin d') ℂ)
        (ψ : (Fin d' → ℂ) →ₗ[ℂ] N ⧸ S), (∀ k x, ψ (τ' k *ᵥ x) = κQ k (ψ x)) →
        ∃ ψ' : (Fin d' → ℂ) →ₗ[ℂ] N, (∀ k x, ψ' (τ' k *ᵥ x) = κN k (ψ' x)) ∧
          S.mkQ ∘ₗ ψ' = ψ := by
      intro d' τ' ψ hψ
      refine exists_lift_intertwiner_of_compact_mul_scalar ι₀ hι₀ κN κQ (fun x => ?_)
        (fun μ x => hgkN.2.1 x μ) (fun k => ?_) S.mkQ S.mkQ_surjective (fun k x => rfl) τ' ψ hψ
      · exact ⟨FiniteVectors.orbitSpan κN x, hgkN.1 x, FiniteVectors.self_mem_orbitSpan κN x,
          fun k y hy => (FiniteVectors.orbitSubrepresentation κN x).apply_mem_toSubmodule k hy⟩
      · obtain ⟨k₀, a, hk⟩ := hsplit k
        exact ⟨k₀, a, fun x => Subtype.ext (hk x (hNW x.2))⟩
    -- the quotient is admissible
    have hadmQ : IsAdmissibleGKModule κQ := by
      intro d' τ' hτ'
      have hfinW : FiniteDimensional ℂ (PlaceComponent.intertwiners ρ W d' τ') := hadm d' τ' hτ'
      let Ψ : gkIntertwiners κN d' τ' →ₗ[ℂ] PlaceComponent.intertwiners ρ W d' τ' :=
        { toFun := fun T => ⟨N.subtype ∘ₗ T.1, fun x => hNW (T.1 x).2,
            fun k x => congrArg Subtype.val (T.2 k x)⟩
          map_add' := fun _ _ => Subtype.ext (LinearMap.comp_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (LinearMap.comp_smul _ _ _) }
      have hΨ : Function.Injective Ψ := by
        intro S₁ S₂ h
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg
          (fun U : PlaceComponent.intertwiners ρ W d' τ' => (U : (Fin d' → ℂ) →ₗ[ℂ] V) x) h
      have : FiniteDimensional ℂ (gkIntertwiners κN d' τ') := Module.Finite.of_injective Ψ hΨ
      let Φ : gkIntertwiners κN d' τ' →ₗ[ℂ] gkIntertwiners κQ d' τ' :=
        { toFun := fun T => ⟨S.mkQ ∘ₗ T.1, fun k x => by
            change S.mkQ (T.1 (τ' k *ᵥ x)) = κQ k (S.mkQ (T.1 x))
            rw [T.2 k x]
            rfl⟩
          map_add' := fun _ _ => Subtype.ext (LinearMap.comp_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (LinearMap.comp_smul _ _ _) }
      have hΦ : Function.Surjective Φ := by
        intro T
        obtain ⟨ψ', hψ'1, hψ'2⟩ := hlift τ' T.1 T.2
        exact ⟨⟨ψ', hψ'1⟩, Subtype.ext hψ'2⟩
      exact Module.Finite.of_surjective Φ hΦ
    -- the centre acts on the quotient by `c`
    have hcQ : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
        UniversalEnvelopingAlgebra.lift ℂ πQ z = c z • 1 := by
      intro z
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := S.mkQ_surjective q
      have h1 : UniversalEnvelopingAlgebra.lift ℂ πQ z (S.mkQ x) =
          S.mkQ (UniversalEnvelopingAlgebra.lift ℂ πN z x) :=
        (lift_apply_of_intertwines πN πQ S.mkQ (fun X y => rfl) z x).symm
      have h2 : ((UniversalEnvelopingAlgebra.lift ℂ πN z x : N) : V) =
          UniversalEnvelopingAlgebra.lift ℂ π z (x : V) :=
        lift_apply_of_intertwines πN π N.subtype (fun X y => rfl) z x
      have h3 : UniversalEnvelopingAlgebra.lift ℂ πN z x = c z • x :=
        Subtype.ext (h2.trans (hcent i x (hNM x.2) z))
      rw [h1, h3, map_smul, LinearMap.smul_apply, Module.End.one_apply]
    -- the quotient is one of the `U j`; lift its `K`-type to `N`
    obtain ⟨j, e, he1, -⟩ := hiso (N ⧸ S) κQ πQ hgkQ hirr hadmQ hcQ
    let ψ : (Fin (d j) → ℂ) →ₗ[ℂ] N ⧸ S := e.symm.toLinearMap ∘ₗ f j
    have hψ : ∀ k x, ψ (τ j k *ᵥ x) = κQ k (ψ x) := by
      intro k x
      apply e.injective
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        he1, hfτ]
    obtain ⟨ψ', hψ'1, hψ'2⟩ := hlift (τ j) ψ hψ
    refine ⟨j, N.subtype ∘ₗ ψ', ⟨fun x => hNW (ψ' x).2,
      fun k x => congrArg Subtype.val (hψ'1 k x)⟩, ?_, fun x => hNM (ψ' x).2⟩
    intro h0
    apply hf0 j
    have hψ0 : ψ' = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun g : (Fin (d j) → ℂ) →ₗ[ℂ] V => g x) h0
    have hψz : ψ = 0 := by
      rw [← hψ'2, hψ0, LinearMap.comp_zero]
    apply LinearMap.ext
    intro x
    have := congrArg (fun g : (Fin (d j) → ℂ) →ₗ[ℂ] N ⧸ S => e (g x)) hψz
    simpa [ψ] using this
  -- pigeonhole: infinitely many members would give infinitely many independent intertwiners
  choose jf hjf using hclaim
  by_contra hfin
  have : Infinite ι := not_finite_iff_infinite.mp hfin
  obtain ⟨j₀, hj₀⟩ := Finite.exists_infinite_fiber jf
  have hT : ∀ i : jf ⁻¹' {j₀}, ∃ T : (Fin (d j₀) → ℂ) →ₗ[ℂ] V,
      T ∈ PlaceComponent.intertwiners ρ W (d j₀) (τ j₀) ∧ T ≠ 0 ∧ ∀ x, T x ∈ M i := by
    rintro ⟨i, hi⟩
    have h := hjf i
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hi
    rw [hi] at h
    exact h
  choose T hTmem hT0 hTM using hT
  have hfd : FiniteDimensional ℂ (PlaceComponent.intertwiners ρ W (d j₀) (τ j₀)) :=
    hadm _ _ (hτc j₀)
  have hind' : iSupIndep (fun i : jf ⁻¹' {j₀} => M i) := hind.comp Subtype.val_injective
  have hli : LinearIndependent ℂ (fun i : jf ⁻¹' {j₀} =>
      (⟨T i, hTmem i⟩ : PlaceComponent.intertwiners ρ W (d j₀) (τ j₀))) := by
    rw [linearIndependent_iff']
    intro t g hsum i hi
    by_contra hgi
    obtain ⟨x, hx⟩ : ∃ x, T i x ≠ 0 := by
      by_contra h
      push Not at h
      exact hT0 i (LinearMap.ext h)
    have hsumx : ∑ i' ∈ t, g i' • T i' x = 0 := by
      have := congrArg (fun U : PlaceComponent.intertwiners ρ W (d j₀) (τ j₀) =>
        (U : (Fin (d j₀) → ℂ) →ₗ[ℂ] V) x) hsum
      simpa using this
    have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind' t
      (fun i' => g i' • T i' x) (fun i' _ => (M i').smul_mem _ (hTM i' x)) hsumx i hi
    rcases smul_eq_zero.mp h0 with h | h
    · exact hgi h
    · exact hx h
  exact absurd hli.finite (not_finite_iff_infinite.mpr hj₀)

end Main

end Langlands.Archimedean
