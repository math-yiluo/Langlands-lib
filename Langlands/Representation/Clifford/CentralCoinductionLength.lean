import Langlands.Representation.Clifford.CentralCoinduction
import Langlands.Representation.Clifford.CoatomQuotient
import Langlands.Representation.Clifford.FiniteIndexTransfer
import Langlands.Representation.Clifford.FiniteIndexTwist
import Langlands.Representation.Clifford.RestrictionEndomorphismBound

/-! # The length of a central coinduction

Let `Q` be a normal subgroup of finite index of `H`, `φ : Q → L` a homomorphism, `Z` a central
subgroup of `L` with a character `ω`, and `ρ` an irreducible representation of `H` whose
restriction to `Q` is compatible with `φ` and `ω`. Assume there is a lift of conjugation as in
`exists_piRepresentation_equiv_comp_of_descent`, `K = Z ⊔ φ(Q)` has finite index and contains every
commutator, and `End_Q(ρ|_Q)` is finite-dimensional. If every irreducible representation of `L`
on which `Z` acts through `ω` is isomorphic to its twists by the characters trivial on `K`, then
the central coinduction of `ρ|_Q` has finite length `k` with `k² = [L : K] · dim End_Q(ρ|_Q)`.

* `finrank_intertwiningMap_self_of_isIrreducible`: Schur's lemma for irreducible
  representations with finite-dimensional endomorphism algebra.
* `centralExtensionIntertwining`, `restrictionIntertwiningEquiv`: intertwiners into pullbacks
  of representations of `L` on which `Z` acts through `ω`.
* `finrank_comp_intertwiningMap_self` computes the dimension of the endomorphism space of such
  a pullback as `[L : K]` when the endomorphism space is finite-dimensional and the irreducible
  representation of `L` is isomorphic to its twists by characters trivial on `K`.
* `exists_isCoatom_centralCoind`: the central coinduction of `ρ|_Q` has a maximal proper
  subrepresentation.
* `exists_intertwining_of_comp_ne_zero` constructs a nonzero intertwiner from an irreducible
  `σ` to a twist-invariant `τ` when both have central character `ω` on `Z` and their pullbacks
  along `φ` receive nonzero intertwiners from `ρ|_Q`.
* `exists_repLength_centralCoind_eq`: the length statement.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uH uL uQ uV uW uX

section Schur

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Schur's lemma.** An irreducible complex representation whose endomorphisms form a
finite-dimensional space has only scalar endomorphisms. -/
theorem finrank_intertwiningMap_self_of_isIrreducible {ρ : Representation ℂ G V}
    (hρ : ρ.IsIrreducible) [FiniteDimensional ℂ (ρ.IntertwiningMap ρ)] :
    Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1 := by
  have : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  let e := IntertwiningMap.equivAlgEnd (ρ := ρ)
  have : Module.Finite ℂ (Module.End (MonoidAlgebra ℂ G) ρ.asModule) :=
    Module.Finite.equiv e.toLinearEquiv
  have hb : Function.Bijective (algebraMap ℂ (Module.End (MonoidAlgebra ℂ G) ρ.asModule)) := by
    classical exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)
  rw [e.toLinearEquiv.finrank_eq,
    ← (LinearEquiv.ofBijective (Algebra.linearMap ℂ _) hb).finrank_eq]
  exact Module.finrank_self ℂ

end Schur

section Restriction

variable {L : Type uL} [Group L] (Z : Subgroup L) {Q : Type uQ} [Group Q] (φ : Q →* L)
  (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {X : Type uX} [AddCommGroup X] [Module ℂ X] {Y : Type uW} [AddCommGroup Y] [Module ℂ Y]

/-- An intertwiner from a compatible representation of `Q` to the pullback of a representation
`τ` of `L` on which `Z` acts through `ω` intertwines the extension to `Z ⊔ φ(Q)` with the
restriction of `τ`. -/
def centralExtensionIntertwining {ρ : Representation ℂ Q V}
    (h : CentralDescentCompatible Z φ ω ρ) (τ : Representation ℂ L X)
    (hτ : ∀ (z : Z) (x : X), τ z x = (ω z : ℂ) • x) (T : ρ.IntertwiningMap (τ.comp φ)) :
    (centralExtension Z φ hZ ω ρ h).IntertwiningMap (τ.comp (Z ⊔ φ.range).subtype) where
  toLinearMap := T.toLinearMap
  isIntertwining' k := by
    obtain ⟨z, q, rfl⟩ := exists_eq_commutingProductHom Z φ hZ k
    refine LinearMap.ext fun v => ?_
    change T (centralExtension Z φ hZ ω ρ h _ v) = τ ((z : L) * φ q) (T v)
    rw [centralExtension_mk, map_smul, IntertwiningMap.isIntertwining, map_mul,
      Module.End.mul_apply, hτ]
    rfl

/-- For representations of `L` on which `Z` acts through `ω`, the intertwiners of the pullbacks
along `φ` are the intertwiners of the restrictions to `Z ⊔ φ(Q)`. -/
def restrictionIntertwiningEquiv (τ : Representation ℂ L X) (σ : Representation ℂ L Y)
    (hτ : ∀ (z : Z) (x : X), τ z x = (ω z : ℂ) • x)
    (hσ : ∀ (z : Z) (y : Y), σ z y = (ω z : ℂ) • y) :
    IntertwiningMap (τ.comp φ) (σ.comp φ) ≃ₗ[ℂ]
      IntertwiningMap (τ.comp (Z ⊔ φ.range).subtype) (σ.comp (Z ⊔ φ.range).subtype) where
  toFun T :=
    { toLinearMap := T.toLinearMap
      isIntertwining' := fun k => by
        obtain ⟨z, q, rfl⟩ := exists_eq_commutingProductHom Z φ hZ k
        refine LinearMap.ext fun x => ?_
        change T (τ ((z : L) * φ q) x) = σ ((z : L) * φ q) (T x)
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hτ, hσ, map_smul]
        congr 1
        exact IntertwiningMap.isIntertwining _ _ T q x }
  invFun T :=
    { toLinearMap := T.toLinearMap
      isIntertwining' := fun q => LinearMap.ext fun x =>
        IntertwiningMap.isIntertwining _ _ T
          (⟨φ q, (le_sup_right : φ.range ≤ Z ⊔ φ.range) ⟨q, rfl⟩⟩ : ↥(Z ⊔ φ.range)) x }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

include hZ in
/-- Let `Z ⊔ φ(Q)` be normal of finite index in `L` and contain every commutator, and let `τ` be
an irreducible representation of `L` on which `Z` acts through `ω`, isomorphic to its twists by
the characters trivial on `Z ⊔ φ(Q)`. If the endomorphisms of the pullback of `τ` along `φ` form
a finite-dimensional space, its dimension is `[L : Z ⊔ φ(Q)]`. -/
theorem finrank_comp_intertwiningMap_self [(Z ⊔ φ.range).Normal] [(Z ⊔ φ.range).FiniteIndex]
    (hcomm : ∀ x y : L, x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ φ.range) (τ : Representation ℂ L X)
    (hτ : τ.IsIrreducible) (hτω : ∀ (z : Z) (x : X), τ z x = (ω z : ℂ) • x)
    (hτtw : ∀ χ : L →* ℂˣ, Z ⊔ φ.range ≤ χ.ker → Nonempty (τ.Equiv (Langlands.twist χ τ)))
    [FiniteDimensional ℂ (IntertwiningMap (τ.comp φ) (τ.comp φ))] :
    Module.finrank ℂ (IntertwiningMap (τ.comp φ) (τ.comp φ)) = (Z ⊔ φ.range).index := by
  let e := restrictionIntertwiningEquiv Z φ hZ ω τ τ hτω hτω
  have : FiniteDimensional ℂ
      (IntertwiningMap (τ.comp (Z ⊔ φ.range).subtype) (τ.comp (Z ⊔ φ.range).subtype)) :=
    LinearEquiv.finiteDimensional e
  let ι : τ.IntertwiningMap τ →ₗ[ℂ]
      IntertwiningMap (τ.comp (Z ⊔ φ.range).subtype) (τ.comp (Z ⊔ φ.range).subtype) :=
    { toFun := fun F =>
        { toLinearMap := F.toLinearMap
          isIntertwining' := fun k => F.isIntertwining' k }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun F F' hFF =>
    IntertwiningMap.ext (by have h := congrArg IntertwiningMap.toLinearMap hFF; exact h)
  have : FiniteDimensional ℂ (τ.IntertwiningMap τ) := Module.Finite.of_injective ι hι
  have hZK : Z ⊔ (Z ⊔ φ.range) = Z ⊔ φ.range := sup_eq_right.mpr le_sup_left
  have : (Z ⊔ (Z ⊔ φ.range)).Normal := by rw [hZK]; infer_instance
  have : (Z ⊔ (Z ⊔ φ.range)).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have h1 := finrank_restriction_intertwiningMap (Z ⊔ φ.range) τ τ Z hcomm ω hτω hτω
    (fun χ hχ => hτtw χ (hZK ▸ hχ))
  rw [e.finrank_eq, h1, finrank_intertwiningMap_self_of_isIrreducible hτ, mul_one, hZK]

end Restriction

section Descent

variable {H : Type uH} [Group H] {Q : Subgroup H} [Q.Normal] {L : Type uL} [Group L]
  (Z : Subgroup L) (φ : Q →* L) (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
  (lift : H → L)
  (hlift : ∀ (w : H) (q : Q), lift w * φ q * (lift w)⁻¹ =
    φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩)
  (hgen : ∀ l : L, ∃ w : H, (lift w)⁻¹ * l ∈ Z)

include hlift hgen in
/-- The central coinduction of the restriction of an irreducible representation is finitely
generated and nonzero, so it has a maximal proper subrepresentation. -/
theorem exists_isCoatom_centralCoind [Q.FiniteIndex] [(Z ⊔ φ.range).FiniteIndex]
    (hρ : ρ.IsIrreducible) (h : CentralDescentCompatible Z φ ω (ρ.comp Q.subtype)) :
    ∃ M : Subrepresentation (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h), IsCoatom M := by
  have := sup_range_normal Z φ hZ lift hlift hgen
  have hfg := FiniteIndexRestriction.finite_asModule ρ Q hρ
  have hDfin : Module.Finite (MonoidAlgebra ℂ φ.range) (rangeDescent φ ρ h.ker_le).asModule :=
    finite_asModule_of_comp φ.rangeRestrict _ (by rw [rangeDescent_comp]; exact hfg)
  have hUfin : Module.Finite (MonoidAlgebra ℂ ↥(Z ⊔ φ.range))
      (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h).asModule :=
    finite_asModule_of_comp (Subgroup.inclusion le_sup_right)
      (rangeExtension Z φ ρ hZ ω h.ker_le h.compat)
      ((congrArg (fun R : Representation ℂ ↥φ.range V =>
        Module.Finite (MonoidAlgebra ℂ ↥φ.range) R.asModule)
        (rangeExtension_comp_inclusion Z φ ρ hZ ω h.ker_le h.compat)).mpr hDfin)
  let hconj : ∀ x : L, (conjugateRepresentation (Z ⊔ φ.range)
      (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h) x).Equiv
      (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h) := fun x =>
    (nonempty_equiv_conjugate_rangeExtension Z φ ρ hZ ω lift hlift hgen h.ker_le h.compat x).some
  let e₁ := coindRestrictionEquivPi (Z ⊔ φ.range)
    (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h) hconj
  have hΘK : Module.Finite (MonoidAlgebra ℂ ↥(Z ⊔ φ.range))
      (Representation.asModule
        ((centralCoind Z φ hZ ω (ρ.comp Q.subtype) h).comp (Z ⊔ φ.range).subtype)) := by
    have := finite_asModule_piRepresentation (G := ↥(Z ⊔ φ.range))
      (ρ := fun _ : Fin (Z ⊔ φ.range).index => centralExtension Z φ hZ ω (ρ.comp Q.subtype) h)
      fun _ => hUfin
    exact Module.Finite.equiv (Langlands.Induction.asModuleLinearEquiv e₁).symm
  have : Module.Finite (MonoidAlgebra ℂ L)
      (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h).asModule :=
    finite_asModule_of_comp_subtype (Z ⊔ φ.range) _ hΘK
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero ρ hρ
  have : Nontrivial (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h).asModule :=
    ⟨⟨(extendByZero (Z ⊔ φ.range) (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h) v :
      (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h).asModule), 0, fun h0 =>
      hv (extendByZero_injective (h0.trans (map_zero (extendByZero (Z ⊔ φ.range)
        (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h))).symm))⟩⟩
  obtain hbot | ⟨m, hm, -⟩ :=
    IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule (MonoidAlgebra ℂ L)
      (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h).asModule)
  · exact absurd hbot bot_ne_top
  · exact ⟨Subrepresentation.subrepresentationSubmoduleOrderIso.symm m,
      (Subrepresentation.subrepresentationSubmoduleOrderIso.symm.isCoatom_iff m).mpr hm⟩

include hZ hlift hgen in
/-- **Uniqueness up to twist.** Let `τ` and `σ` be representations of `L` on which `Z` acts
through `ω`, with `σ` irreducible. Suppose each pullback `τ ∘ φ` and `σ ∘ φ` receives a nonzero
intertwiner from the restriction of the irreducible representation `ρ` to `Q`.
If `Z ⊔ φ(Q)` contains every
commutator and `τ` is isomorphic to its twists by the characters trivial on `Z ⊔ φ(Q)`, there is
a nonzero intertwiner from `σ` to `τ`. -/
theorem exists_intertwining_of_comp_ne_zero [Q.FiniteIndex] [(Z ⊔ φ.range).FiniteIndex]
    (hρ : ρ.IsIrreducible) (h : CentralDescentCompatible Z φ ω (ρ.comp Q.subtype))
    (hcomm : ∀ x y : L, x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ φ.range)
    {X : Type uX} [AddCommGroup X] [Module ℂ X] {Y : Type uW} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ L X) (hτω : ∀ (z : Z) (x : X), τ z x = (ω z : ℂ) • x)
    (hτtw : ∀ χ : L →* ℂˣ, Z ⊔ φ.range ≤ χ.ker → Nonempty (τ.Equiv (Langlands.twist χ τ)))
    (σ : Representation ℂ L Y) (hσ : σ.IsIrreducible)
    (hσω : ∀ (z : Z) (y : Y), σ z y = (ω z : ℂ) • y)
    (T : IntertwiningMap (ρ.comp Q.subtype) (τ.comp φ)) (hT : T ≠ 0)
    (T' : IntertwiningMap (ρ.comp Q.subtype) (σ.comp φ)) (hT' : T' ≠ 0) :
    ∃ F : σ.IntertwiningMap τ, F ≠ 0 := by
  have := sup_range_normal Z φ hZ lift hlift hgen
  let f := centralExtensionIntertwining Z φ hZ ω h τ hτω T
  let f' := centralExtensionIntertwining Z φ hZ ω h σ hσω T'
  have hf : f ≠ 0 := fun h0 => hT (IntertwiningMap.ext
    (by have h1 := congrArg IntertwiningMap.toLinearMap h0; exact h1))
  have hf' : f' ≠ 0 := fun h0 => hT' (IntertwiningMap.ext
    (by have h1 := congrArg IntertwiningMap.toLinearMap h0; exact h1))
  have hΓ₀ : ∀ x : Q, ∃ k : ↥(Z ⊔ φ.range),
      ρ x = centralExtension Z φ hZ ω (ρ.comp Q.subtype) h k := fun x =>
    ⟨Subgroup.inclusion le_sup_right (φ.rangeRestrict x),
      (rangeExtension_range Z φ ρ hZ ω h.ker_le h.compat x).symm⟩
  have hg : ∀ (w : H) (k k' : ↥(Z ⊔ φ.range)), (k' : L) = lift w * k * (lift w)⁻¹ →
      ρ w * centralExtension Z φ hZ ω (ρ.comp Q.subtype) h k =
        centralExtension Z φ hZ ω (ρ.comp Q.subtype) h k' * ρ w := by
    intro w k k' hk'
    obtain ⟨z, q, rfl⟩ := exists_eq_commutingProductHom Z φ hZ k
    have hk'' : k' = KazhdanPatterson.commutingProductHom Z φ.range
        (le_centralizer_range_of_le_center Z φ hZ)
        (z, φ.rangeRestrict ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩) := by
      apply Subtype.ext
      rw [hk']
      change lift w * ((z : L) * φ q) * (lift w)⁻¹ =
        (z : L) * φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩
      have hc : lift w * (z : L) = (z : L) * lift w :=
        Subgroup.mem_center_iff.mp (hZ z.property) (lift w)
      rw [← hlift w q]
      calc lift w * ((z : L) * φ q) * (lift w)⁻¹ = lift w * (z : L) * φ q * (lift w)⁻¹ := by
            group
        _ = (z : L) * lift w * φ q * (lift w)⁻¹ := by rw [hc]
        _ = (z : L) * (lift w * φ q * (lift w)⁻¹) := by group
    subst hk''
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, centralExtension_mk, centralExtension_mk,
      map_smul]
    congr 1
    change ρ w (ρ q v) = ρ (w * q * w⁻¹) (ρ w v)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel_right]
  obtain ⟨P, hP⟩ := exists_intertwining_comp_subtype (Z ⊔ φ.range) Q ρ hρ
    (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h) hΓ₀ lift hg σ hσ τ f' hf' f hf
  obtain ⟨χ, hχ, t, ht⟩ := exists_twist_intertwining_of_finiteIndex (Z ⊔ φ.range) σ τ hcomm P hP
  obtain ⟨E⟩ := hτtw χ hχ
  refine ⟨E.symm.toIntertwiningMap.comp t, fun h0 => ht ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  have h1 := congrArg (fun T : σ.IntertwiningMap τ => E (T w)) h0
  change E (E.symm (t w)) = E 0 at h1
  rw [Representation.Equiv.apply_symm_apply, map_zero] at h1
  exact h1

include hlift hgen in
/-- **Length of the central coinduction.** Let `ρ` be an irreducible representation of `H`
whose restriction to the normal subgroup `Q` of finite index is compatible with `φ` and `ω`,
whose endomorphisms on `Q` form a finite-dimensional space, and let `Z ⊔ φ(Q)` have finite index
in `L` and contain every commutator. If every irreducible representation of `L` on which `Z`
acts through `ω` is isomorphic to its twists by the characters trivial on `Z ⊔ φ(Q)`, the
central coinduction of the restriction of `ρ` to `Q` has finite length `k` with
`k² = [L : Z ⊔ φ(Q)] · dim End_Q(ρ|_Q)`. -/
theorem exists_repLength_centralCoind_eq [Q.FiniteIndex] [(Z ⊔ φ.range).FiniteIndex]
    (hρ : ρ.IsIrreducible) (h : CentralDescentCompatible Z φ ω (ρ.comp Q.subtype))
    (hcomm : ∀ x y : L, x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ φ.range)
    (htw : ∀ (Y : Type (max uL uV)) [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ L Y),
      σ.IsIrreducible → (∀ (z : Z) (y : Y), σ z y = (ω z : ℂ) • y) →
      ∀ χ : L →* ℂˣ, Z ⊔ φ.range ≤ χ.ker → Nonempty (σ.Equiv (Langlands.twist χ σ)))
    [FiniteDimensional ℂ (IntertwiningMap (ρ.comp Q.subtype) (ρ.comp Q.subtype))] :
    ∃ k : ℕ, repLength (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h) = k ∧
      k * k = (Z ⊔ φ.range).index *
        Module.finrank ℂ (IntertwiningMap (ρ.comp Q.subtype) (ρ.comp Q.subtype)) := by
  have := sup_range_normal Z φ hZ lift hlift hgen
  obtain ⟨M, hM⟩ := exists_isCoatom_centralCoind Z φ hZ ω ρ lift hlift hgen hρ h
  have hWirr := isIrreducible_quotient_of_isCoatom M hM
  let F := quotientIntertwining M
  have hF : F ≠ 0 := by
    intro h0
    apply hM.1
    apply Subrepresentation.ext
    show M.toSubmodule = ⊤
    refine Submodule.eq_top_iff'.mpr fun f => ?_
    have h1 : F f = 0 := by rw [h0]; rfl
    exact (Submodule.Quotient.mk_eq_zero M.toSubmodule).mp h1
  have hUω : ∀ (z : Z) (v : V), centralExtension Z φ hZ ω (ρ.comp Q.subtype) h
      ⟨z, (le_sup_left : Z ≤ Z ⊔ φ.range) z.property⟩ v = (ω z : ℂ) • v :=
    fun z v => KazhdanPatterson.centralCharacterExtension_inclusion_left _ _ _ _ _ _ z v
  have hWω : ∀ (z : Z) (w : _), M.quotient z w = (ω z : ℂ) • w := by
    intro z w
    obtain ⟨f, rfl⟩ := quotientIntertwining_surjective M w
    change M.quotient z (F f) = (ω z : ℂ) • F f
    rw [← IntertwiningMap.isIntertwining _ _ F]
    erw [coind_apply_of_central (Z ⊔ φ.range) (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h)
      Z hZ le_sup_left ω hUω z f]
    exact map_smul F _ f
  obtain ⟨v₀, hv₀⟩ := exists_apply_extendByZero_ne_zero hF
  let T₀ : IntertwiningMap (ρ.comp Q.subtype) (M.quotient.comp φ) :=
    { toLinearMap := F.toLinearMap ∘ₗ
        extendByZero (Z ⊔ φ.range) (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h)
      isIntertwining' := fun q => LinearMap.ext fun v => by
        have h1 : ρ (q : H) = centralExtension Z φ hZ ω (ρ.comp Q.subtype) h
            (Subgroup.inclusion le_sup_right (φ.rangeRestrict q)) :=
          (rangeExtension_range Z φ ρ hZ ω h.ker_le h.compat q).symm
        change F (extendByZero (Z ⊔ φ.range) (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h)
          (ρ (q : H) v)) = M.quotient (φ q) (F (extendByZero (Z ⊔ φ.range)
            (centralExtension Z φ hZ ω (ρ.comp Q.subtype) h) v))
        rw [h1, ← coind_extendByZero]
        exact IntertwiningMap.isIntertwining _ _ F _ _ }
  have hT₀ : T₀ ≠ 0 := fun h0 => hv₀ (by
    have h1 : T₀ v₀ = 0 := by rw [h0]; rfl
    exact h1)
  have hY : ∀ (Y : Type (max uL uV)) [AddCommGroup Y] [Module ℂ Y] (ρY : Representation ℂ L Y),
      ρY.IsIrreducible → (∀ (z : Z) (y : Y), ρY z y = (ω z : ℂ) • y) →
      ∀ T : IntertwiningMap (ρ.comp Q.subtype) (ρY.comp φ), T ≠ 0 →
        ∃ F : IntertwiningMap ρY M.quotient, F ≠ 0 :=
    fun Y _ _ ρY hρY hρYω T hT =>
      exists_intertwining_of_comp_ne_zero Z φ hZ ω ρ lift hlift hgen hρ h hcomm M.quotient hWω
        (htw _ M.quotient hWirr hWω) ρY hρY hρYω T₀ hT₀ T hT
  obtain ⟨k, ⟨e⟩⟩ := exists_piRepresentation_equiv_comp_of_descent Z φ ρ hZ ω lift hlift hgen
    h.ker_le h.compat (FiniteIndexRestriction.isSemisimpleRepresentation_comp ρ Q hρ)
    (FiniteIndexRestriction.finite_asModule ρ Q hρ) M.quotient hWirr hY
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero ρ hρ
  have hc : 0 < (Z ⊔ φ.range).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · exfalso
      subst hk0
      have h1 : e.symm (fun _ => v) = 0 := funext fun i => i.elim0
      have h2 := e.apply_symm_apply (fun _ => v)
      rw [h1, map_zero] at h2
      exact hv (congrFun h2 ⟨0, hc⟩).symm
    · exact hk0
  obtain ⟨hfd, hdim⟩ := finiteDimensional_finrank_end_of_piEquiv hk e
  have hWfin := finrank_comp_intertwiningMap_self Z φ hZ ω hcomm M.quotient hWirr hWω
    (htw _ M.quotient hWirr hWω)
  have hkk : k * k = (Z ⊔ φ.range).index *
      Module.finrank ℂ (IntertwiningMap (ρ.comp Q.subtype) (ρ.comp Q.subtype)) := by
    rw [hWfin] at hdim
    apply Nat.eq_of_mul_eq_mul_left hc
    calc (Z ⊔ φ.range).index * (k * k) = k * k * (Z ⊔ φ.range).index := by ring
      _ = _ := hdim
      _ = _ := by ring
  refine ⟨k, ?_, hkk⟩
  have hWc := centralDescentCompatible_comp Z φ ω M.quotient hWω
  have hP1 : ∀ _ : Fin k, CentralDescentCompatible Z φ ω (M.quotient.comp φ) := fun _ => hWc
  have hP2 : ∀ _ : Fin (Z ⊔ φ.range).index, CentralDescentCompatible Z φ ω (ρ.comp Q.subtype) :=
    fun _ => h
  have hl := repLength_congr (centralCoindEquiv Z φ hZ ω (CentralDescentCompatible.pi _ hP1)
    (CentralDescentCompatible.pi _ hP2) e)
  rw [repLength_congr (centralCoindPiEquiv Z φ hZ ω _ hP1),
    repLength_congr (centralCoindPiEquiv Z φ hZ ω _ hP2)] at hl
  have hl1 : repLength (piRepresentation fun i : Fin k =>
      centralCoind Z φ hZ ω (M.quotient.comp φ) (hP1 i)) =
      k * repLength (centralCoind Z φ hZ ω (M.quotient.comp φ) hWc) :=
    repLength_piRepresentation_const k (centralCoind Z φ hZ ω (M.quotient.comp φ) hWc)
  have hl2 : repLength (piRepresentation fun i : Fin (Z ⊔ φ.range).index =>
      centralCoind Z φ hZ ω (ρ.comp Q.subtype) (hP2 i)) =
      (Z ⊔ φ.range).index * repLength (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h) :=
    repLength_piRepresentation_const _ (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h)
  rw [hl1, hl2] at hl
  obtain ⟨e3⟩ := nonempty_centralCoind_comp_equiv_pi Z φ hZ ω M.quotient hWω hcomm
    (htw _ M.quotient hWirr hWω) hWc
  rw [repLength_congr e3, repLength_piRepresentation_const, repLength_eq_one_iff.mpr hWirr,
    mul_one] at hl
  have hc' : ((Z ⊔ φ.range).index : ℕ∞) ≠ 0 := by exact_mod_cast hc.ne'
  by_cases htop : repLength (centralCoind Z φ hZ ω (ρ.comp Q.subtype) h) = ⊤
  · rw [htop, ENat.mul_top hc', ← Nat.cast_mul] at hl
    exact absurd hl (ENat.natCast_ne_top _)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hm] at hl ⊢
    have hl' : k * (Z ⊔ φ.range).index = (Z ⊔ φ.range).index * m := by exact_mod_cast hl
    have hmk : m = k := Nat.eq_of_mul_eq_mul_left hc (hl'.symm.trans (Nat.mul_comm _ _))
    rw [hmk]

end Descent

end Langlands.Clifford
