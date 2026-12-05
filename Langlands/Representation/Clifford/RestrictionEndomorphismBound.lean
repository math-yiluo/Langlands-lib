import Langlands.Representation.Clifford.RestrictionHomCount
import Langlands.Representation.Clifford.CoinductionIsotypic
import Langlands.Representation.Twist.SubquotientProof
import Mathlib.RepresentationTheory.Irreducible

/-!
# Decomposition of intertwiners of restrictions and endomorphisms of powers

Let `N` be a normal subgroup of `G` containing every commutator and `Z` a subgroup with `Z ⊔ N`
normal of finite index, acting by the same scalars on two complex representations `ρ` and `σ`
of `G`. The conjugation action of `G` on the intertwiners between the restrictions of `ρ` and
`σ` to `N` decomposes them into the product, over the characters `χ` of `G ⧸ (Z ⊔ N)`, of the
spaces of intertwiners from `ρ` to the twist of `σ` by `χ⁻¹`. In particular, if every such space
has dimension at most one, the intertwiners of the restrictions have dimension at most
`[G : Z ⊔ N]`; by Schur's lemma this holds for the endomorphisms of an irreducible `ρ` with
scalar endomorphisms.

Intertwiners are unchanged by pullback along a surjective homomorphism, and restriction to a
subgroup is injective on intertwiners.

Intertwiners between finite products of representations are matrices of intertwiners between
the factors. Hence an equivalence `ρ^k ≅ σ^c` between finite powers gives
`k² · dim End(ρ) = c² · dim End(σ)`.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uV uW

section Decomposition

variable {G : Type uG} [Group G] (N : Subgroup G) [N.Normal]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
variable (Z : Subgroup G) [(Z ⊔ N).Normal]

/-- The character of `G` obtained by composing a character of `G ⧸ (Z ⊔ N)` with the quotient
map. -/
def supQuotientLift (χ : G ⧸ (Z ⊔ N) →* ℂˣ) : G →* ℂˣ :=
  χ.comp (QuotientGroup.mk' (Z ⊔ N))

omit [N.Normal] in
theorem le_ker_supQuotientLift (χ : G ⧸ (Z ⊔ N) →* ℂˣ) :
    Z ⊔ N ≤ (supQuotientLift N Z χ).ker := fun g hg => by
  change χ (QuotientGroup.mk g) = 1
  rw [(QuotientGroup.eq_one_iff g).mpr hg, map_one]

omit [N.Normal] in
theorem le_ker_supQuotientLift_inv (χ : G ⧸ (Z ⊔ N) →* ℂˣ) :
    Z ⊔ N ≤ (supQuotientLift N Z χ)⁻¹.ker := fun g hg => by
  change (supQuotientLift N Z χ g)⁻¹ = 1
  rw [le_ker_supQuotientLift N Z χ hg, inv_one]

variable [(Z ⊔ N).FiniteIndex] (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N)

include hcomm in
/-- **Decomposition of the intertwiners of the restrictions.** If `Z` acts by the same scalars
on `ρ` and `σ`, the intertwiners between the restrictions of `ρ` and `σ` to `N` are the product,
over the characters `χ` of `G ⧸ (Z ⊔ N)`, of the intertwiners from `ρ` to the twist of `σ` by
`χ⁻¹`. The component of an intertwiner `T` at `χ` is the projection of `T` onto the
`χ`-eigenspace of the conjugation action. -/
def restrictionIntertwiningMapEquivPi (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w) :
    IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype) ≃ₗ[ℂ]
      ((χ : G ⧸ (Z ⊔ N) →* ℂˣ) →
        ρ.IntertwiningMap (Langlands.twist (supQuotientLift N Z χ)⁻¹ σ)) := by
  classical
  let K := Z ⊔ N
  let : CommGroup (G ⧸ K) := supQuotientCommGroup N Z hcomm
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : Fintype (G ⧸ K →* ℂˣ) := @Fintype.ofFinite _ finite_characters
  have := isTrivial_restrictedConjugation N ρ σ Z ω hω hω'
  let π : Representation ℂ (G ⧸ K) _ := Representation.ofQuotient (restrictedConjugation N ρ σ) K
  let eχ : ∀ χ : G ⧸ K →* ℂˣ, characterEigenspace π χ ≃ₗ[ℂ]
      ρ.IntertwiningMap (Langlands.twist (supQuotientLift N Z χ)⁻¹ σ) := fun χ =>
    let hχ : N ≤ (supQuotientLift N Z χ).ker := le_trans le_sup_right (le_ker_supQuotientLift N Z χ)
    let e0 : characterEigenspace π χ ≃
        ρ.IntertwiningMap (Langlands.twist (supQuotientLift N Z χ)⁻¹ σ) :=
      { toFun := fun T => eigenIntertwiningEquiv N ρ σ (supQuotientLift N Z χ) hχ
          ⟨T.1, fun g => T.2 (QuotientGroup.mk g)⟩
        invFun := fun S => ⟨((eigenIntertwiningEquiv N ρ σ (supQuotientLift N Z χ) hχ).symm S).1,
          fun q => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
            exact ((eigenIntertwiningEquiv N ρ σ (supQuotientLift N Z χ) hχ).symm S).2 g⟩
        left_inv := fun T => rfl
        right_inv := fun S => rfl }
    { e0 with
      map_add' := fun T T' => rfl
      map_smul' := fun c T => rfl }
  exact (characterDecomposition π).trans (LinearEquiv.piCongrRight eχ)

include hcomm in
/-- **Dimension bound for intertwiners of restrictions.** If `Z` acts by the same scalars on
`ρ` and `σ`, and for every character `χ` of `G` trivial on `Z ⊔ N` the intertwiners from `ρ` to
the twist of `σ` by `χ` form a space of dimension at most one, then the intertwiners between the
restrictions to `N` form a finite-dimensional space of dimension at most `[G : Z ⊔ N]`. -/
theorem finiteDimensional_finrank_restriction_le (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w)
    (h1 : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker →
      FiniteDimensional ℂ (ρ.IntertwiningMap (Langlands.twist χ σ)) ∧
        Module.finrank ℂ (ρ.IntertwiningMap (Langlands.twist χ σ)) ≤ 1) :
    FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) ∧
      Module.finrank ℂ (IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) ≤
        (Z ⊔ N).index := by
  classical
  let K := Z ⊔ N
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : CommGroup (G ⧸ K) := supQuotientCommGroup N Z hcomm
  let : Fintype (G ⧸ K →* ℂˣ) := @Fintype.ofFinite _ finite_characters
  let e := restrictionIntertwiningMapEquivPi N ρ σ Z hcomm ω hω hω'
  have hfd : ∀ χ : G ⧸ K →* ℂˣ,
      FiniteDimensional ℂ (ρ.IntertwiningMap (Langlands.twist (supQuotientLift N Z χ)⁻¹ σ)) :=
    fun χ => (h1 _ (le_ker_supQuotientLift_inv N Z χ)).1
  have : FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) :=
    LinearEquiv.finiteDimensional e.symm
  refine ⟨this, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  calc ∑ χ : G ⧸ K →* ℂˣ,
        Module.finrank ℂ (ρ.IntertwiningMap (Langlands.twist (supQuotientLift N Z χ)⁻¹ σ))
      ≤ ∑ _χ : G ⧸ K →* ℂˣ, 1 :=
        Finset.sum_le_sum fun χ _ => (h1 _ (le_ker_supQuotientLift_inv N Z χ)).2
    _ = K.index := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_eq_nat_card,
          card_characters_eq]
        rfl

end Decomposition

section Schur

variable {G : Type uG} [Group G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- **Schur's lemma for a pair of irreducible representations.** If `ρ` and `ρ'` are irreducible
and the endomorphisms of `ρ` form a space of dimension at most one, then the intertwiners from
`ρ` to `ρ'` form a space of dimension at most one: a nonzero intertwiner is an equivalence, and
composing with its inverse identifies the intertwiners with the endomorphisms of `ρ`. -/
theorem finiteDimensional_finrank_intertwiningMap_le_one {ρ : Representation ℂ G V}
    {ρ' : Representation ℂ G W} [ρ.IsIrreducible] [ρ'.IsIrreducible]
    [FiniteDimensional ℂ (ρ.IntertwiningMap ρ)]
    (h : Module.finrank ℂ (ρ.IntertwiningMap ρ) ≤ 1) :
    FiniteDimensional ℂ (ρ.IntertwiningMap ρ') ∧
      Module.finrank ℂ (ρ.IntertwiningMap ρ') ≤ 1 := by
  by_cases hex : ∃ f : ρ.IntertwiningMap ρ', f ≠ 0
  · obtain ⟨f, hf⟩ := hex
    have hb := (IsIrreducible.bijective_or_eq_zero f).resolve_right hf
    let e : ρ.Equiv ρ' := f.ofBijective hb
    let l : ρ.IntertwiningMap ρ' ≃ₗ[ℂ] ρ.IntertwiningMap ρ :=
      intertwiningMapCongrRight ρ ρ' e.symm
    have : FiniteDimensional ℂ (ρ.IntertwiningMap ρ') := LinearEquiv.finiteDimensional l.symm
    exact ⟨this, l.finrank_eq ▸ h⟩
  · push Not at hex
    have : Subsingleton (ρ.IntertwiningMap ρ') := ⟨fun f g => (hex f).trans (hex g).symm⟩
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; exact zero_le_one⟩

end Schur

section Pullback

variable {G : Type uG} [Group G] {H : Type*} [Group H]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- **Pullback along a surjective homomorphism.** The intertwiners between two representations
of `G` are exactly the intertwiners between their pullbacks along a surjective homomorphism
`H → G`; both have the same underlying linear maps. -/
def compIntertwiningMapEquivOfSurjective (φ : H →* G) (hφ : Function.Surjective φ)
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    IntertwiningMap (ρ.comp φ) (σ.comp φ) ≃ₗ[ℂ] ρ.IntertwiningMap σ where
  toFun T := ⟨T.toLinearMap, fun g => by
    obtain ⟨h, rfl⟩ := hφ g
    exact T.isIntertwining' h⟩
  invFun S := ⟨S.toLinearMap, fun h => S.isIntertwining' (φ h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restricting an intertwiner to a subgroup, keeping the same linear map. -/
def restrictIntertwiningMap (N : Subgroup G) (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) :
    ρ.IntertwiningMap σ →ₗ[ℂ] IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype) where
  toFun T := ⟨T.toLinearMap, fun n => T.isIntertwining' n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictIntertwiningMap_injective (N : Subgroup G) (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) : Function.Injective (restrictIntertwiningMap N ρ σ) :=
  fun T T' h => by
    apply IntertwiningMap.ext
    exact congrArg (fun S : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype) =>
      S.toLinearMap) h

/-- If the intertwiners between the restrictions to a subgroup form a finite-dimensional space,
so do the intertwiners between the representations themselves. -/
theorem finiteDimensional_intertwiningMap_of_restriction (N : Subgroup G)
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype))] :
    FiniteDimensional ℂ (ρ.IntertwiningMap σ) :=
  FiniteDimensional.of_injective _ (restrictIntertwiningMap_injective N ρ σ)

end Pullback

section IrreducibleBound

variable {G : Type uG} [Group G] (N : Subgroup G) [N.Normal]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
variable (Z : Subgroup G) [(Z ⊔ N).Normal] [(Z ⊔ N).FiniteIndex]

include ρ in
/-- **Endomorphisms of the restriction of an irreducible representation.** If `ρ` is irreducible
with endomorphisms of dimension at most one, every commutator of `G` lies in `N`, and `Z` acts
on `ρ` by scalars, then the endomorphisms of the restriction of `ρ` to `N` form a
finite-dimensional space of dimension at most `[G : Z ⊔ N]`. Every twist of `ρ` by a character
is irreducible, so Schur's lemma bounds each component of the decomposition by one. -/
theorem finiteDimensional_finrank_restriction_end_le [ρ.IsIrreducible]
    [FiniteDimensional ℂ (ρ.IntertwiningMap ρ)]
    (h : Module.finrank ℂ (ρ.IntertwiningMap ρ) ≤ 1)
    (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v) :
    FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype)) ∧
      Module.finrank ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype)) ≤
        (Z ⊔ N).index :=
  finiteDimensional_finrank_restriction_le N ρ ρ Z hcomm ω hω hω fun χ _ => by
    have : (Langlands.twist χ ρ).IsIrreducible :=
      (Langlands.isIrreducible_twist_iff χ ρ).mpr inferInstance
    exact finiteDimensional_finrank_intertwiningMap_le_one h

end IrreducibleBound

section Matrices

variable {G : Type uG} [Group G]

/-- The inclusion of a factor into a product representation. -/
def piSingle {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i)) (i : ι) :
    IntertwiningMap (ρ i) (piRepresentation ρ) where
  toLinearMap := LinearMap.single ℂ V i
  isIntertwining' g := by
    ext v j
    by_cases h : j = i
    · subst h
      simp [piRepresentation_apply]
    · simp [piRepresentation_apply, Pi.single_eq_of_ne h]

/-- **Intertwiners between finite products are matrices.** The intertwiners from a finite product
of representations `ρ i` to a product of representations `σ j` correspond to the families of
intertwiners `ρ i → σ j`. -/
def piIntertwiningMapEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {W : κ → Type*} [∀ j, AddCommGroup (W j)]
    [∀ j, Module ℂ (W j)] (ρ : ∀ i, Representation ℂ G (V i))
    (σ : ∀ j, Representation ℂ G (W j)) :
    IntertwiningMap (piRepresentation ρ) (piRepresentation σ) ≃ₗ[ℂ]
      ∀ j i, IntertwiningMap (ρ i) (σ j) where
  toFun T j i := (piProj σ j).comp (T.comp (piSingle ρ i))
  map_add' T T' := by
    funext j i
    exact IntertwiningMap.ext (LinearMap.ext fun v => rfl)
  map_smul' c T := by
    funext j i
    exact IntertwiningMap.ext (LinearMap.ext fun v => rfl)
  invFun S :=
    { toLinearMap := LinearMap.pi fun j => ∑ i, (S j i).toLinearMap ∘ₗ LinearMap.proj i
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        funext j
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.pi_apply,
          piRepresentation_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.sum_apply,
          map_sum]
        change ∑ i, S j i (ρ i g (v i)) = ∑ i, σ j g (S j i (v i))
        exact Finset.sum_congr rfl fun i _ =>
          IntertwiningMap.isIntertwining _ _ (S j i) g (v i) }
  left_inv T := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    funext j
    refine (LinearMap.sum_apply _ _ _).trans ?_
    change ∑ i, T (Pi.single i (v i)) j = T v j
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  right_inv S := by
    funext j i
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    refine (LinearMap.sum_apply _ _ _).trans ?_
    change ∑ i', S j i' (Pi.single i w i') = S j i w
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- An equivalence `ρ ≅ σ` identifies the endomorphisms of `ρ` and of `σ` by conjugation. -/
def endEquivOfEquiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    ρ.IntertwiningMap ρ ≃ₗ[ℂ] σ.IntertwiningMap σ where
  toFun f := e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap)
  invFun f := e.symm.toIntertwiningMap.comp (f.comp e.toIntertwiningMap)
  map_add' f f' := IntertwiningMap.ext (LinearMap.ext fun v => map_add e _ _)
  map_smul' c f := IntertwiningMap.ext (LinearMap.ext fun v => map_smul e c _)
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun v => by
    change e.symm (e (f (e.symm (e v)))) = f v
    rw [Representation.Equiv.symm_apply_apply, Representation.Equiv.symm_apply_apply])
  right_inv f := IntertwiningMap.ext (LinearMap.ext fun v => by
    change e (e.symm (f (e (e.symm v)))) = f v
    rw [Representation.Equiv.apply_symm_apply, Representation.Equiv.apply_symm_apply])

/-- The endomorphisms of the `k`-th power of a representation are the `k × k` matrices of
endomorphisms. -/
def endPiEquiv (ρ : Representation ℂ G V) (k : ℕ) :
    (piRepresentation fun _ : Fin k => ρ).IntertwiningMap (piRepresentation fun _ : Fin k => ρ)
      ≃ₗ[ℂ] (Fin k → Fin k → ρ.IntertwiningMap ρ) :=
  piIntertwiningMapEquiv (fun _ : Fin k => ρ) (fun _ : Fin k => ρ)

/-- **Endomorphisms of equivalent powers.** If `ρ^k ≅ σ^c`, `0 < k` and the endomorphisms of
`σ` form a finite-dimensional space, then so do the endomorphisms of `ρ`, and
`k² · dim End(ρ) = c² · dim End(σ)`. -/
theorem finiteDimensional_finrank_end_of_piEquiv {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} {k c : ℕ} (hk : 0 < k)
    (e : (piRepresentation fun _ : Fin k => ρ).Equiv (piRepresentation fun _ : Fin c => σ))
    [FiniteDimensional ℂ (σ.IntertwiningMap σ)] :
    FiniteDimensional ℂ (ρ.IntertwiningMap ρ) ∧
      k * k * Module.finrank ℂ (ρ.IntertwiningMap ρ) =
        c * c * Module.finrank ℂ (σ.IntertwiningMap σ) := by
  let E : (Fin k → Fin k → ρ.IntertwiningMap ρ) ≃ₗ[ℂ] (Fin c → Fin c → σ.IntertwiningMap σ) :=
    (endPiEquiv ρ k).symm.trans ((endEquivOfEquiv e).trans (endPiEquiv σ c))
  have hE : FiniteDimensional ℂ (Fin k → Fin k → ρ.IntertwiningMap ρ) :=
    LinearEquiv.finiteDimensional E.symm
  let i0 : Fin k := ⟨0, hk⟩
  let p : (Fin k → Fin k → ρ.IntertwiningMap ρ) →ₗ[ℂ] ρ.IntertwiningMap ρ :=
    (LinearMap.proj i0).comp (LinearMap.proj (R := ℂ) (φ := fun _ : Fin k =>
      Fin k → ρ.IntertwiningMap ρ) i0)
  have hp : Function.Surjective p := fun f => ⟨fun _ _ => f, rfl⟩
  have : FiniteDimensional ℂ (ρ.IntertwiningMap ρ) := Module.Finite.of_surjective p hp
  refine ⟨this, ?_⟩
  have h := E.finrank_eq
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at h
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← mul_assoc, ← mul_assoc] at h
  exact h

end Matrices

end Langlands.Clifford
