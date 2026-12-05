import Langlands.Representation.Clifford.RestrictionEndomorphismBound

/-! # An equivalence criterion from the endomorphisms of a restriction

Let `N` be a normal subgroup of a group `G` containing every commutator, and let `Z` be a subgroup
with `Z ⊔ N` normal of finite index. Let `ρ` be a complex representation of `G` on which `Z` acts
by a character `ω`, and let `σ` be an irreducible representation of `G` isomorphic to its twist by
every character of `G` trivial on `Z ⊔ N`. Suppose there are nonzero intertwiners `f : σ → ρ` and
`g : ρ → σ`, so that `σ` is both a subrepresentation and a quotient of `ρ`.

`bijective_of_finrank_restriction_end_le` shows that if `End_N(ρ|_N)` is finite-dimensional of
dimension at most `[G : Z ⊔ N]`, then `f` is bijective. `equivOfFinrankRestrictionEndLe` is the
resulting equivalence `σ ≃ ρ`.

The proof uses the decomposition `restrictionIntertwiningMapEquivPi` of `End_N(ρ|_N)` into the
spaces `Hom_G(ρ, ρ ⊗ χ⁻¹)` over the characters `χ` of `G / (Z ⊔ N)`. Each of these spaces contains
the nonzero map `f ∘ e_χ ∘ g`, where `e_χ : σ ≃ σ ⊗ χ⁻¹`. If `f` were not surjective, the space for
`χ = 1` would also contain the identity, linearly independent from `f ∘ e_1 ∘ g`. The dimension would
then be at least `[G : Z ⊔ N] + 1`, since `G / (Z ⊔ N)` has `[G : Z ⊔ N]` characters.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uV uW

variable {G : Type uG} [Group G] (N : Subgroup G) [N.Normal]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
variable (Z : Subgroup G) [(Z ⊔ N).Normal] [(Z ⊔ N).FiniteIndex]

include N Z in
/-- Let `σ` be irreducible and isomorphic to all its twists by characters trivial on `Z ⊔ N`, and
let `Z` act on `ρ` by the character `ω`. If there are nonzero intertwiners `f : σ → ρ` and
`g : ρ → σ`, and `End_N(ρ|_N)` has dimension at most `[G : Z ⊔ N]`, then `f` is bijective. -/
theorem bijective_of_finrank_restriction_end_le
    (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v) [σ.IsIrreducible]
    (htwist : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker → Nonempty (σ.Equiv (Langlands.twist χ σ)))
    (f : σ.IntertwiningMap ρ) (hf : f ≠ 0) (g : ρ.IntertwiningMap σ) (hg : g ≠ 0)
    [FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype))]
    (hle : Module.finrank ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype)) ≤
      (Z ⊔ N).index) :
    Function.Bijective f := by
  classical
  have hfinj : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  by_contra hbij
  have hsurj : ¬ Function.Surjective f := fun hs => hbij ⟨hfinj, hs⟩
  let K := Z ⊔ N
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : CommGroup (G ⧸ K) := supQuotientCommGroup N Z hcomm
  let : Fintype (G ⧸ K →* ℂˣ) := @Fintype.ofFinite _ finite_characters
  let e := restrictionIntertwiningMapEquivPi N ρ ρ Z hcomm ω hω hω
  let Wχ : (G ⧸ K →* ℂˣ) → Type _ := fun χ =>
    ρ.IntertwiningMap (Langlands.twist (supQuotientLift N Z χ)⁻¹ ρ)
  have hfd : ∀ χ, FiniteDimensional ℂ (Wχ χ) := fun χ =>
    have : FiniteDimensional ℂ (∀ χ, Wχ χ) := LinearEquiv.finiteDimensional e
    Module.Finite.of_surjective (LinearMap.proj (R := ℂ) (φ := Wχ) χ)
      (fun x => ⟨Pi.single χ x, by simp⟩)
  obtain ⟨v₀, hv₀⟩ : ∃ v, g v ≠ 0 := by
    by_contra h
    exact hg (IntertwiningMap.ext (LinearMap.ext fun v => not_not.mp fun hv => h ⟨v, hv⟩))
  let eχ : ∀ χ : G ⧸ K →* ℂˣ, σ.Equiv (Langlands.twist (supQuotientLift N Z χ)⁻¹ σ) := fun χ =>
    (htwist _ (le_ker_supQuotientLift_inv N Z χ)).some
  let Bχ : ∀ χ, Wχ χ := fun χ =>
    (Langlands.twistIntertwining _ f).comp ((eχ χ).toIntertwiningMap.comp g)
  have hBχ : ∀ χ (v : V), Bχ χ v = f (eχ χ (g v)) := fun _ _ => rfl
  have hB : ∀ χ, Bχ χ v₀ ≠ 0 := fun χ h => by
    rw [hBχ] at h
    have h1 : eχ χ (g v₀) = 0 := hfinj (h.trans (map_zero f).symm)
    exact hv₀ ((eχ χ).toLinearEquiv.injective (h1.trans (map_zero _).symm))
  have hpos : ∀ χ, 1 ≤ Module.finrank ℂ (Wχ χ) := fun χ =>
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨Bχ χ, fun h => hB χ (by rw [h]; rfl)⟩
  let A : Wχ 1 := ⟨LinearMap.id, fun x => by
    ext v
    change ρ x v = (((supQuotientLift N Z 1)⁻¹ x : ℂˣ) : ℂ) • ρ x v
    simp [supQuotientLift]⟩
  have h2 : 2 ≤ Module.finrank ℂ (Wχ 1) := by
    have hli : LinearIndependent ℂ ![A, Bχ 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hv : ∀ v, s • v + t • f (eχ 1 (g v)) = 0 := fun v =>
        congrArg (fun T : Wχ 1 => T v) hst
      by_cases hs : s = 0
      · subst hs
        have h0 := hv v₀
        rw [zero_smul, zero_add, ← hBχ] at h0
        exact ⟨rfl, (smul_eq_zero.mp h0).resolve_right (hB 1)⟩
      · exfalso
        apply hsurj
        intro v
        refine ⟨(-(s⁻¹ * t)) • eχ 1 (g v), ?_⟩
        rw [map_smul]
        have h0 := hv v
        rw [add_eq_zero_iff_eq_neg] at h0
        calc (-(s⁻¹ * t)) • f (eχ 1 (g v)) = s⁻¹ • (-(t • f (eχ 1 (g v)))) := by
              rw [smul_neg, smul_smul, neg_smul]
          _ = v := by rw [← h0, smul_smul, inv_mul_cancel₀ hs, one_smul]
    simpa using hli.fintype_card_le_finrank
  have hsum : Fintype.card (G ⧸ K →* ℂˣ) + 1 ≤ ∑ χ, Module.finrank ℂ (Wχ χ) := by
    calc Fintype.card (G ⧸ K →* ℂˣ) + 1
        = ∑ χ : G ⧸ K →* ℂˣ, (1 + if χ = 1 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (1 : G ⧸ K →* ℂˣ)]
          simp
      _ ≤ ∑ χ, Module.finrank ℂ (Wχ χ) := Finset.sum_le_sum fun χ _ => by
          by_cases h : χ = 1
          · subst h
            simpa using h2
          · simpa [h] using hpos χ
  have hcard : Fintype.card (G ⧸ K →* ℂˣ) = K.index := by
    rw [Fintype.card_eq_nat_card, card_characters_eq]
    rfl
  rw [e.finrank_eq, Module.finrank_pi_fintype] at hle
  have hle' : ∑ χ, Module.finrank ℂ (Wχ χ) ≤ K.index := hle
  omega

/-- Under the hypotheses of `bijective_of_finrank_restriction_end_le`, the nonzero intertwiner
`f : σ → ρ` as an equivalence of representations. -/
def equivOfFinrankRestrictionEndLe
    (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v) [σ.IsIrreducible]
    (htwist : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker → Nonempty (σ.Equiv (Langlands.twist χ σ)))
    (f : σ.IntertwiningMap ρ) (hf : f ≠ 0) (g : ρ.IntertwiningMap σ) (hg : g ≠ 0)
    [FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype))]
    (hle : Module.finrank ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype)) ≤
      (Z ⊔ N).index) :
    σ.Equiv ρ :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective f.toLinearMap
      (bijective_of_finrank_restriction_end_le N ρ σ Z hcomm ω hω htwist f hf g hg hle))
    f.isIntertwining'

/-- The equivalence `equivOfFinrankRestrictionEndLe` is the intertwiner `f`. -/
@[simp]
theorem equivOfFinrankRestrictionEndLe_apply
    (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v) [σ.IsIrreducible]
    (htwist : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker → Nonempty (σ.Equiv (Langlands.twist χ σ)))
    (f : σ.IntertwiningMap ρ) (hf : f ≠ 0) (g : ρ.IntertwiningMap σ) (hg : g ≠ 0)
    [FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype))]
    (hle : Module.finrank ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype)) ≤
      (Z ⊔ N).index) (w : W) :
    equivOfFinrankRestrictionEndLe N ρ σ Z hcomm ω hω htwist f hf g hg hle w = f w :=
  rfl

end Langlands.Clifford
