import Langlands.Shimura.LevelHeckeAlgebra

/-! # The Satake transform attached to an Iwasawa decomposition

Let `G = B K` be a group with subgroups `B` and `K`, and let `ν : G → Λ` be a map to an abelian
group which is right `K`-invariant and satisfies `ν (b g) = ν b + ν g` for `b ∈ B`. For the
points of a reductive group over a local field, `B` a Borel subgroup and `K` a hyperspecial
maximal compact subgroup, `ν(g)` is the cocharacter recording the valuations of the torus part
of `g = b k`. This file defines the Satake transform
`S a = ∑_{q ∈ G/K} a(q) [ν q]` from the Hecke algebra of `K` to the group algebra `Ω[Λ]`,
proves that it is an algebra homomorphism, and proves that `g ↦ χ([ν g])` is an eigenfunction
of the Hecke operators for every character `χ` of `Ω[Λ]`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

open Langlands.Shimura.LevelHecke Langlands.Induction

variable {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]

/-- The function on `G ⧸ K` underlying an element of the Hecke algebra of `K`. -/
abbrev heckeFun {Ω : Type*} [CommRing Ω] {K : Subgroup G} (a : LevelHeckeAlgebra Ω K) :
    G ⧸ K →₀ Ω :=
  (show HeckeSpace Ω K K from a).1

/-- An Iwasawa valuation for subgroups `K` and `B` of `G`: a map `ν : G → Λ` that is right
`K`-invariant, additive along left multiplication by `B`, and such that `G = B K`. -/
structure IwasawaValuation (K B : Subgroup G) (Λ : Type*) [AddCommGroup Λ] where
  /-- The valuation. -/
  toFun : G → Λ
  map_mul_mem : ∀ g k, k ∈ K → toFun (g * k) = toFun g
  map_mem_mul : ∀ b g, b ∈ B → toFun (b * g) = toFun b + toFun g
  exists_mul_eq : ∀ g, ∃ b ∈ B, ∃ k ∈ K, b * k = g

namespace IwasawaValuation

variable {K B : Subgroup G}

instance : CoeFun (IwasawaValuation K B Λ) (fun _ => G → Λ) := ⟨toFun⟩

variable (ν : IwasawaValuation K B Λ)

theorem map_one : ν 1 = 0 := by
  have h := ν.map_mem_mul 1 1 B.one_mem
  rw [one_mul] at h
  change ν 1 = ν 1 + ν 1 at h
  simpa using h.symm

/-- The valuation of a left coset `g K`. -/
def coset (q : G ⧸ K) : Λ :=
  Quotient.liftOn' q ν (fun a b hab => by
    have h : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
    change ν a = ν b
    rw [← ν.map_mul_mem a _ h, mul_inv_cancel_left])

@[simp] theorem coset_mk (g : G) : ν.coset (g : G ⧸ K) = ν g := rfl

theorem coset_out (q : G ⧸ K) : ν (Quotient.out q) = ν.coset q := by
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rfl

theorem coset_smul (b : G) (hb : b ∈ B) (q : G ⧸ K) : ν.coset (b • q) = ν b + ν.coset q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, coset_mk, coset_mk, ν.map_mem_mul _ _ hb]

theorem coset_mul_out (x : G) (q : G ⧸ K) : ν (x * Quotient.out q) = ν.coset (x • q) := by
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rfl

variable (Ω : Type*) [CommRing Ω]

/-- The Satake transform on finitely supported functions on `G ⧸ K`:
`a ↦ ∑_q a(q) [ν q]`. -/
def transform : (G ⧸ K →₀ Ω) →ₗ[Ω] AddMonoidAlgebra Ω Λ :=
  Finsupp.linearCombination Ω (fun q => AddMonoidAlgebra.single (ν.coset q) 1)

theorem transform_single (q : G ⧸ K) (r : Ω) :
    ν.transform Ω (Finsupp.single q r) = AddMonoidAlgebra.single (ν.coset q) r := by
  rw [transform, Finsupp.linearCombination_single, AddMonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]

theorem linearCombination_mul_left (c : AddMonoidAlgebra Ω Λ)
    (v : G ⧸ K → AddMonoidAlgebra Ω Λ) (l : G ⧸ K →₀ Ω) :
    Finsupp.linearCombination Ω (fun q => c * v q) l = c * Finsupp.linearCombination Ω v l := by
  simp only [Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_smul_comm]

/-- The basic identity: for a `K`-invariant `b`,
`∑_q b(q) [ν (g q)] = [ν g] · S b`. -/
theorem transform_translate (g : G) (b : HeckeSpace Ω K K) :
    Finsupp.linearCombination Ω (fun q => AddMonoidAlgebra.single (ν.coset (g • q)) (1 : Ω))
        (b : G ⧸ K →₀ Ω) =
      AddMonoidAlgebra.single (ν g) 1 * ν.transform Ω b := by
  obtain ⟨β, hβ, k, hk, rfl⟩ := ν.exists_mul_eq g
  have hfun : (fun q : G ⧸ K => AddMonoidAlgebra.single (ν.coset ((β * k) • q)) (1 : Ω)) =
      fun q => AddMonoidAlgebra.single (ν β) 1 *
        (fun q : G ⧸ K => AddMonoidAlgebra.single (ν.coset q) (1 : Ω)) (k • q) := by
    funext q
    rw [mul_smul, ν.coset_smul β hβ, AddMonoidAlgebra.single_mul_single, one_mul]
  have hb : Finsupp.mapDomain (fun q : G ⧸ K => k • q) (b : G ⧸ K →₀ Ω) = b :=
    (Representation.mem_invariants _ _).mp b.property ⟨k, hk⟩
  rw [ν.map_mul_mem β k hk, hfun, linearCombination_mul_left]
  congr 1
  change _ = Finsupp.linearCombination Ω _ (b : G ⧸ K →₀ Ω)
  conv_rhs => rw [← hb]
  rw [Finsupp.linearCombination_mapDomain]
  rfl

theorem transform_permRep (g : G) (b : HeckeSpace Ω K K) :
    ν.transform Ω (permRep Ω K g (b : G ⧸ K →₀ Ω)) =
      AddMonoidAlgebra.single (ν g) 1 * ν.transform Ω b := by
  change Finsupp.linearCombination Ω _ (Finsupp.mapDomain (g • ·) (b : G ⧸ K →₀ Ω)) = _
  rw [Finsupp.linearCombination_mapDomain]
  exact ν.transform_translate Ω g b

/-- The Satake transform as a linear map on the Hecke algebra of `K`. -/
def satakeLinear : LevelHeckeAlgebra Ω K →ₗ[Ω] AddMonoidAlgebra Ω Λ where
  toFun a := ν.transform Ω (heckeFun a)
  map_add' a b := map_add (ν.transform Ω) (heckeFun a) (heckeFun b)
  map_smul' r a := map_smul (ν.transform Ω) r (heckeFun a)

theorem satakeLinear_apply (a : LevelHeckeAlgebra Ω K) :
    ν.satakeLinear Ω a = ν.transform Ω (heckeFun a) := rfl

theorem satakeLinear_one : ν.satakeLinear Ω 1 = 1 := by
  change ν.transform Ω (Finsupp.single ((1 : G) : G ⧸ K) 1) = 1
  rw [transform_single, coset_mk, ν.map_one]
  rfl

theorem satakeLinear_mul (a b : LevelHeckeAlgebra Ω K) :
    ν.satakeLinear Ω (a * b) = ν.satakeLinear Ω a * ν.satakeLinear Ω b := by
  have h := heckeAct_apply (permRep Ω K) K K (show HeckeSpace Ω K K from a)
    (show HeckeSpace Ω K K from b)
  change ν.transform Ω (heckeAct (permRep Ω K) K K (show HeckeSpace Ω K K from a)
    (show HeckeSpace Ω K K from b) : G ⧸ K →₀ Ω) = _
  rw [h, map_finsuppSum, satakeLinear_apply, satakeLinear_apply]
  conv_rhs => rw [transform, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [map_smul, smul_mul_assoc]
  congr 1
  rw [← coset_out]
  exact ν.transform_permRep Ω (Quotient.out q) (show HeckeSpace Ω K K from b)

/-- **The Satake transform** `S : H(G, K) → Ω[Λ]`, `S a = ∑_{q ∈ G/K} a(q) [ν q]`, an algebra
homomorphism. -/
def satake : LevelHeckeAlgebra Ω K →ₐ[Ω] AddMonoidAlgebra Ω Λ :=
  AlgHom.ofLinearMap (ν.satakeLinear Ω) (ν.satakeLinear_one Ω) (ν.satakeLinear_mul Ω)

theorem satake_apply (a : LevelHeckeAlgebra Ω K) :
    ν.satake Ω a = ν.transform Ω (heckeFun a) := rfl

open Classical in
/-- The coefficient of the Satake transform at `λ` is the sum of the values of `a` on the
cosets of valuation `λ`. -/
theorem satake_coeff (a : LevelHeckeAlgebra Ω K) (l : Λ) :
    (ν.satake Ω a).coeff l =
      (heckeFun a).sum
        (fun q r => if ν.coset q = l then r else 0) := by
  classical
  rw [satake_apply, transform, Finsupp.linearCombination_apply,
    AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **Eigenfunctions.** For a character `χ` of `Ω[Λ]`, the function `φ(x) = χ([ν x])`
satisfies `∑_q a(q) φ(x q) = χ(S a) φ(x)` for every element `a` of the Hecke algebra. -/
theorem sum_eval_mul_out (χ : AddMonoidAlgebra Ω Λ →ₐ[Ω] Ω) (a : LevelHeckeAlgebra Ω K)
    (x : G) :
    (heckeFun a).sum
        (fun q r => r * χ (AddMonoidAlgebra.single (ν (x * Quotient.out q)) 1)) =
      χ (ν.satake Ω a) * χ (AddMonoidAlgebra.single (ν x) 1) := by
  have h := congrArg χ (ν.transform_translate Ω x (show HeckeSpace Ω K K from a))
  rw [map_mul, mul_comm] at h
  rw [satake_apply, ← h, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [map_smul, smul_eq_mul, coset_mul_out]

end IwasawaValuation

end Langlands.Shimura.SatakeAlgebra
