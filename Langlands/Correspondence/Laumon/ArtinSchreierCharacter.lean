import Langlands.Correspondence.Laumon.ArtinSchreierBreak
import Langlands.FieldTheory.FiniteFieldLangKernel

/-!
# The Artin–Schreier–Lang character of `Gal(Ω/k((t)))`

Let `k₀ ⊆ k` be fields with `k₀` finite of cardinality `q`, let `X = k((t))` and let `Ω` be the
separable closure of `X`. For `c ∈ k`, the root `u = artinSchreierRoot k₀ k c` of
`u^q − u = c/t` and the translations `a_σ = artinSchreierTranslation k₀ k c σ` are defined in
`Langlands.Correspondence.Laumon.ArtinSchreierBreak` by choice. This module proves that the
choices are well posed and that `σ ↦ a_σ` is a homomorphism to the additive group of `k₀`
(Laumon 1987, (1.1.3), (2.1.2.8)):

* `artinSchreierRoot_spec`: `u^q − u = c/t`, since `X^q − X − c/t` is separable and `Ω` is
  separably closed;
* `artinSchreierTranslation_spec`: `σ u = u + a_σ`, since `σ u` is again a root and two roots
  differ by an element of `k₀`; the translation is unique, so `a_{στ} = a_σ + a_τ`
  (`artinSchreierTranslation_mul`), every root `w` of the same equation satisfies
  `σ w = w + a_σ`, and the translations are additive in the pole coefficient,
  `a_σ(c − c') = a_σ(c) − a_σ(c')` (`artinSchreierTranslation_sub`);
* `artinSchreierCharacter k₀ k ψ c`, for an additive character `ψ` of `k₀`, is the homomorphism
  `σ ↦ ψ(−a_σ)` into the units, the character of `Lψ(c/t)` in Laumon's `ψ⁻¹` convention; it is
  the only homomorphism with these values, its kernel contains the stabilizer of `u` and is
  therefore open for the Krull topology, and `χ_c χ_{c'}⁻¹ = χ_{c − c'}`
  (`artinSchreierCharacter_mul_inv`).
-/

noncomputable section

universe u v w

open Polynomial

namespace Langlands.Henniart.Laumon

section ArtinSchreier

variable (k₀ : Type u) [Field k₀] [Finite k₀] (k : Type v) [Field k] [Algebra k₀ k]

/-- The embedding of `k₀` in the separable closure of `k((t))` through the constant Laurent
series. -/
def artinSchreierConstMap : k₀ →+* SeparableClosure (LaurentSeries k) :=
  (algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))).comp
    ((HahnSeries.C : k →+* LaurentSeries k).comp (algebraMap k₀ k))

omit [Finite k₀] in
theorem artinSchreierConstMap_apply (a : k₀) :
    artinSchreierConstMap k₀ k a =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.C (algebraMap k₀ k a)) :=
  rfl

omit [Finite k₀] in
/-- Galois automorphisms over `k((t))` fix the constants from `k₀`. -/
theorem algEquiv_artinSchreierConstMap
    (σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) (a : k₀) :
    σ (artinSchreierConstMap k₀ k a) = artinSchreierConstMap k₀ k a :=
  σ.commutes _

/-- The root `artinSchreierRoot k₀ k c` solves `u^q − u = c/t`. -/
theorem artinSchreierRoot_spec (c : k) :
    artinSchreierRoot k₀ k c ^ Nat.card k₀ - artinSchreierRoot k₀ k c =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.single (-1) c) :=
  Classical.epsilon_spec
    (Langlands.FieldTheory.exists_pow_card_sub_eq (artinSchreierConstMap k₀ k) _)

omit [Field k₀] [Finite k₀] [Algebra k₀ k] in
variable {k₀ k} in
/-- A Galois automorphism over `k((t))` maps a root of `w^q − w = c/t` to a root. -/
theorem algEquiv_pow_card_sub {c : k} {x : SeparableClosure (LaurentSeries k)}
    (hx : x ^ Nat.card k₀ - x =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.single (-1) c))
    (σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) :
    σ x ^ Nat.card k₀ - σ x =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.single (-1) c) := by
  rw [← map_pow, ← map_sub, hx, σ.commutes]

/-- The translation `a_σ` satisfies `σ u = u + a_σ`. -/
theorem artinSchreierTranslation_spec (c : k)
    (σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) :
    σ (artinSchreierRoot k₀ k c) = artinSchreierRoot k₀ k c +
      artinSchreierConstMap k₀ k (artinSchreierTranslation k₀ k c σ) := by
  have h : ∃ a : k₀, σ (artinSchreierRoot k₀ k c) = artinSchreierRoot k₀ k c +
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.C (algebraMap k₀ k a)) := by
    obtain ⟨a, ha⟩ := Langlands.FieldTheory.exists_eq_sub_of_pow_card_sub_eq
      (artinSchreierConstMap k₀ k) (artinSchreierRoot_spec k₀ k c)
      (algEquiv_pow_card_sub (artinSchreierRoot_spec k₀ k c) σ)
    refine ⟨a, ?_⟩
    rw [← artinSchreierConstMap_apply, ha]
    ring
  exact Classical.epsilon_spec h

/-- The translation is the unique `b ∈ k₀` with `σ u = u + b`. -/
theorem artinSchreierTranslation_eq_of_apply_eq {c : k}
    {σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)} {b : k₀}
    (h : σ (artinSchreierRoot k₀ k c) =
      artinSchreierRoot k₀ k c + artinSchreierConstMap k₀ k b) :
    artinSchreierTranslation k₀ k c σ = b := by
  apply (artinSchreierConstMap k₀ k).injective
  have hs := artinSchreierTranslation_spec k₀ k c σ
  rw [h] at hs
  exact (add_left_cancel hs).symm

/-- Every root `w` of `w^q − w = c/t` is moved by the same translation, `σ w = w + a_σ`. -/
theorem apply_eq_add_artinSchreierTranslation {c : k} {x : SeparableClosure (LaurentSeries k)}
    (hx : x ^ Nat.card k₀ - x =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.single (-1) c))
    (σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) :
    σ x = x + artinSchreierConstMap k₀ k (artinSchreierTranslation k₀ k c σ) := by
  obtain ⟨b, hb⟩ := Langlands.FieldTheory.exists_eq_sub_of_pow_card_sub_eq
    (artinSchreierConstMap k₀ k) (artinSchreierRoot_spec k₀ k c) hx
  have hx' : x = artinSchreierRoot k₀ k c + artinSchreierConstMap k₀ k b := by
    rw [hb]
    ring
  rw [hx', map_add, artinSchreierTranslation_spec, algEquiv_artinSchreierConstMap]
  ring

/-- The identity has translation `0`. -/
theorem artinSchreierTranslation_one (c : k) :
    artinSchreierTranslation k₀ k c 1 = 0 := by
  apply artinSchreierTranslation_eq_of_apply_eq
  rw [map_zero, add_zero]
  rfl

/-- The translations form a homomorphism to the additive group of `k₀`. -/
theorem artinSchreierTranslation_mul (c : k)
    (σ τ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) :
    artinSchreierTranslation k₀ k c (σ * τ) =
      artinSchreierTranslation k₀ k c σ + artinSchreierTranslation k₀ k c τ := by
  apply artinSchreierTranslation_eq_of_apply_eq
  rw [AlgEquiv.mul_apply, artinSchreierTranslation_spec k₀ k c τ, map_add,
    artinSchreierTranslation_spec, algEquiv_artinSchreierConstMap, map_add]
  ring

/-- An automorphism fixing the root has translation `0`. -/
theorem artinSchreierTranslation_eq_zero_of_apply_eq {c : k}
    {σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)}
    (h : σ (artinSchreierRoot k₀ k c) = artinSchreierRoot k₀ k c) :
    artinSchreierTranslation k₀ k c σ = 0 := by
  apply artinSchreierTranslation_eq_of_apply_eq
  rw [map_zero, add_zero, h]

/-- The translations are additive in the pole coefficient: the difference of the roots for `c`
and `c'` is a root for `c − c'`. -/
theorem artinSchreierTranslation_sub (c c' : k)
    (σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) :
    artinSchreierTranslation k₀ k (c - c') σ =
      artinSchreierTranslation k₀ k c σ - artinSchreierTranslation k₀ k c' σ := by
  have hx : (artinSchreierRoot k₀ k c - artinSchreierRoot k₀ k c') ^ Nat.card k₀ -
      (artinSchreierRoot k₀ k c - artinSchreierRoot k₀ k c') =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.single (-1) (c - c')) := by
    rw [Langlands.FieldTheory.sub_pow_card_of_ringHom (artinSchreierConstMap k₀ k),
      HahnSeries.single_sub, map_sub, ← artinSchreierRoot_spec k₀ k c,
      ← artinSchreierRoot_spec k₀ k c']
    ring
  have h := apply_eq_add_artinSchreierTranslation k₀ k hx σ
  rw [map_sub, artinSchreierTranslation_spec k₀ k c σ, artinSchreierTranslation_spec k₀ k c' σ]
    at h
  apply (artinSchreierConstMap k₀ k).injective
  rw [map_sub]
  linear_combination -h

end ArtinSchreier

section Character

variable (k₀ : Type u) [Field k₀] [Finite k₀] (k : Type v) [Field k] [Algebra k₀ k]
variable {E : Type w} [CommMonoid E]

omit [Finite k₀] in
/-- `ψ(−x) ψ(x) = 1` for an additive character `ψ`. -/
theorem addChar_neg_mul_self (ψ : AddChar k₀ E) (x : k₀) : ψ (-x) * ψ x = 1 := by
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

omit [Finite k₀] in
/-- `ψ(x) ψ(−x) = 1` for an additive character `ψ`. -/
theorem addChar_mul_neg_self (ψ : AddChar k₀ E) (x : k₀) : ψ x * ψ (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- The character `σ ↦ ψ(−a_σ)` of `Gal(Ω/k((t)))` attached to `u^q − u = c/t` and an
additive character `ψ` of `k₀`, with values in the units. -/
def artinSchreierCharacter (ψ : AddChar k₀ E) (c : k) :
    (SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) →* Eˣ where
  toFun σ :=
    ⟨ψ (-artinSchreierTranslation k₀ k c σ), ψ (artinSchreierTranslation k₀ k c σ),
      addChar_neg_mul_self k₀ ψ _, addChar_mul_neg_self k₀ ψ _⟩
  map_one' := by
    refine Units.ext ?_
    change ψ (-artinSchreierTranslation k₀ k c 1) = 1
    rw [artinSchreierTranslation_one, neg_zero, AddChar.map_zero_eq_one]
  map_mul' σ τ := by
    refine Units.ext ?_
    change ψ (-artinSchreierTranslation k₀ k c (σ * τ)) =
      ψ (-artinSchreierTranslation k₀ k c σ) * ψ (-artinSchreierTranslation k₀ k c τ)
    rw [artinSchreierTranslation_mul, neg_add, AddChar.map_add_eq_mul]

/-- The value of `artinSchreierCharacter` at `σ` is `ψ(−a_σ)`. -/
theorem artinSchreierCharacter_apply (ψ : AddChar k₀ E) (c : k)
    (σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) :
    (artinSchreierCharacter k₀ k ψ c σ : E) = ψ (-artinSchreierTranslation k₀ k c σ) :=
  rfl

/-- The character `artinSchreierCharacter` has the published values `artinSchreierValue`. -/
theorem artinSchreierCharacter_apply_eq_value {ℓ : ℕ} [Fact ℓ.Prime]
    (ψ : AddChar k₀ (PadicAlgCl ℓ)) (c : k)
    (σ : SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) :
    (artinSchreierCharacter k₀ k ψ c σ : PadicAlgCl ℓ) = artinSchreierValue k₀ k ψ c σ :=
  rfl

/-- A unit-valued homomorphism with the values `artinSchreierValue` is
`artinSchreierCharacter`. -/
theorem eq_artinSchreierCharacter {ℓ : ℕ} [Fact ℓ.Prime] {ψ : AddChar k₀ (PadicAlgCl ℓ)}
    {c : k}
    {χ : (SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k)) →* (PadicAlgCl ℓ)ˣ}
    (hχ : ∀ σ, (χ σ : PadicAlgCl ℓ) = artinSchreierValue k₀ k ψ c σ) :
    χ = artinSchreierCharacter k₀ k ψ c :=
  MonoidHom.ext fun σ => Units.ext (hχ σ)

/-- The stabilizer of the root lies in the kernel of the character. -/
theorem stabilizer_le_ker_artinSchreierCharacter (ψ : AddChar k₀ E) (c : k) :
    MulAction.stabilizer
        (SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
          SeparableClosure (LaurentSeries k)) (artinSchreierRoot k₀ k c) ≤
      (artinSchreierCharacter k₀ k ψ c).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext
  rw [artinSchreierCharacter_apply,
    artinSchreierTranslation_eq_zero_of_apply_eq k₀ k (MulAction.mem_stabilizer_iff.mp hσ),
    neg_zero, AddChar.map_zero_eq_one, Units.val_one]

/-- The kernel of the character is open for the Krull topology. -/
theorem isOpen_ker_artinSchreierCharacter (ψ : AddChar k₀ E) (c : k) :
    IsOpen ((artinSchreierCharacter k₀ k ψ c).ker :
      Set (SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
        SeparableClosure (LaurentSeries k))) :=
  Subgroup.isOpen_mono (stabilizer_le_ker_artinSchreierCharacter k₀ k ψ c)
    (stabilizer_isOpen_of_isIntegral _)

/-- For pole coefficients `c` and `c'`, `χ_c χ_{c'}⁻¹ = χ_{c − c'}`. -/
theorem artinSchreierCharacter_mul_inv (ψ : AddChar k₀ E) (c c' : k) :
    artinSchreierCharacter k₀ k ψ c * (artinSchreierCharacter k₀ k ψ c')⁻¹ =
      artinSchreierCharacter k₀ k ψ (c - c') := by
  refine MonoidHom.ext fun σ => Units.ext ?_
  change ψ (-artinSchreierTranslation k₀ k c σ) * ψ (artinSchreierTranslation k₀ k c' σ) =
    ψ (-artinSchreierTranslation k₀ k (c - c') σ)
  rw [← AddChar.map_add_eq_mul, artinSchreierTranslation_sub]
  congr 1
  abel

end Character

end Langlands.Henniart.Laumon
