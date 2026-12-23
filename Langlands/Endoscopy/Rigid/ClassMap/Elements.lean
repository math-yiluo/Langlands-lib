import Langlands.Endoscopy.Rigid.ClassMap.Characters
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof
import Langlands.Endoscopy.Rigid.LevelTopology

/-! # Roots of unity and Galois-equivariant characters of `u(K)` through a finite level

Primitive roots of unity in `Kˣ`, and the Galois-equivariant characters of `u(K)` that factor
through a finite level `u_{E/F,n}(K)`: by the surjectivity of `u(K) → u_{E/F,n}(K)`
(`levelProj_surjective`) they are the characters `a · N_{E/F}`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

variable (K : Type u) [Field K]

/-- A separably closed field of characteristic `0` has a primitive `n`-th root of unity in `Kˣ`
for every `n ≠ 0`. -/
theorem exists_isPrimitiveRoot_units [IsSepClosed K] [CharZero K] (n : ℕ) (hn : n ≠ 0) :
    ∃ ζ : Kˣ, IsPrimitiveRoot ζ n := by
  have : NeZero (n : K) := ⟨by exact_mod_cast hn⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  exact ⟨(hζ₀.isUnit hn).unit, IsPrimitiveRoot.coe_units_iff.mp hζ₀⟩

/-- Every `n`-th root of unity in `Kˣ` is a power of a primitive `n`-th root of unity. -/
theorem exists_pow_eq_of_pow_eq_one {n : ℕ} [NeZero n] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n)
    {y : Kˣ} (hy : y ^ n = 1) : ∃ k : ℕ, ζ ^ k = y := by
  have hy' : (y : K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hy, Units.val_one]
  obtain ⟨k, -, hk⟩ := (IsPrimitiveRoot.coe_units_iff.mpr hζ).eq_pow_of_pow_eq_one hy'
  exact ⟨k, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)⟩

variable {K} {F : Type u} [Field F] [Algebra F K] [IsGalois F K]

/-- A character of `u(K)` that factors through `u_{E/F,n}` and is Galois equivariant comes from
one of the characters `a · N_{E/F}` of `u_{E/F,n}`. -/
theorem exists_eq_levelCharacter_of_comp [IsSepClosed K] [CharZero K] (i : Level F K)
    (l : LevelU i →* Kˣ)
    (hl : ∀ (σ : K ≃ₐ[F] K) (x : U F K),
      l (levelProj i (σ • x)) = Units.map (σ : K →* K) (l (levelProj i x))) :
    ∃ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      l = levelCharacter i a ha := by
  refine exists_eq_levelCharacter i l fun σ y => ?_
  obtain ⟨x, rfl⟩ := levelProj_surjective i y
  rw [← levelProj_smul]
  exact hl σ x

end Langlands.Endoscopy.Rigid
