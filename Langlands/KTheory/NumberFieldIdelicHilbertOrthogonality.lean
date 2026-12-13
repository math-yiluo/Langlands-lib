import Langlands.KTheory.NumberFieldIdelicHilbertArtin
import Langlands.ClassFieldTheory.Global.Artin.KummerPowerCriterion

/-!
# Orthogonality to the principal idèles

Hilbert reciprocity gives one inclusion in the orthogonality criterion. For the
other, an annihilating idèle has trivial Artin symbol in each full S-unit Kummer
extension. The resulting local power and unit conditions force its class to be
a power by compactness of the norm-one idèle classes and of the integral finite
idèles.
-/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain GlobalClassFieldTheory
open Langlands.ClassFieldTheory.Global.Artin (IsKummerArtinCharacter
  mem_powerLocalUnit_of_kummer mem_principal_sup_powers_of_kummer)
open ClassFieldAxiom GlobalClassFields Reciprocity KummerTheory
open scoped NumberField IsMulCommutative NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]

private theorem hilbert_kummer_character {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (a : IdeleGroup K) :
    IsKummerArtinCharacter hζ a ((ideleHilbertPairing hζ a).comp (IdeleGroup.principalIdele K)) := by
  intro E _ _ _ _ _ b β hβ
  exact ideleHilbertPairing_principalIdele_eq_kummerCharacter hζ a hβ

/-- Trivial pairing with the principal idèles of the supported units forces membership
in the corresponding idele-class power-local-unit subgroup. -/
theorem mem_powerLocalUnit_of_hilbert_sUnit
    (n : ℕ+) [NeZero (n : ℕ)] (hn : 1 < (n : ℕ))
    (hζ : (primitiveRoots (n : ℕ) K).Nonempty) (a : IdeleGroup K)
    (seed : Finset (HeightOneSpectrum (𝓞 K)))
    (ha : ∀ b : SUnitGroup (K := K) (sUnitKummerNormSupport (K := K) n seed),
      ideleHilbertPairing hζ a (IdeleGroup.principalIdele K (b : Kˣ)) = 1) :
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a ∈
      ideleClassPowerLocalUnitSubgroup n (sUnitKummerNormSupport n seed) ∅ := by
  exact mem_powerLocalUnit_of_kummer n hn hζ a _ (hilbert_kummer_character hζ a) seed ha

/-- An idèle pairs trivially with every principal idèle precisely when it is a
principal idèle times an `n`-th power. -/
theorem forall_ideleHilbertPairing_principalIdele_eq_one_iff
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (a : IdeleGroup K) :
    (∀ b : Kˣ, ideleHilbertPairing hζ a (IdeleGroup.principalIdele K b) = 1) ↔
      a ∈ IdeleGroup.principalSubgroup K ⊔ (powMonoidHom (α := IdeleGroup K) n).range := by
  constructor
  · intro ha
    exact mem_principal_sup_powers_of_kummer hζ a _ (hilbert_kummer_character hζ a) ha
  · rintro ha b
    obtain ⟨_, ⟨c, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp ha
    rw [map_mul, MonoidHom.mul_apply, ideleHilbertPairing_principalIdele, one_mul]
    change ideleHilbertPairing hζ (x ^ n) (IdeleGroup.principalIdele K b) = 1
    rw [map_pow, MonoidHom.pow_apply]
    apply Subtype.ext
    exact (mem_rootsOfUnity _ _).mp (ideleHilbertPairing hζ x (IdeleGroup.principalIdele K b)).2

end Langlands.KTheory
