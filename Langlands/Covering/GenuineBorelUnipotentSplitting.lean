import Langlands.Covering.GenuineUnipotentLifts
import Langlands.Group.GL.BlockUnipotentPattern
import Langlands.Group.GL.UpperUnipotentUnitPowers

/-! # The canonical lift of the adelic upper unitriangular group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global Langlands.KazhdanPatterson NumberField

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The diagonal embedding of the rational upper unitriangular matrices into the adeles. -/
def rationalUpperUnipotent : upperUnipotent r K →* upperUnipotent r (Adeles K) :=
  ((AdelicGL.rational K r).comp (upperUnipotent r K).subtype).codRestrict _ (fun g => by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, mem_upperUnipotent_iff]
    constructor
    · intro i j hji
      rw [AdelicGL.rational_apply, g.property.1 hji, map_zero]
    · intro i
      rw [AdelicGL.rational_apply, g.property.2 i, map_one])

@[simp] theorem rationalUpperUnipotent_val (g : upperUnipotent r K) :
    (rationalUpperUnipotent g).val = AdelicGL.rational K r g.val := rfl

/-- Each standard upper rectangular block radical lies in the upper unitriangular subgroup. -/
theorem blockUnipotent_mem_upperUnipotent {R : Type*} [CommRing R]
    {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) R) :
    blockUnipotent h X ∈ upperUnipotent r R := by
  rw [mem_upperUnipotent_iff]
  constructor
  · intro i j hji
    obtain ⟨i, rfl⟩ := (blockCut h).surjective i
    obtain ⟨j, rfl⟩ := (blockCut h).surjective j
    rw [blockUnipotent_apply_blockCut]
    rcases i with i | i <;> rcases j with j | j
    · simpa only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_ne]
        using Matrix.one_apply_ne (show i ≠ j from fun hij => by subst j; exact hji.false)
    · exfalso
      have hj := i.isLt
      change (blockCut h (Sum.inr j)).val < (blockCut h (Sum.inl i)).val at hji
      simp only [blockCut_inl_val, blockCut_inr_val] at hji
      omega
    · rfl
    · simpa only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne]
        using Matrix.one_apply_ne (show i ≠ j from fun hij => by subst j; exact hji.false)
  · intro i
    obtain ⟨i, rfl⟩ := (blockCut h).surjective i
    rw [blockUnipotent_apply_blockCut]
    cases i <;> simp

section Splitting

variable {E : Type v} [Group E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  {n : ℕ} (hn : 0 < n)
  (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)

private theorem isUnit_adele_natCast (hn : 0 < n) : IsUnit (n : Adeles K) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnK).map (algebraMap K (Adeles K))

private def upperPowerHomeomorph (hn : 0 < n) :
    upperUnipotent r (Adeles K) ≃ₜ upperUnipotent r (Adeles K) :=
  upperUnipotentUnitPowerHomeomorph n (isUnit_adele_natCast (K := K) hn)

private theorem upperPowerMapOpenAtOne (hn : 0 < n) :
    PowerMapOpenAtOne (upperUnipotent r (Adeles K)) n := by
  have h := (upperPowerHomeomorph (K := K) (r := r) hn).map_nhds_eq 1
  change Filter.map (fun g : upperUnipotent r (Adeles K) => g ^ n) (nhds 1) = nhds (1 ^ n) at h
  simpa only [PowerMapOpenAtOne, one_pow] using h

/-- The homomorphic lift of the adelic upper unitriangular group through a surjective
projection with central kernel killed by a positive exponent. -/
def borelUnipotentSplitting (hn : 0 < n) (hsurj : Function.Surjective p) :
    {l : upperUnipotent r (Adeles K) →* E // ∀ g, p (l g) = g.val} := by
  letI := upperUnipotent_isNilpotent r (Adeles K)
  exact (subgroupPowerSplitting (upperUnipotent r (Adeles K)) n p hsurj
    (upperPowerHomeomorph hn).bijective hcent hpow).default

include hcent hpow in
/-- Two homomorphisms from a power-surjective group into the cover agree if their
projections agree. -/
theorem hom_eq_of_pow_surjective {H : Type*} [Group H]
    (hH : Function.Surjective (fun a : H => a ^ n)) (l₁ l₂ : H →* E)
    (hl : ∀ a, p (l₁ a) = p (l₂ a)) : l₁ = l₂ := by
  ext a
  obtain ⟨b, rfl⟩ := hH a
  rw [map_pow, map_pow]
  exact Langlands.pow_eq_of_map_eq_of_central_kernel n p hcent hpow (hl b)

variable [TopologicalSpace E] [IsTopologicalGroup E]

include hn hcent hpow in
/-- The canonical lift is continuous for a locally homeomorphic projection. -/
theorem continuous_borelUnipotentSplitting (hsurj : Function.Surjective p)
    (hp : IsLocalHomeomorph p) : Continuous (borelUnipotentSplitting hcent hpow hn hsurj).val :=
  continuous_lift_of_isLocalHomeomorph hp (upperPowerMapOpenAtOne hn) hcent hpow
    (upperUnipotent r (Adeles K)).subtype continuous_subtype_val _
    (borelUnipotentSplitting hcent hpow hn hsurj).property

omit [IsTopologicalGroup E] in
/-- The rational splitting and the adelic splitting agree on rational upper unitriangular
matrices. -/
theorem borelUnipotentSplitting_rational (U : UnipotentLiftFamily p s)
    (hsurj : Function.Surjective p) (g : upperUnipotent r K) :
    (borelUnipotentSplitting hcent hpow hn hsurj).val (rationalUpperUnipotent g) = s g.val := by
  let l := borelUnipotentSplitting hcent hpow hn hsurj
  have h := hom_eq_of_pow_surjective hcent hpow
    (upperUnipotentPowerEquiv (n := r) n (Nat.cast_ne_zero.mpr hn.ne')).surjective
    (l.val.comp rationalUpperUnipotent) (s.comp (upperUnipotent r K).subtype) (fun a => by
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, l.property,
        rationalUpperUnipotent_val, U.map_rational])
  exact DFunLike.congr_fun h g

omit [IsTopologicalGroup E] in
/-- A block lift is the restriction of the adelic upper unitriangular splitting. -/
theorem borelUnipotentSplitting_block (U : UnipotentLiftFamily p s)
    (hsurj : Function.Surjective p) {a b : ℕ} (h : a + b = r)
    (X : AdelicBlockUnipotent K a b) :
    (borelUnipotentSplitting hcent hpow hn hsurj).val
      ⟨blockUnipotent h (Multiplicative.toAdd X), blockUnipotent_mem_upperUnipotent h _⟩ =
        U.lift h X := by
  let l := borelUnipotentSplitting hcent hpow hn hsurj
  let j := (adelicBlockUnipotentHom K r h).codRestrict (upperUnipotent r (Adeles K))
    (fun Y => blockUnipotent_mem_upperUnipotent h (Multiplicative.toAdd Y))
  have heq : l.val.comp j = U.lift h :=
    hom_eq_of_pow_surjective hcent hpow
      (adelicBlockUnipotentPowerHomeomorph K a b hn).surjective _ _ (fun Y => by
        change p (l.val (j Y)) = p (U.lift h Y)
        exact (l.property (j Y)).trans (U.isUnipotentLift h Y).symm)
  exact DFunLike.congr_fun heq X

end Splitting

end Langlands.Covering.GenuineAutomorphic
