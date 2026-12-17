import Langlands.FieldTheory.PeriodicSubfield
import Langlands.LocalField.FiniteExtension

/-! # Valuations on the fields fixed by positive powers -/

noncomputable section
set_option autoImplicit false
open scoped ValuativeRel
namespace Langlands.FieldTheory

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (σ : L ≃ₐ[F] L) (n : ℕ)

/-- The product over a full period, allowing repetitions if the period is shorter. -/
def periodicProduct (x : L) : L := ∏ i ∈ Finset.range n, (σ ^ i) x

theorem periodicProduct_fixed (x : L) (hx : (σ ^ n) x = x) :
    σ (periodicProduct σ n x) = periodicProduct σ n x := by
  cases n with
  | zero => simp [periodicProduct]
  | succ m =>
    unfold periodicProduct
    rw [map_prod, Finset.prod_range_succ, Finset.prod_range_succ' (fun i => (σ ^ i) x)]
    simp only [← AlgEquiv.mul_apply, ← pow_succ', hx, pow_zero, AlgEquiv.one_apply]

theorem periodicProduct_integral_iff (hn : 0 < n) {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (hv : ∀ x, v (σ x) ≤ 1 ↔ v x ≤ 1) (x : L) :
    v (periodicProduct σ n x) ≤ 1 ↔ v x ≤ 1 := by
  have hi (i : ℕ) : v ((σ ^ i) x) ≤ 1 ↔ v x ≤ 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, hv, ih]
  rw [periodicProduct, map_prod]
  constructor
  · intro hp
    by_contra h
    have hh (i : ℕ) : 1 < v ((σ ^ i) x) := lt_of_not_ge (mt (hi i).mp h)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.prod_range_succ] at hp
    have ht : 1 ≤ ∏ i ∈ Finset.range m, v ((σ ^ i) x) :=
      Finset.one_le_prod₀ fun i _ => (hh i).le
    exact (hh m).not_ge ((le_mul_of_one_le_left zero_le ht).trans hp)
  · exact fun h => Finset.prod_le_one₀ (fun _ _ => zero_le) (fun i _ => (hi i).mpr h)

local notation "E" => FixedBy.intermediateField F L (σ ^ n)

theorem periodicProduct_mem_base (hfixed : ∀ x, σ x = x → x ∈ Set.range (algebraMap F L)) (x : E) :
    periodicProduct (periodicRestriction σ n) n x ∈ Set.range (algebraMap F E) := by
  have h := periodicProduct_fixed (periodicRestriction σ n) n x (by rw [periodicRestriction_pow]; rfl)
  obtain ⟨a, ha⟩ := hfixed _ (congrArg Subtype.val h)
  exact ⟨a, Subtype.ext ha⟩

end Langlands.FieldTheory

namespace Langlands.LocalField.FiniteExtension
open Langlands.FieldTheory ValuativeRel

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [ValuativeExtension F L] (σ : L ≃ₐ[F] L) (n : ℕ)

local notation "E" => FixedBy.intermediateField F L (σ ^ n)

/-- The spectral valuation on the periodic subfield agrees with the ambient
valuation, provided the automorphism preserves and reflects integrality. -/
theorem periodicValuativeExtension (hn : 0 < n)
    (hfixed : ∀ x, σ x = x → x ∈ Set.range (algebraMap F L))
    (hσ : ∀ x, σ x ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ x ∈ Set.range (algebraMap ↥𝒪[L] L))
    [FiniteDimensional F E] :
    letI := valuativeRel F E
    ValuativeExtension E L := by
  let := valuativeRel F E
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalGalois.localNormedField_ultrametric F
  let v := LocalGalois.spectralValuation F E
  let w := (valuation L).comap (algebraMap E L)
  have hs (x : E) : v (periodicRestriction σ n x) ≤ 1 ↔ v x ≤ 1 := by
    have h : v (periodicRestriction σ n x) = v x := by
      apply NNReal.eq
      exact (spectralNorm_eq_of_equiv (periodicRestriction σ n) x).symm
    rw [h]
  have hr (x : L) : x ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ valuation L x ≤ 1 := by
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · exact fun h => ⟨⟨x, h⟩, rfl⟩
  have ht (x : E) : w (periodicRestriction σ n x) ≤ 1 ↔ w x ≤ 1 :=
    (hr (σ x.val)).symm.trans ((hσ x.val).trans (hr x.val))
  have he : w.IsEquiv v := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [← periodicProduct_integral_iff _ n hn _ ht x, ← periodicProduct_integral_iff _ n hn _ hs x]
    obtain ⟨a, ha⟩ := periodicProduct_mem_base σ n hfixed x
    rw [← ha]
    change valuation L (algebraMap F L a) ≤ 1 ↔ v (algebraMap F E a) ≤ 1
    rw [← (valuation L).map_one, ← v.map_one, ← map_one (algebraMap F L), ← map_one (algebraMap F E)]
    rw [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
    exact (algebraMap_vle_iff F E a 1).symm
  constructor
  intro x y
  rw [(valuation L).vle_iff_le]
  exact he x y

end Langlands.LocalField.FiniteExtension
