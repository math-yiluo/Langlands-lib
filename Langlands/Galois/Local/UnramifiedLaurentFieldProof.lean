import Langlands.Galois.Local.UnramifiedLaurentField
import Langlands.Galois.Local.UnramifiedLaurentDiscProof
import Langlands.Galois.Local.SeparableUnramifiedCompletedIntegersProof
import Langlands.Correspondence.Laumon.EndConstantExtensionMaps

/-! # Passage from the unramified disc to Laurent series -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel Henniart.Laumon

universe u

private theorem coeff_of_restriction (K : Type u) [Field K] (σ : K →+* K)
    (τ : LaurentSeries K →+* LaurentSeries K)
    (h : ∀ x : PowerSeries K, τ x = (PowerSeries.map σ x : LaurentSeries K))
    (z : LaurentSeries K) (n : ℤ) : (τ z).coeff n = σ (z.coeff n) := by
  let : Algebra K K := σ.toAlgebra
  have ht : τ = laurentSeriesMap K K := by
    apply IsFractionRing.ringHom_ext (A := PowerSeries K)
    intro x
    exact (h x).trans (laurentSeriesMap_ofPowerSeries K K x).symm
  rw [ht]
  rfl

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel laurentSeriesAlgebra

private theorem extendDisc (k K : Type u) [Field k] [Finite k] [Field K]
    [Algebra k K] [IsAlgClosure k K] (L : Type u) [Field L] [ValuativeRel L]
    [Algebra (LaurentSeries k) L] (φ : Gal(L/LaurentSeries k))
    (s : PowerSeries K ≃+* ↥𝒪[L])
    (hs : ∀ x : PowerSeries k,
      algebraMap ↥𝒪[L] L (s (PowerSeries.map (algebraMap k K) x)) =
        algebraMap (LaurentSeries k) L x)
    (hf : ∀ x : PowerSeries K, φ (algebraMap ↥𝒪[L] L (s x)) =
      algebraMap ↥𝒪[L] L (s (PowerSeries.map (Galois.FiniteField.arithmetic k K).toRingHom x))) :
    ∃ e : L ≃ₐ[LaurentSeries k] LaurentSeries K,
      (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K)) ↔
        z ∈ Set.range (algebraMap ↥𝒪[L] L)) ∧
      (∀ z n, (e (φ z)).coeff n = Galois.FiniteField.arithmetic k K ((e z).coeff n)) ∧
      ∀ z n, (e (φ⁻¹ z)).coeff n = Galois.FiniteField.geometric k K ((e z).coeff n) := by
  let i := algebraMap ↥𝒪[L] L
  let t : LaurentSeries K ≃+* L := IsFractionRing.ringEquivOfRingEquiv s
  have ht (x : PowerSeries K) : t x = i (s x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap s x
  have hbase (x : PowerSeries k) :
      t (algebraMap (LaurentSeries k) (LaurentSeries K) x) = algebraMap (LaurentSeries k) L x := by
    change t (laurentSeriesMap k K (HahnSeries.ofPowerSeries ℤ k x)) = _
    rw [laurentSeriesMap_ofPowerSeries]
    exact (ht _).trans (hs x)
  have hcomm (x : LaurentSeries k) :
      t (algebraMap (LaurentSeries k) (LaurentSeries K) x) = algebraMap (LaurentSeries k) L x := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (PowerSeries k) x
    simp only [map_div₀]
    exact congrArg₂ (· / ·) (hbase a) (hbase b)
  let e : L ≃ₐ[LaurentSeries k] LaurentSeries K :=
    { t.symm with commutes' := fun x ↦ t.symm_apply_eq.mpr (hcomm x).symm }
  have hinv (x : PowerSeries K) : e (i (s x)) = x := by
    rw [← ht]
    exact t.symm_apply_apply _
  let τ := (e.toRingHom.comp φ.toRingHom).comp t.toRingHom
  have hτ (x : PowerSeries K) : τ x =
      (PowerSeries.map (Galois.FiniteField.arithmetic k K).toRingHom x : LaurentSeries K) := by
    change e (φ (t x)) = _
    rw [ht, show φ (i (s x)) = _ from hf x]
    exact hinv _
  have ha (z : L) (n : ℤ) :
      (e (φ z)).coeff n = Galois.FiniteField.arithmetic k K ((e z).coeff n) := by
    have ht' : t (e z) = z := t.apply_symm_apply _
    have h := coeff_of_restriction K _ τ hτ (e z) n
    change (e (φ (t (e z)))).coeff n = _ at h
    rw [ht'] at h
    exact h
  refine ⟨e, fun z ↦ ?_, ha, fun z n ↦ ?_⟩
  · let b := LocalField.Laurent.powerSeriesEquivIntegers K
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := b.surjective a
      exact ⟨s x, e.injective ((hinv x).trans ha)⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := s.surjective a
      exact ⟨b x, (hinv x).symm⟩
  · apply (Galois.FiniteField.arithmetic k K).injective
    rw [← ha]
    exact (congrArg (fun x ↦ (e x).coeff n) (φ.apply_symm_apply z)).trans
      ((Galois.FiniteField.arithmetic k K).apply_symm_apply _).symm

set_option maxHeartbeats 1000000 in
/-- Laurent series coordinates on the completed field with both Frobenius actions. -/
theorem unramifiedLaurentField : UnramifiedLaurentFieldStatement.{u} := by
  intro k K _ _ _ _ _
  let F := LaurentSeries k
  let L := CompletedField F
  obtain ⟨d, hd, hdφ⟩ := unramifiedLaurentDisc k K
  obtain ⟨c, _, hc, _⟩ := completedIntegers F
  let s := d.trans c.toRingEquiv
  apply extendDisc k K L (completedFieldArithmeticFrobenius F) s
  · intro x
    change algebraMap ↥𝒪[L] L (c (d (PowerSeries.map (algebraMap k K) x))) = _
    rw [hd, c.commutes]
    rfl
  · intro x
    let σ := (exists_fixedField_arithmeticFrobenius F).choose
    change completedFieldAut F σ (algebraMap ↥𝒪[L] L (c (d x))) =
      algebraMap ↥𝒪[L] L (c (d _))
    rw [← hdφ, arithmeticFrobenius]
    exact (hc σ (d x)).symm

end Langlands.LocalGalois.Separable.UnramifiedCompletion
