import Langlands.Covering.KazhdanPatterson.KPTameEllipticCoordinates
import Langlands.Covering.KazhdanPatterson.KPTameIntegralRestriction
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanSupport
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Langlands.JacquetLanglands.DivisionMatching
import Langlands.BaseChange.Norm

/-! # Restriction of scalars for elliptic Jordan decompositions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (IsUniformizingElement)
open GeneralLinearGroup (integralSubgroup)
open ValuativeRel BaseChange CharZeroLocalField JacquetLanglands _root_.Matrix
open private jordan_conj from Langlands.Covering.KazhdanPatterson.KPIntegralJordanSupport

/-- To check a simultaneous integral conjugacy invariant of the pair consisting
of an elliptic matrix and its principal part, it suffices to check the pair
in integral restriction of scalars coordinates for a radical extension. -/
def KPTameEllipticRestriction (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n] : Prop :=
  (primitiveRoots n F).Nonempty → ∀ (x : Fˣ) (P : ∀ r, GeneralLinear r F → GeneralLinear r F → Prop),
    (∀ r g u, ∀ k ∈ integralSubgroup (Fin r) (valuation F).integer,
      P r (k * g * k⁻¹) (k * u * k⁻¹) → P r g u) →
    (∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
      [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
      [(valuation F).HasExtension (valuation E)],
      Nonempty (ClassFieldTheory.Local.KummerNorm.radicalField F n (x : F) ≃ₐ[F] E) →
      (∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π)) →
      ∀ (y : Eˣ), Algebra.adjoin F {(y : E)} = ⊤ → (y : E) ^ n = algebraMap F E x →
      ∀ a : ℕ, valuation F (a : F) = 1 → (y : E) ^ a = 1 →
      let d := Module.finrank F E
      ∀ b : Module.Basis (Fin d) F E,
        (∀ w : E, valuation E w ≤ 1 ↔ ∀ i, valuation F (b.repr w i) ≤ 1) →
      ∀ m : ℕ, 0 < m → ∀ z : GeneralLinear m E, z ∈ integralSubgroup (Fin m) (valuation E).integer →
      let s := restrictionEmbedding b m (scalar y)
      let u := restrictionEmbedding b m z
      let g := s * u
      IsTopologicalJordanDecomposition (residueChar F) g s u →
      s ∈ integralSubgroup (Fin (m * d)) (valuation F).integer →
      IsRegularElliptic g → IsRegularSemisimple (g ^ n) → IsRegularSemisimple u →
      (∃ e : GeneralLinear m E ≃ₜ* glCentralizer s,
        (∀ w, (e w).val = restrictionEmbedding b m w) ∧
        (∀ w, (e w).val ∈ integralSubgroup (Fin (m * d)) (valuation F).integer ↔
          w ∈ integralSubgroup (Fin m) (valuation E).integer)) → P (m * d) g u) →
    ∀ r, 0 < r → ∀ g s u : GeneralLinear r F,
      IsTopologicalJordanDecomposition (residueChar F) g s u →
      s ∈ integralSubgroup (Fin r) (valuation F).integer →
      u ∈ integralSubgroup (Fin r) (valuation F).integer →
      IsRegularElliptic g → IsRegularSemisimple (g ^ n) → IsRegularSemisimple u →
      s.val ^ n = algebraMap F _ x → P r g u

private theorem conj_coordinates {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {r : ℕ} (s k : GeneralLinear r F) :
    ∃ e : glCentralizer s ≃ₜ* glCentralizer (k * s * k⁻¹), ∀ w, (e w).val = k * w.val * k⁻¹ := by
  have h : ∀ t v : GeneralLinear r F, v = t⁻¹ →
      ∃ e : glCentralizer s ≃ₜ* glCentralizer (v * s * t),
      ∀ w, (e w).val = v * w.val * t := by
    rintro t _ rfl
    exact ⟨TraceFormula.twistedCentralizerConj (MonoidHom.id _) t s, fun _ => rfl⟩
  exact h k⁻¹ k (inv_inv k).symm

set_option maxHeartbeats 1500000 in
theorem kpTameEllipticRestriction {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} [NeZero n] : KPTameEllipticRestriction F n := by
  intro hζ x P hc hp r hr g s u h hs hu hell hgn hur hx
  obtain ⟨a, ha, hpa, hsa⟩ := h.2.2.1
  have hva := valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hpa)
  have hg : g ∈ glCentralizer s := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff, h.1]
    exact ((Commute.refl s).mul_left h.2.1.symm).eq
  obtain ⟨E, _, _, _, _, _, _, _, m, hm, y, e, f, rfl, hy, hya, hyn, hrad, hπ,
    hes, heK, hef, hfK⟩ := kpTameEllipticCoordinates hr hζ g s hell hg hs a hva hsa x hx
  obtain ⟨b, hb, hres⟩ := kpTameIntegralRestriction (F := F) (E := E)
  obtain ⟨k, hk, hkres⟩ := hres m e heK
  let Y := Units.mk0 y (show y ≠ 0 from fun heq => by
    rw [heq, zero_pow ha.ne'] at hya
    exact zero_ne_one hya)
  have hs' : k * s * k⁻¹ = restrictionEmbedding b m (scalar Y) := by
    apply hkres
    intro v
    change e (s.val *ᵥ v) = (algebraMap E _ y) *ᵥ e v
    rw [hes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have huC : u ∈ glCentralizer s := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact h.2.1.symm.eq
  let z := f ⟨u, huC⟩
  have hu' : k * u * k⁻¹ = restrictionEmbedding b m z := hkres _ _ (hef ⟨u, huC⟩)
  have hg' : k * g * k⁻¹ = restrictionEmbedding b m (scalar Y) * restrictionEmbedding b m z := by
    rw [← MulAut.conj_apply, h.1, map_mul, MulAut.conj_apply, MulAut.conj_apply, hs', hu']
  let K := integralSubgroup (Fin (m * Module.finrank F E)) (valuation F).integer
  have hK (w) : k * w * k⁻¹ ∈ K ↔ w ∈ K := by
    rw [K.mul_mem_cancel_right (K.inv_mem hk), K.mul_mem_cancel_left hk]
  apply hc _ _ _ k hk
  rw [hg', hu']
  have hj := jordan_conj h k
  rw [MulAut.conj_apply, MulAut.conj_apply, MulAut.conj_apply, hg', hs', hu'] at hj
  refine hp E hrad hπ Y hy hyn a hva hya b hb m hm z ((hfK ⟨u, huC⟩).mp hu) hj ?_ ?_ ?_ ?_ ?_
  · rw [← hs']; exact (hK s).mpr hs
  · rw [← hg']
    simpa only [inv_inv] using (JacquetLanglands.isRegularElliptic_conj_iff k⁻¹ g).mpr hell
  · rw [← hg', ← MulAut.conj_apply, ← map_pow, MulAut.conj_apply]
    simpa only [inv_inv] using (isRegularSemisimple_conj_iff k⁻¹ _).mpr hgn
  · rw [← hu']
    simpa only [inv_inv] using (isRegularSemisimple_conj_iff k⁻¹ _).mpr hur
  · have hex := conj_coordinates s k
    rw [hs'] at hex
    obtain ⟨t, ht⟩ := hex
    refine ⟨f.symm.trans t, ?_, ?_⟩
    · intro w
      change (t (f.symm w)).val = _
      rw [ht]
      exact hkres _ _ (by simpa only [f.apply_symm_apply] using hef (f.symm w))
    · intro w
      change (t (f.symm w)).val ∈ K ↔ _
      rw [ht, hK, hfK, f.apply_symm_apply]

end Langlands.KazhdanPatterson
