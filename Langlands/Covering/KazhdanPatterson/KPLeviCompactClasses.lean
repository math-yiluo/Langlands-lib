import Langlands.Covering.KazhdanPatterson.KPLeviLocalClasses
import Langlands.TraceFormula.GeneralLinearCompactClassFiniteness
import Langlands.BaseChange.LeviClassSystem
import Langlands.BushnellKutzko.PureStratumTopNonsplitProof
import Mathlib.Algebra.Polynomial.Expand

/-! # Finiteness on the rational Levi from ambient characteristic polynomials -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open Global TraceFormula BaseChange
open scoped Classical
open private charpolyCoefficients continuous_charpolyCoefficients finite_polynomials_of_coefficients
  rational_representatives from Langlands.TraceFormula.GeneralLinearEllipticClassFinitenessProof

variable {r : ℕ} (B : BlockShape r) {F : Type*} [Field F]

private theorem finite_class_divisors (p : Polynomial F) (hp : p ≠ 0) (s : ℕ) :
    {D : ConjClasses (GeneralLinear s F) | ∃ x : GeneralLinear s F,
      ConjClasses.mk x = D ∧ x.val.charpoly ∣ p}.Finite := by
  let P := {q : Polynomial F | q.Monic ∧ q ∣ p}
  have hP : P.Finite := @Finite.of_fintype _ (Polynomial.fintypeSubtypeMonicDvd p hp)
  choose R hR using rational_representatives F s
  apply (hP.biUnion (fun q _ => (R q).finite_toSet.image ConjClasses.mk)).subset
  rintro D ⟨x, rfl, hx⟩
  obtain ⟨y, hy, a, he⟩ := hR x.val.charpoly x rfl
  refine Set.mem_iUnion₂.mpr ⟨x.val.charpoly, ⟨x.val.charpoly_monic, hx⟩, y, hy, ?_⟩
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨a⁻¹, by rw [inv_inv, he]⟩)).symm

/-- The characteristic polynomial of the ambient matrix controls only finitely
many rational classes in the Levi, including the nonsemisimple ones. -/
theorem finite_ambient_charpoly (p : Polynomial F) :
    {D : KPLeviClass B F | ∃ x : B.Levi F, mk B x = D ∧
      (B.leviEmbedding F x).val.charpoly = p}.Finite := by
  by_cases hp : p = 0
  · apply Set.finite_empty.subset
    rintro D ⟨x, _, hx⟩
    exact ((B.leviEmbedding F x).val.charpoly_monic.ne_zero (hx.trans hp)).elim
  apply (Set.Finite.pi (fun i : Fin B.length => finite_class_divisors p hp (B.size i))).subset
  rintro D ⟨x, rfl, rfl⟩ i _
  exact ⟨x i, rfl, charpoly_dvd_of_leviEmbedding B x i⟩

variable {K : Type*} [Field K] [NumberField K]

/-- Ambient characteristic polynomial support in an adelic set. -/
def ambientSupport (Ω : Set (AdelicGL K r)) : Set (KPLeviClass B K) :=
  {D | ∃ x : B.Levi K, mk B x = D ∧ ∃ g ∈ Ω, g.val.charpoly =
    (AdelicGL.rational K r (B.leviEmbedding K x)).val.charpoly}

theorem finite_ambientSupport {Ω : Set (AdelicGL K r)} (hΩ : IsCompact Ω) :
    (ambientSupport B Ω).Finite := by
  have hP := finite_polynomials_of_coefficients K r (hΩ.image (continuous_charpolyCoefficients r))
  apply (hP.biUnion (fun p _ => finite_ambient_charpoly B p)).subset
  rintro D ⟨x, rfl, g, hg, he⟩
  refine Set.mem_iUnion₂.mpr ⟨(B.leviEmbedding K x).val.charpoly,
    ⟨by simp, g, hg, ?_⟩, x, rfl, rfl⟩
  funext i
  change g.val.charpoly.coeff i = _
  rw [he]
  exact congrArg (fun p : Polynomial (Adeles K) => p.coeff i)
    (Matrix.charpoly_map (B.leviEmbedding K x).val (algebraMap K (Adeles K)))

theorem summable_of_ambientSupport {Ω : Set (AdelicGL K r)} (hΩ : IsCompact Ω)
    {f : KPLeviClass B K → ℂ} (hf : ∀ x : B.Levi K, f (mk B x) ≠ 0 →
      ∃ g ∈ Ω, g.val.charpoly = (AdelicGL.rational K r (B.leviEmbedding K x)).val.charpoly) :
    Summable f := by
  apply summable_of_hasFiniteSupport
  apply (finite_ambientSupport B hΩ).subset
  intro D hD
  obtain ⟨x, rfl⟩ := mk_surjective B D
  exact ⟨x, rfl, hf x hD⟩

open _root_.Polynomial

/-- Finite fibres for powers on all rational Levi classes. -/
theorem finite_power_fiber (n : ℕ) [NeZero n] (D : KPLeviClass B F) :
    (power B n ⁻¹' {D}).Finite := by
  obtain ⟨y, rfl⟩ := mk_surjective B D
  let P (i : Fin B.length) := expand F n (y i).val.charpoly
  have hp (i : Fin B.length) : P i ≠ 0 :=
    (expand_ne_zero (NeZero.pos n)).mpr (y i).val.charpoly_monic.ne_zero
  apply (Set.Finite.pi (fun i : Fin B.length => finite_class_divisors
    (P i ^ Fintype.card (Fin (B.size i))) (pow_ne_zero _ (hp i)) (B.size i))).subset
  intro D hD i _
  obtain ⟨x, rfl⟩ := mk_surjective B D
  have he : IsConj (x i ^ n) (y i) := ConjClasses.mk_eq_mk_iff_isConj.mp
    (congrFun (show power B n (mk B x) = mk B y from hD) i)
  refine ⟨x i, rfl, BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero (x i).val _ ?_⟩
  obtain ⟨a, ha⟩ := isConj_iff.mp he
  have heq : (y i).val.charpoly = ((x i).val ^ n).charpoly := by
    rw [← ha, ← Units.val_pow_eq_pow_val]
    simpa only [inv_inv] using charpoly_conj a⁻¹ (x i ^ n)
  unfold P
  rw [expand_eq_comp_X_pow, aeval_comp, map_pow, aeval_X, heq, Matrix.aeval_self_charpoly]

theorem finite_preimage_power (n : ℕ) [NeZero n] {S : Set (KPLeviClass B F)} (h : S.Finite) :
    (power B n ⁻¹' S).Finite := by
  apply (h.biUnion (fun D _ => finite_power_fiber B n D)).subset
  exact fun D hD => Set.mem_iUnion₂.mpr ⟨power B n D, hD, rfl⟩

/-- A compact constraint on the ambient characteristic polynomial of the
power suffices for absolute convergence of the original class sum. -/
theorem summable_of_ambientPowerSupport (n : ℕ) [NeZero n] {Ω : Set (AdelicGL K r)}
    (hΩ : IsCompact Ω) {f : KPLeviClass B K → ℂ} (hf : ∀ x : B.Levi K, f (mk B x) ≠ 0 →
      ∃ g ∈ Ω, g.val.charpoly = (AdelicGL.rational K r (B.leviEmbedding K (x ^ n))).val.charpoly) :
    Summable f := by
  apply summable_of_hasFiniteSupport
  apply (finite_preimage_power B n (finite_ambientSupport B hΩ)).subset
  intro D hD
  obtain ⟨x, rfl⟩ := mk_surjective B D
  exact ⟨x ^ n, rfl, hf x hD⟩

end Langlands.KazhdanPatterson.KPLeviClass
