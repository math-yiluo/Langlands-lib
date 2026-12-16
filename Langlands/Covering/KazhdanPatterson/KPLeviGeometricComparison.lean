import Langlands.Covering.KazhdanPatterson.KPLeviCompactClasses
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Comparison of geometric sums for a standard Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Global HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open private pow_root_scalar_mul from Langlands.Covering.KazhdanPatterson.KPTraceEllipticPower

variable {r n : ℕ} {c : ℤ} (B : BlockShape r) {K : Type} [Field K]

namespace KPLeviClass

/-- Representatives for the block scalars modulo the diagonal roots of unity. -/
abbrev relativeRoots (i : Fin B.length) (n : ℕ) (K : Type) [Field K] :=
  {a : Fin B.length → rootsOfUnity n K // a i = 1}

def splitRoots (i : Fin B.length) :
    (rootsOfUnity n K × relativeRoots B i n K) ≃ (Fin B.length → rootsOfUnity n K) where
  toFun t j := t.1 * t.2.val j
  invFun a := (a i, ⟨fun j => (a i)⁻¹ * a j, inv_mul_cancel _⟩)
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · exact (congrArg (a * ·) b.property).trans (mul_one _)
    · apply Subtype.ext
      funext j
      change (a * b.val i)⁻¹ * (a * b.val j) = _
      rw [b.property, mul_one, inv_mul_cancel_left]
  right_inv a := funext fun _ => mul_inv_cancel_left _ _

def translate (x : B.Levi K) (a : Fin B.length → rootsOfUnity n K) : B.Levi K :=
  B.blockScalarLevi K (fun j => (a j).val) * x

theorem translate_pow (x : B.Levi K) (a : Fin B.length → rootsOfUnity n K) :
    translate B x a ^ n = x ^ n := funext fun j => pow_root_scalar_mul (x j) (a j)

theorem translate_primary {x : B.Levi K} (hx : KPPrimaryLevi B x)
    (a : Fin B.length → rootsOfUnity n K) : KPPrimaryLevi B (translate B x a) :=
  fun j => (hx j).scalar_mul (a j).val

/-- A simultaneous scalar translation does not change the value, so that the
sum over all block translations is `n` times the relative sum. -/
theorem tsum_translate [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (i : Fin B.length)
    (w : KPLeviClass B K → ℂ)
    (hw : ∀ (y : B.Levi K) (a : rootsOfUnity n K), w (mk B (translate B y (fun _ => a))) = w (mk B y))
    (x : B.Levi K) :
    ∑' a : Fin B.length → rootsOfUnity n K, w (mk B (translate B x a)) =
      n * ∑' b : relativeRoots B i n K, w (mk B (translate B x b.val)) := by
  let S := rootsOfUnity n K
  have hcard : Nat.card S = n := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact (isPrimitiveRoot_of_mem_primitiveRoots hζ).card_rootsOfUnity
  let := Fintype.ofFinite (rootsOfUnity n K)
  let := Fintype.ofFinite (relativeRoots B i n K)
  rw [← (splitRoots B i).tsum_eq, tsum_fintype, Fintype.sum_prod_type, tsum_fintype]
  have h (a : rootsOfUnity n K) (b : relativeRoots B i n K) :
      w (mk B (translate B x (splitRoots B i (a, b)))) = w (mk B (translate B x b.val)) := by
    rw [← hw (translate B x b.val) a]
    unfold translate
    rw [← mul_assoc, ← map_mul]
    rfl
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    show Nat.card (rootsOfUnity n K) = n from hcard, nsmul_eq_mul]

end KPLeviClass

namespace KPTraceCoverData
open KPLeviClass
variable [NumberField K] [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
  (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "E" => C.datum.cocycle.Extension
local notation "R" => C.rationalLift.comp (B.leviEmbedding K)

/-- Invariance under the preimage of the adelic Levi and inverse coefficient
covariance of the covering orbital weight. -/
def LeviOrbitalWeight (w : E → ℂ) : Prop :=
  IsAntiGenuine (inl C.datum.cocycle) C.ε.val w ∧
  ∀ u, P u ∈ B.leviSubgroup (Adeles K) → ∀ x, w (u * x * u⁻¹) = w x

theorem LeviOrbitalWeight.good {w : E → ℂ} (hw : C.LeviOrbitalWeight B w) (x : B.Levi K)
    (hx : w (R x) ≠ 0) : C.goodLevi B x := by
  intro y hy hc
  change Commute (P y) (P (R x)) at hc
  let t := y * R x * y⁻¹ * (R x)⁻¹
  have ht : P t = 1 := by
    unfold t
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hc.eq, mul_inv_cancel_right,
      mul_inv_cancel]
  have h := (kpNumberFieldAdelicProjection_eq_one_iff C.datum t).mp ht
  have he : y * R x * y⁻¹ = inl C.datum.cocycle t.left * R x := by
    rw [← h]
    exact (inv_mul_cancel_right _ _).symm
  have hv := hw.2 y hy (R x)
  rw [he, hw.1] at hv
  have ha : (C.ε.val t.left)⁻¹ = 1 :=
    Units.ext (mul_right_cancel₀ hx (hv.trans (one_mul _).symm))
  have ha' : t.left = 1 := C.ε.property ((inv_eq_one.mp ha).trans C.ε.val.map_one.symm)
  rw [ha', map_one, one_mul] at he
  exact mul_inv_eq_iff_eq_mul.mp he

/-- Evaluate an orbital weight on the lift of a representative of a rational class. -/
def leviClassValue (w : E → ℂ) (D : KPLeviClass B K) := w (R (mk_surjective B D).choose)

theorem LeviOrbitalWeight.classValue_mk {w : E → ℂ} (hw : C.LeviOrbitalWeight B w)
    (x : B.Levi K) : C.leviClassValue B w (KPLeviClass.mk B x) = w (R x) := by
  let z := (mk_surjective B (KPLeviClass.mk B x)).choose
  have hz : KPLeviClass.mk B z = KPLeviClass.mk B x := (mk_surjective B _).choose_spec
  have hc (i : Fin B.length) : IsConj (x i) (z i) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun hz.symm i)
  choose y hy using fun i => isConj_iff.mp (hc i)
  have he : z = y * x * y⁻¹ := funext fun i => (hy i).symm
  change w (R z) = _
  rw [he, map_mul, map_mul, map_inv]
  apply hw.2
  change P (C.rationalLift (B.leviEmbedding K y)) ∈ _
  rw [WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor]
  apply (CuspidalSupport.levi_mem_iff B _).mpr
  intro i j hij
  rw [AdelicGL.rational_apply,
    (CuspidalSupport.levi_mem_iff B (B.leviEmbedding K y)).mp ⟨y, rfl⟩ i j hij, map_zero]

/-- The coefficient comparison is required only at primary roots. It forces
constancy of the linear coefficient on all their block scalar translates. -/
theorem leviGeometricComparison (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (i : Fin B.length) (a b I : KPLeviClass B K → ℂ) (W : E → ℂ)
    (hW : C.LeviOrbitalWeight B W)
    (ha : ∀ x, a (KPLeviClass.mk B x) ≠ 0 → KPPrimaryLevi B x)
    (hb : ∀ x, b (KPLeviClass.mk B x) ≠ 0 → KPPrimaryLevi B x)
    (hab : ∀ x : B.Levi K, KPPrimaryLevi B x → a (KPLeviClass.mk B x) = b (KPLeviClass.mk B (x ^ n)))
    (hI : ∀ (y : B.Levi K) (u : rootsOfUnity n K),
      I (KPLeviClass.mk B (translate B y (fun _ => u))) = I (KPLeviClass.mk B y))
    (hm : ∀ x : B.Levi K, KPPrimaryLevi B x → a (KPLeviClass.mk B x) ≠ 0 →
      ∑' t : relativeRoots B i n K, I (KPLeviClass.mk B (translate B x t.val)) = W (R (x ^ n)))
    {Ω : Set (AdelicGL K r)} (hΩ : IsCompact Ω)
    (hs : ∀ x : B.Levi K, a (KPLeviClass.mk B x) ≠ 0 → I (KPLeviClass.mk B x) ≠ 0 →
      ∃ g ∈ Ω, g.val.charpoly = (AdelicGL.rational K r (B.leviEmbedding K (x ^ n))).val.charpoly) :
    Summable (fun D => a D * I D) ∧ Summable (fun D => b D * C.leviClassValue B W D) ∧
      ∑' D, a D * I D = n * ∑' D, b D * C.leviClassValue B W D := by
  have hf : Summable (fun D => a D * I D) := summable_of_ambientPowerSupport B n hΩ
    (fun x h => hs x (left_ne_zero_of_mul h) (right_ne_zero_of_mul h))
  have hg : HasSum (fun D => (n : ℂ) * (b D * C.leviClassValue B W D)) (∑' D, a D * I D) := by
    apply C.hasSum_primaryLevi_of_power B hr h1 _ _ hf.hasSum
    · exact fun x h => ha x (left_ne_zero_of_mul h)
    · intro y h
      have hy := right_ne_zero_of_mul h
      rw [hW.classValue_mk B C y] at hy
      exact ⟨hb y (left_ne_zero_of_mul hy), hW.good B C y (right_ne_zero_of_mul hy)⟩
    · intro x hx
      have he (u : Fin B.length → rootsOfUnity n K) :
          a (KPLeviClass.mk B (translate B x u)) = a (KPLeviClass.mk B x) := by
        rw [hab _ (translate_primary B hx u), translate_pow, hab x hx]
      change ∑' u : Fin B.length → rootsOfUnity n K,
        a (KPLeviClass.mk B (translate B x u)) * I (KPLeviClass.mk B (translate B x u)) = _
      simp only [he, tsum_mul_left, tsum_translate B hζ i I hI, hW.classValue_mk B C,
        ← hab x hx]
      by_cases h : a (KPLeviClass.mk B x) = 0
      · simp [h]
      · rw [hm x hx h]
        ring
  refine ⟨hf, ?_, hg.tsum_eq.symm.trans tsum_mul_left⟩
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using hg.summable.mul_left (n : ℂ)⁻¹

end KPTraceCoverData
end Langlands.KazhdanPatterson
