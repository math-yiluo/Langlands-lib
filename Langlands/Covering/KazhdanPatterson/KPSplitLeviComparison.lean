import Langlands.Covering.KazhdanPatterson.KPSplitOrbitalTerm
import Langlands.Covering.KazhdanPatterson.KPLeviWordComparison

/-! # From split geometric terms to the corrected word comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open Global KPLeviClass
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty}

namespace KPTraceCoverData

/-- Data for the two contributions of one standard Levi. The local splittings
are required only where the ordinary coefficient is nonzero. -/
structure SplitLeviTerm (C : KPTraceCoverData hζ r c) where
  B : BlockShape r
  i : Fin B.length
  a : KPLeviClass B K → ℂ
  b : KPLeviClass B K → ℂ
  I : KPLeviClass B K → ℂ
  W : C.datum.cocycle.Extension → ℂ
  covariance : C.LeviOrbitalWeight B W
  primary : ∀ x, a (KPLeviClass.mk B x) ≠ 0 → KPPrimaryLevi B x
  primary_pow : ∀ x, b (KPLeviClass.mk B x) ≠ 0 → KPPrimaryLevi B x
  coeff : ∀ x : B.Levi K, KPPrimaryLevi B x → a (KPLeviClass.mk B x) = b (KPLeviClass.mk B (x ^ n))
  split : ∀ x : B.Levi K, KPPrimaryLevi B x → a (KPLeviClass.mk B x) ≠ 0 →
    HasSplitMatch n x I (W (C.rationalLift (B.leviEmbedding K (x ^ n))))
  Ω : Set (AdelicGL K r)
  compact : IsCompact Ω
  support : ∀ x : B.Levi K, a (KPLeviClass.mk B x) ≠ 0 → I (KPLeviClass.mk B x) ≠ 0 →
    ∃ g ∈ Ω, g.val.charpoly = (AdelicGL.rational K r (B.leviEmbedding K (x ^ n))).val.charpoly

namespace SplitLeviTerm
variable {C : KPTraceCoverData hζ r c} (T : C.SplitLeviTerm)

theorem coeff_translate (x : T.B.Levi K) (u : Fin T.B.length → rootsOfUnity n K) :
    T.a (KPLeviClass.mk T.B (translate T.B x u)) = T.a (KPLeviClass.mk T.B x) := by
  by_cases hx : KPPrimaryLevi T.B x
  · rw [T.coeff _ (translate_primary T.B hx u), translate_pow, T.coeff x hx]
  have h : T.a (KPLeviClass.mk T.B x) = 0 := Classical.byContradiction fun ha => hx (T.primary x ha)
  rw [h]
  by_contra ha
  have ht := translate_primary T.B (T.primary _ ha) (fun j => (u j)⁻¹)
  apply hx
  unfold KPLeviClass.translate at ht
  rw [← mul_assoc, ← map_mul] at ht
  have he : (fun j => ((u j)⁻¹).val) * (fun j => (u j).val) = (1 : Fin T.B.length → Kˣ) := by
    funext j
    exact inv_mul_cancel (u j).val
  rwa [he, map_one, one_mul] at ht

def linear : ℂ := ∑' D, T.a D * T.I D

def covered : ℂ := ∑' D, T.b D * C.leviClassValue T.B T.W D

/-- Zeroing the orbital value off coefficient support gives the diagonal
invariance needed in the comparison of class sums without any extra hypotheses. -/
theorem comparison (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) :
    Summable (fun D => T.a D * T.I D) ∧
    Summable (fun D => T.b D * C.leviClassValue T.B T.W D) ∧ T.linear = n * T.covered := by
  let J := fun D => if T.a D = 0 then 0 else T.I D
  have hJ (x : T.B.Levi K) (z : rootsOfUnity n K) :
      J (KPLeviClass.mk T.B (translate T.B x (fun _ => z))) = J (KPLeviClass.mk T.B x) := by
    simp only [J, T.coeff_translate]
    by_cases h : T.a (KPLeviClass.mk T.B x) = 0
    · rw [ite_eq_left h, ite_eq_left h]
    rw [ite_eq_right h, ite_eq_right h]
    exact (T.split x (T.primary x h) h).diagonal hζ z
  have he : (fun D => T.a D * J D) = (fun D => T.a D * T.I D) := by
    funext D
    by_cases h : T.a D = 0 <;> simp [J, h]
  have hc := C.leviGeometricComparison T.B hr h1 T.i T.a T.b J T.W T.covariance T.primary
    T.primary_pow T.coeff hJ (fun x hx ha => by
      simp only [J, T.coeff_translate, ite_eq_right ha]
      exact (T.split x hx ha).relative hζ T.i) T.compact (fun x ha hi =>
        T.support x ha (by simpa only [J, ite_eq_right ha] using hi))
  rw [he] at hc
  exact hc

end SplitLeviTerm
end KPTraceCoverData

variable [CompactSpace (AdeleQuotient K)] {V : Finset (Global.FinitePlace K)}
local notation "Word" => List ({v // v ∉ V} × Fin (r+2) × Bool)

/-- The geometric expansions may use different sets of Levi contributions
for different words. The correction families are fixed for all words. -/
theorem KPGenuineBlockIdentity.of_splitLevi (C : KPTraceCoverData hζ (r+1) c)
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    {a : ℂ} {L T : Word → ℂ} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (b : ι → ℂ) (d : κ → ℂ) (G : ι → Word → ℂ) (H : κ → Word → ℂ)
    (hg : ∀ i ∈ s, KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r (G i))
    (hh : ∀ j ∈ t, KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r (H j))
    (m : Word → ℕ) (w : ∀ l, Fin (m l) → ℂ) (D : ∀ l, Fin (m l) → C.SplitLeviTerm)
    (hL : ∀ l, L l + ∑ j ∈ t, d j * H j l = ∑ k, w l k * (D l k).linear)
    (hT : ∀ l, T l + ∑ i ∈ s, b i * G i l = (a * n) * ∑ k, w l k * (D l k).covered) :
    KPGenuineBlockIdentity hζ c V r a L T := by
  refine KPGenuineBlockIdentity.of_levi s t b d G H hg hh fun l => ?_
  rw [hL, hT, mul_assoc, Finset.mul_sum (a := (n : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [((D l k).comparison (by omega) h1).2.2, mul_left_comm]

end Langlands.KazhdanPatterson
