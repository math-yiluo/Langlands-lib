import Langlands.Covering.KazhdanPatterson.KPRationalClassWeight

/-! # Coefficient detection from the full geometric sums -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter
open BaseChange Global TraceFormula QuotientIntegration Covering.CentralCover KPLeviClass
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n] {B : BlockShape r}
  {hζ : (primitiveRoots n K).Nonempty}
local notation "V" => KTheory.NumberFieldPlace K
local notation "U" => unipotentIndex B K
local notation "P" => centralPowerIndex B n (Set.univ : Set V)

namespace KPTraceCoverData

/-- A pair of Levi contributions with descent, comparison below ambient
dimension, and split matching where the ordinary coefficient is nonzero. -/
structure DescendedLeviTerm (C : KPTraceCoverData hζ r c) (S : Set (KTheory.NumberFieldPlace K)) where
  B : BlockShape r
  i : Fin B.length
  a : KPLeviClass B K → ℂ
  b : KPLeviClass B K → ℂ
  descent : C.CoefficientDescent B S a b
  smaller : descent.SmallerComparison
  I : KPLeviClass B K → ℂ
  W : C.datum.cocycle.Extension → ℂ
  covariance : C.LeviOrbitalWeight B W
  split : ∀ x : B.Levi K, KPPrimaryLevi B x → a (KPLeviClass.mk B x) ≠ 0 →
    HasSplitMatch n x I (W (C.rationalLift (B.leviEmbedding K (x ^ n))))
  Ω : Set (AdelicGL K r)
  compact : IsCompact Ω
  support : ∀ x : B.Levi K, a (KPLeviClass.mk B x) ≠ 0 → I (KPLeviClass.mk B x) ≠ 0 →
    ∃ g ∈ Ω, g.val.charpoly = (AdelicGL.rational K r (B.leviEmbedding K (x ^ n))).val.charpoly

variable {C : KPTraceCoverData hζ r c} {S : Set (KTheory.NumberFieldPlace K)}
namespace DescendedLeviTerm
variable (T : C.DescendedLeviTerm S)

def linear : ℂ := ∑' t, T.a t * T.I t

def covered : ℂ := ∑' t, T.b t * C.leviClassValue T.B T.W t

/-- Insert the remaining coefficient comparison, which is vacuous for a proper Levi. -/
def toSplit (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hu : T.B.length = 1 → ∀ i : unipotentIndex T.B K, T.a i.val = T.b i.val) : C.SplitLeviTerm where
  B := T.B
  i := T.i
  a := T.a
  b := T.b
  I := T.I
  W := T.W
  covariance := T.covariance
  primary := fun _ ha => (T.descent.support ha).primary T.B S
  primary_pow := fun _ hb => (T.descent.support_cover hb).primary T.B S
  coeff := fun _ hx => T.descent.compare_of_smaller hr h1 hu T.smaller hx
  split := T.split
  Ω := T.Ω
  compact := T.compact
  support := T.support

theorem proper (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hp : T.B.length ≠ 1) :
    T.linear = n * T.covered :=
  ((T.toSplit hr h1 (fun h => (hp h).elim)).comparison hr h1).2.2

end DescendedLeviTerm

/-- Agreement of geometric distributions with common proper Levi factors.
The two full-group weights are the same function on powers and on classes. -/
def GeometricAgreement (C : KPTraceCoverData hζ r c) (S : Set (KTheory.NumberFieldPlace K))
    (a b F : KPLeviClass B K → ℂ) : Prop :=
  ∃ (m : ℕ) (T : Fin m → C.DescendedLeviTerm S) (w : Fin m → ℂ),
    (∀ j, (T j).B.length ≠ 1) ∧
    (∑' t, a t * F (power B n t)) + ∑ j, w j * (T j).linear =
      n * ((∑' t, b t * F t) + ∑ j, w j * (T j).covered)

theorem GeometricAgreement.full {a b F : KPLeviClass B K → ℂ} (h : C.GeometricAgreement S a b F)
    (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) :
    ∑' t, a t * F (power B n t) = n * ∑' t, b t * F t := by
  obtain ⟨m,T,w,hp,he⟩ := h
  rw [mul_add, Finset.mul_sum] at he
  have hsum : ∑ j, w j * (T j).linear = ∑ j, (n : ℂ) * (w j * (T j).covered) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(T j).proper hr h1 (hp j), mul_left_comm]
  rw [hsum] at he
  exact add_right_cancel he

/-- Isolate a unipotent index using a class function that vanishes on all
other classes in the central remainder. -/
theorem CoefficientDescent.eq_at_unipotent {a b F : KPLeviClass B K → ℂ}
    (D : C.CoefficientDescent B S a b) (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) (hind : D.SmallerComparison) (hp : OnPowers n F)
    (hs : (Function.support F).Finite) (h : C.GeometricAgreement S a b F) (j : U)
    (hj : F (j.central n).val ≠ 0) (hz : ∀ i : P, i ≠ j.central n → F i.val = 0) :
    a j.val = b j.val := by
  have hd := D.power_difference hr h1 hB hind hp hs
  rw [h.full hr h1, sub_self, tsum_eq_single (j.central n)] at hd
  · rw [j.linear_central D h1] at hd
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hz' := (mul_eq_zero.mp hd.symm).resolve_left hn'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hj)).symm
  · intro i hi
    rw [hz i hi, mul_zero]

variable (C) (B)
local notation "E" => C.datum.cocycle.Extension
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "Y" => fun i : P => C.rationalLift (B.leviEmbedding K ((centralPowerIndex.rep i) ^ n))
local notation "p" => kpNumberFieldAdelicProjection C.datum

/-- A contributing rational class is a power whose projected conjugacy class
meets the projected support of the test. -/
def PowerOrbitalSupport (f : E → ℂ) (F : KPLeviClass B K → ℂ) : Prop :=
  ∀ t, F t ≠ 0 → ∃ x : B.Levi K, KPLeviClass.mk B (x ^ n) = t ∧
    ∃ g, f g ≠ 0 ∧ IsConj (AdelicGL.rational K r (B.leviEmbedding K (x ^ n))) (p g)

theorem PowerOrbitalSupport.finite {f : E → ℂ} {F : KPLeviClass B K → ℂ}
    (h : C.PowerOrbitalSupport B f F)
    (ht : letI := C.topology; letI := C.datum.adelicTopology; HasCompactSupport f) :
    (Function.support F).Finite := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  have hc := kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj
  apply (finite_ambientSupport B ((show IsCompact (tsupport f) from ht).image hc)).subset
  intro t ht'
  obtain ⟨x,rfl,g,hg,he⟩ := h t ht'
  obtain ⟨y,hy⟩ := isConj_iff.mp he
  refine ⟨x ^ n,rfl,p g,⟨g,subset_tsupport f hg,rfl⟩,?_⟩
  rw [← hy]
  simpa only [inv_inv] using charpoly_conj y⁻¹ (AdelicGL.rational K r (B.leviEmbedding K (x ^ n)))

/-- An isolating class function for each unipotent suffices. They need only
exist eventually for each individual index. -/
theorem eventually_compare_of_isolation (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) (a b : Finset V → KPLeviClass B K → ℂ)
    (h : ∀ j : U, ∀ᶠ S : Finset V in atTop, ∃ F : KPLeviClass B K → ℂ,
      OnPowers n F ∧ (Function.support F).Finite ∧ C.GeometricAgreement S (a S) (b S) F ∧
      F (j.central n).val ≠ 0 ∧ ∀ i : P, i ≠ j.central n → F i.val = 0) :
    ∀ᶠ S : Finset V in atTop, ∀ D : C.CoefficientDescent B S (a S) (b S),
      D.SmallerComparison →
      ∀ x, KPPrimaryLevi B x → a S (KPLeviClass.mk B x) = b S (KPLeviClass.mk B (x ^ n)) := by
  filter_upwards [eventually_all.mpr h] with S hs
  intro D hind x hx
  refine D.compare_of_smaller hr h1 (fun _ j => ?_) hind hx
  obtain ⟨F,hp,hf,hg,hj,hz⟩ := hs j
  exact D.eq_at_unipotent hr h1 hB hind hp hf hg j hj hz

/-- For each fixed smooth anti-genuine test one may enlarge the set of
places depending on that test. The normalization of its central orbital
integrals may depend on the set and the test. -/
theorem eventually_compare_of_geometricAgreement (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) (a b : Finset V → KPLeviClass B K → ℂ) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) i)))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) i) id))) →
      (∀ f, kpTraceAntiGenuine κ C.ε f → IsCoverTestFunction π f →
        ∀ᶠ S : Finset V in atTop, C.HasOutsideUnit S f →
          ∃ (F : KPLeviClass B K → ℂ) (z : P → ℂ), C.PowerOrbitalSupport B f F ∧
            (∀ j : U, z (j.central n) ≠ 0) ∧
            (∀ i : P, F i.val = z i * orbitalIntegral ((Y) i) (ν i) f) ∧
            C.GeometricAgreement S (a S) (b S) F) →
      ∀ᶠ S : Finset V in atTop, ∀ D : C.CoefficientDescent B S (a S) (b S),
        D.SmallerComparison →
        ∀ x, KPPrimaryLevi B x → a S (KPLeviClass.mk B x) = b S (KPLeviClass.mk B (x ^ n)) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace E := borel E
  intro ν hn hf hg
  obtain ⟨f,h⟩ := C.exists_central_dual_tests B hr h1 hB ν hn hf
  obtain ⟨_,ht⟩ := h.exists
  apply C.eventually_compare_of_isolation B hr h1 hB a b
  intro j
  filter_upwards [h, hg (f j) (ht j).1 (ht j).2.1] with S hs he
  obtain ⟨_,htest,hu,ho⟩ := hs j
  obtain ⟨F,z,hF,hz,hval,hagree⟩ := he hu
  have hp : OnPowers n F := fun t ht => (hF t ht).imp fun _ hh => hh.1
  have hfin : (Function.support F).Finite := PowerOrbitalSupport.finite (B := B) (C := C) hF htest.2.1
  refine ⟨F,hp,hfin,hagree,?_,?_⟩
  · rw [hval, ho, ite_eq_left rfl, mul_one]
    exact hz j
  · intro i hi
    rw [hval, ho, ite_eq_right (Ne.symm hi), mul_zero]

end KPTraceCoverData
end Langlands.KazhdanPatterson
