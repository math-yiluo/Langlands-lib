import Langlands.Covering.KazhdanPatterson.KPLeviFullBlockFactor
import Langlands.Covering.KazhdanPatterson.KPLeviFactorHecke

/-! # The Levi parameter from a genuine discrete inducing summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Global GeneralLinear NumberField IsDedekindDomain KTheory Langlands.Analysis
open Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}

namespace KPTraceCoverData
variable (C : KPTraceCoverData hζ (r+1) c) (B : BlockShape (r+1))
  (Y : ∀ i, KPTraceCoverData hζ (B.size i) c)
local notation "P" => kpNumberFieldAdelicProjection C.datum

/-- Include the entire lower rank cover into the Levi through its covered block. -/
def fullBlockInclusion (i : Fin B.length) : (Y i).datum.cocycle.Extension →* coveredLevi P B :=
  (coveredBlock P B i).subtype.comp (C.fullBlockEquiv B Y (Nat.succ_pos r) i).toMonoidHom

theorem fullBlockInclusion_power (i : Fin B.length) :
    (C.fullBlockInclusion B Y i).comp (Y i).idelePower.subtype =
      (C.powerBlockInclusion B i).comp (C.idelePowerBlockEquiv B Y (Nat.succ_pos r) i).toMonoidHom :=
  MonoidHom.ext fun x => congrArg (coveredBlock P B i).subtype
    (C.fullBlockEquiv_idelePower B Y (Nat.succ_pos r) i x)

theorem factor_fullBlockInclusion (i : Fin B.length)
    (hc : Int.gcd (n : ℤ) ((B.size i : ℤ) * (1+2*c) - 1) = 1) :
    IsCentralizerFactor (C.fullBlockInclusion B Y i) := by
  let e := C.fullBlockEquiv B Y (Nat.succ_pos r) i
  have hf : IsCentralizerFactor e.toMonoidHom := by
    intro m
    exact ⟨1,fun _ => Commute.one_left _,e.symm m,by simp⟩
  exact (C.fullBlockFactor B (Nat.succ_pos r) i hc).comp hf

theorem continuous_fullBlockInclusion (i : Fin B.length) :
    letI := C.topology
    letI := (Y i).topology
    letI := C.datum.adelicTopology
    letI := (Y i).datum.adelicTopology
    Continuous (C.fullBlockInclusion B Y i) := by
  let := C.topology
  let := (Y i).topology
  let := C.datum.adelicTopology
  let := (Y i).datum.adelicTopology
  exact continuous_subtype_val.comp (C.continuous_fullBlockEquiv B Y (Nat.succ_pos r) i)

theorem fullBlockInclusion_inl (i : Fin B.length) (a : rootsOfUnity n K) :
    C.fullBlockInclusion B Y i (inl (Y i).datum.cocycle a) =
      coveredLeviCoefficient P B (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum) a :=
  congrArg (coveredBlock P B i).subtype (C.fullBlockEquiv_inl B Y (Nat.succ_pos r) i a)

namespace LeviSummand
theorem action_coefficient {C : KPTraceCoverData hζ (r+1) c} {B : BlockShape (r+1)} {Q : C.LeviQuotientData B} (S : C.LeviSummand B Q)
    (a : rootsOfUnity n K) (x : S.val) :
    S.action (coveredLeviCoefficient (kpNumberFieldAdelicProjection C.datum) B
      (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum) a) x = (C.ε.val a : ℂ) • x :=
  Subtype.ext (S.property.2 a x.val x.property)

variable {C} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  (X : ∀ i, KPTraceCoverData hζ (l i + 1) c)
  {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)

/-- The full lower rank cover acts as a genuine factor on the summand when the
coefficient character agrees and the block scalar commutator exponent is a unit. -/
theorem genuineFactor (i : Fin k) (hε : (X i).ε = C.ε)
    (hc : Int.gcd (n : ℤ) (((l i + 1 : ℕ) : ℤ) * (1+2*c) - 1) = 1) :
    (X i).IsGenuineFactor S.action (C.fullBlockInclusion (kpLeviShape l hs) X i) := by
  let := C.topology
  let := (X i).topology
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  exact ⟨C.factor_fullBlockInclusion (kpLeviShape l hs) X i hc,fun x =>
    (S.continuous_action x).comp (C.continuous_fullBlockInclusion (kpLeviShape l hs) X i),
    fun a x => (congrArg (fun g => S.action g x) (C.fullBlockInclusion_inl (kpLeviShape l hs) X i a)).trans
      ((S.action_coefficient a x).trans (congrArg (fun e : FaithfulCoefficientCharacter (rootsOfUnity n K) =>
        (e.val a : ℂ) • x) hε.symm))⟩

/-- The two arithmetic conditions in Assumption One give all the required
bounds on Hecke compressions in higher-rank blocks. -/
theorem blockHeckeBounds
    (h1 : KPMezoAssumptionOne n (r+1) c) : S.HasBlockHeckeBounds (fun i => C.inRank (l i+1)) := by
  have := S.completeSpace
  have := S.nontrivial
  exact fun i hi =>
    have hle : l i + 1 ≤ r+1 :=
      (Finset.single_le_sum (f := fun j => l j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have har := h1 (l i+1) (Nat.succ_lt_succ hi) hle
    let X := fun j => C.inRank (l j+1)
    have hj := S.genuineFactor X i (C.inRank_ε (l i+1)) har.2
    have h := (X i).powerHecke_of_factor (ρ := S.action) S.norm_action S.irreducible_action hj har.1
    Eq.mp (congrArg ((X i).HasPowerHeckeBounds S.action S.norm_action)
      (C.fullBlockInclusion_power (kpLeviShape l hs) X i)) h

end LeviSummand
end KPTraceCoverData

/-- A genuine discrete Levi summand inducing the given parameters at almost
all tame places supplies the proper Levi parameter. -/
theorem KPLeviParameter.of_leviSummand [CompactSpace (AdeleQuotient K)]
    {C : KPTraceCoverData hζ (r+1) c} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
    {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (S : C.LeviSummand (kpLeviShape l hs) Q) (hl : S.Induces V u) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u :=
  .of_blockHecke h1 hk e he Q S hl _ (S.blockHeckeBounds h1)

end Langlands.KazhdanPatterson
