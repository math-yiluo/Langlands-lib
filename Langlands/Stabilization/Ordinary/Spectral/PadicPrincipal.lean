import Langlands.Stabilization.Ordinary.Spectral.PadicInvariant
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.TestFamilies

/-! Stable orbital sums in the remaining rows of the p-adic comparison. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 240000

open Finset Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w r i b e z j d

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} (R : StableSource X)

/-- One stable class, with the same total coefficient over every
rational orbit. A rational orbit can be represented several times. -/
structure StableCoefficients (r : Regular X.α →₀ ℂ) where
  p : Regular X.α
  c : ℂ
  support : ∀ q ∈ r.support, geometricConjugate X.α p.val q.val
  mass : ∀ t ∈ (R.classes p).reps,
    (∑ q ∈ r.support.filter (fun q =>
      (rationalTwist X.α).IsConjugate ⊤ t.val q.val), r q) = c

namespace StableCoefficients

variable {R} {r : Regular X.α →₀ ℂ} (C : StableCoefficients R r)

private theorem unique {t s q : Regular X.α}
    (ht : t ∈ (R.classes C.p).reps) (hs : s ∈ (R.classes C.p).reps)
    (h : (rationalTwist X.α).IsConjugate ⊤ t.val q.val)
    (k : (rationalTwist X.α).IsConjugate ⊤ s.val q.val) : t = s := by
  obtain ⟨x,_,hx⟩ := h
  obtain ⟨y,_,hy⟩ := k
  apply (R.classes C.p).unique t ht s hs (x * y⁻¹)
  rw [TwistedSpace.conj_mul, hx, ← hy, ← TwistedSpace.conj_mul, mul_inv_cancel,
    TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]

/-- A constant row on any transversal of the given stable class. -/
def of_representatives (R : StableSource X) (p : Regular X.α)
    (U : StableRepresentatives X.α p) (c : ℂ) :
    StableCoefficients R (∑ q ∈ U.reps, Finsupp.single q c) := by
  let row : Regular X.α →₀ ℂ := ∑ q ∈ U.reps, Finsupp.single q c
  have value (q : Regular X.α) : row q = if q ∈ U.reps then c else 0 := by
    simp [row, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hs : row.support ⊆ U.reps := by
    intro q hq
    by_contra h
    exact (Finsupp.mem_support_iff.mp hq) ((value q).trans (ite_eq_right h))
  refine ⟨p,c,fun q hq => U.stable q (hs hq), ?_⟩
  intro t ht
  obtain ⟨s,hsu,x,hx⟩ := U.covers _ ((R.classes p).stable t ht)
  by_cases hc : c = 0
  · simp [hc]
  have hv : row s = c := (value s).trans (ite_eq_left hsu)
  have rev : (rationalTwist X.α).conj x⁻¹ t.val = s.val := by
    rw [← hx, ← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj,
      inv_one, TwistedSpace.one_left, TwistedSpace.right_one]
  refine (sum_eq_single_of_mem s (mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (hv.trans_ne hc),x⁻¹,Subgroup.mem_top _,rev⟩) ?_).trans hv
  intro q hq hn
  obtain ⟨hq,y,_,hy⟩ := mem_filter.mp hq
  exact (hn (U.unique s hsu q (hs hq) (x * y)
    (by rw [TwistedSpace.conj_mul, hx, hy])).symm).elim

theorem evaluate (f : HarmonicAnalysis.SchwartzBruhat (rationalPoints X.G)) :
    Finsupp.linearCombination ℂ (X.D.normalized X.d) r f =
      C.c * stableRow X.tests (sourceRows X R) C.p (X.tests.classOf f) := by
  let T := (R.classes C.p).reps
  have chooseRep (q : Regular X.α) : ∃ t, q ∈ r.support →
      t ∈ T ∧ (rationalTwist X.α).IsConjugate ⊤ t.val q.val := by
    by_cases hq : q ∈ r.support
    · obtain ⟨t,ht,x,hx⟩ := (R.classes C.p).covers q.val (C.support q hq)
      exact ⟨t,fun _ => ⟨ht,x,Subgroup.mem_top _,hx⟩⟩
    · exact ⟨q,fun h => (hq h).elim⟩
  choose rep hrep using chooseRep
  have hm (q) (hq : q ∈ r.support) : rep q ∈ T := (hrep q hq).1
  refine Eq.trans ?_ (congrArg (C.c * ·) (((sourceStabilityLaws X X).2.1 R C.p).2 f).symm)
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum, LinearMap.sum_apply, ← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hmass : (∑ q ∈ r.support.filter (fun q => rep q = t), r q) = C.c := by
    refine Eq.trans ?_ (C.mass t ht)
    refine sum_congr (filter_congr ?_) fun _ _ => rfl
    intro q hq
    exact ⟨fun h => h ▸ (hrep q hq).2, fun h => C.unique (hm q hq) ht (hrep q hq).2 h⟩
  rw [← hmass, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  obtain ⟨g,_,hg⟩ := (hrep q hq).2
  rw [he] at hg
  have ho := (Source.index_normalized_conj R.coherent orbitalCharacter X.d t q g hg).2
  simp only [R.trivial, MonoidHom.one_apply, inv_one, Units.val_one, one_smul] at ho
  rw [LinearMap.smul_apply, smul_eq_mul, ho]

include C in
theorem zero (f : HarmonicAnalysis.SchwartzBruhat (rationalPoints X.G))
    (hf : X.tests.classOf f ∈ stableKernel X.tests (sourceRows X R)) :
    (∑ q ∈ r.support, r q • X.D.normalized X.d q f) = 0 := by
  have he := C.evaluate f
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply] at he
  rw [he]
  exact mul_eq_zero_of_right _ ((Submodule.mem_iInf
    (fun p => LinearMap.ker (stableRow X.tests (sourceRows X R) p))).mp hf C.p)

end StableCoefficients

namespace PadicInvariant

variable [CharZero F]
variable (A : PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F)

/-- Match the residual representative to a compact test on the ordinary
group and express every remaining transfer row in rational coordinates. -/
structure PrincipalTest (f : X.tests.Test) where
  proper : Finset ↥(A.H.P.lower ⊤)
  input : (A.H.A ⊤).Test
  represents : (A.H.A ⊤).classOf input = A.H.f
  idx : Regular X.α ↪ (A.H.B ⊤).Index
  orbital : ∀ i, (A.H.B ⊤).orbital (idx i) (A.H.D.incl ⊤ input) = X.D.normalized X.d i f
  row : ∀ t ∉ proper, ∀ a, ∃ c : Regular X.α →₀ ℂ,
    (A.H.C.levi ⊤ t).rows.coeff a = c.embDomain idx ∧ Nonempty (StableCoefficients R c)

namespace PrincipalTest

variable {R A} {f : X.tests.Test} (B : PrincipalTest R A f)

def value : ℂ := A.residual B.proper ((A.H.B ⊤).classOf (A.H.D.incl ⊤ B.input))

theorem row_zero (hf : X.tests.classOf f ∈ stableKernel X.tests (sourceRows X R))
    (t) (ht : t ∉ B.proper) (a) :
    (A.H.C.levi ⊤ t).rows.row a (A.H.D.incl ⊤ B.input) = 0 := by
  obtain ⟨c,he,hc⟩ := B.row t ht a
  have hz := (Classical.choice hc).zero f hf
  rw [Matching.row, he, Finsupp.linearCombination_apply, Finsupp.sum_embDomain]
  simpa only [Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, B.orbital] using hz

end PrincipalTest

variable {κ : Type*} (term : κ → PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F)
    (D : ∀ k, (term k).Descent) (h : ∀ k, (D k).Regular) (rank : κ → ℕ)
    (lower : ∀ k (l : (term k).H.Λ), l ≠ ⊤ → ∃ m, rank m < rank k ∧
      (term k).comparison.endoscopic l = (term m).comparison.endoscopic ⊤ ∧
      (term k).comparison.ordinary l = (term m).comparison.ordinary ⊤)

include D h rank lower in
theorem principal_stable (s : Dist X.tests)
    (realize : ∀ f, ∃ k, ∃ B : PrincipalTest R (term k) f, s (X.tests.classOf f) = B.value) :
    s ∈ stableDual X.tests (sourceRows X R) := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  obtain ⟨k,B,hB⟩ := realize (X.tests.chooseTest x)
  rw [Tests.classOf_chooseTest] at hB
  rw [hB]
  apply residual_zero term D h rank lower k B.proper B.input B.represents
  exact B.row_zero (by rw [Tests.classOf_chooseTest]; exact hx)

include D h rank lower in
theorem off_principal (s : Dist X.tests)
    (realize : ∀ f, ∃ k, ∃ g : ((term k).H.A ⊤).Test,
      ((term k).H.A ⊤).classOf g = (term k).H.f ∧
      s (X.tests.classOf f) = (term k).residual univ
        (((term k).H.B ⊤).classOf ((term k).H.D.incl ⊤ g))) :
    s = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨k,g,hg,he⟩ := realize (X.tests.chooseTest x)
  rw [Tests.classOf_chooseTest] at he
  exact he.trans (residual_zero term D h rank lower k univ g hg
    fun t ht => (ht (mem_univ t)).elim)

end PadicInvariant

end Langlands.Stabilization.Ordinary.Spectral
