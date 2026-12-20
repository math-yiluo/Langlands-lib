import Langlands.Endoscopy.TwistedAubert.GLResolution
import Langlands.Representation.Aubert.FiniteProductCoinvariants

/-! # Twisted Euler trace as a sum over reflection-stable cuts -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Aubert Aubert.ActualCutComplex Aubert.Twisted BaseChange MeasureTheory HarmonicAnalysis
universe u v

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private theorem zero_operator {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (ha : IsAdmissible π) :
    twistedDistribution μ π ha 0 = 0 := by
  simpa only [zero_smul] using twistedDistribution_smul μ π ha 0 0

theorem TraceDiagram.truncate (C : TraceDiagram.{u,v} G) (k m : ℕ) (hkm : k ≤ m)
    (hz : ∀ j, k < j → Subsingleton (C.V j)) (f : SchwartzBruhat G) :
    C.alternating μ m f = C.alternating μ k f := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkm 1)) ?_
  intro j _ hj
  have := hz j (by simp only [Finset.mem_range] at hj; omega)
  rw [show C.op j = 0 from Subsingleton.elim _ _, zero_operator, LinearMap.zero_apply, mul_zero]

private def includeCoord {J : Type} [DecidableEq J]
    {V : J → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ G (V i)) (j : J) :
    (π j).IntertwiningMap (FiniteProduct.representation π) where
  toLinearMap := LinearMap.single ℂ V j
  isIntertwining' g := LinearMap.ext fun v => (FiniteProduct.representation_single π g j v).symm

variable {n : ℕ} (P : CutComplex.Diagram.{0,v} (Fin (n - 1)))
    (L : ∀ s : Cuts n, P.Obj (reflect s) ≃ₗ[ℂ] P.Obj s)

/-- The diagonal block of the unsigned reversal, with the reflected index
read by projection. It vanishes off the stable cuts. -/
def cutOperator (s : Cuts n) : Module.End ℂ (P.Obj s) :=
  (L s).toLinearMap ∘ₗ LinearMap.proj (reflect s) ∘ₗ LinearMap.single ℂ P.Obj s

private theorem cutOperator_zero (s : Cuts n) (h : reflect s ≠ s) :
    cutOperator P L s = 0 := by
  ext v
  change L s (Pi.single s v (reflect s)) = 0
  rw [Pi.single_eq_of_ne h, map_zero]

private theorem coord {k : ℕ} (s t : {s : Cuts n // s.card = k}) (v : P.Obj s.1) :
    (Pi.single s v : P.Degree k) t = (Pi.single s.val v : P.Total) t.val := by
  by_cases h : t = s
  · subst t
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (mt Subtype.ext h)]

variable (π : ∀ s : Cuts n, Representation ℂ G (P.Obj s))
    (ha : ∀ s, IsAdmissible (π s))

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem diagonal (k : ℕ) (s : {s : Cuts n // s.card = k}) :
    let ρ := fun t : {t : Cuts n // t.card = k} => π t.1
    (FiniteProduct.evaluation ρ s).toLinearMap ∘ₗ signedDegree P L k ∘ₗ
      (includeCoord ρ s).toLinearMap =
      orientationSign (roots n) (reflect s.1) • cutOperator P L s.1 := by
  ext v
  let t : {s : Cuts n // s.card = k} := ⟨reflect s.1, (Finset.card_map _).trans s.2⟩
  change orientationSign (roots n) t.1 • L s.1 ((Pi.single s v : P.Degree k) t) =
    orientationSign (roots n) t.1 • L s.1 ((Pi.single s.1 v : P.Total) t.1)
  rw [coord]

private theorem degree_trace (k : ℕ)
    (hk : IsAdmissible (FiniteProduct.representation
      (fun s : {s : Cuts n // s.card = k} => π s.1))) (f : SchwartzBruhat G) :
    (-1 : ℂ)^k * twistedDistribution μ _ hk (signedDegree P L k) f =
      ∑ s : Cuts n with s.card = k, if reflect s = s then
        traceWeight s * twistedDistribution μ (π s) (ha s) (cutOperator P L s) f else 0 := by
  let ρ := fun t : {t : Cuts n // t.card = k} => π t.1
  have hsum : ∑ s, (includeCoord ρ s).toLinearMap ∘ₗ
      (FiniteProduct.evaluation ρ s).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    exact LinearMap.sum_single_apply (fun s : {s : Cuts n // s.card = k} => P.Obj s.1) v
  rw [twistedDistribution_eq_sum_diagonal μ _ hk ρ (fun s => ha s.1)
    (includeCoord ρ) (FiniteProduct.evaluation ρ) hsum, LinearMap.sum_apply, Finset.mul_sum,
    Finset.sum_subtype (p := fun s : Cuts n => s.card = k) _ (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [diagonal P L π k s, twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hs : reflect s.1 = s.1
  · rw [ite_eq_left hs, hs, traceWeight, s.2, mul_assoc]
  · rw [ite_eq_right hs, cutOperator_zero P L _ hs, zero_operator, LinearMap.zero_apply,
      mul_zero, mul_zero]

theorem stable_trace
    (hadm : ∀ k, IsAdmissible (FiniteProduct.representation
      (fun s : {s : Cuts n // s.card = k} => π s.1))) (f : SchwartzBruhat G) :
    ∑ k ∈ Finset.range (n - 1 + 1),
      (-1 : ℂ)^k * twistedDistribution μ _ (hadm k) (signedDegree P L k) f =
      ∑ s : Cuts n with reflect s = s, (-1 : ℂ) ^ (s.filter fun i => i ≤ roots n i).card *
        twistedDistribution μ (π s) (ha s) (cutOperator P L s) f := by
  simp_rw [degree_trace μ P L π ha]
  have h : ∀ s : Cuts n, s ∈ Finset.univ → s.card ∈ Finset.range (n - 1 + 1) := by
    intro s _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)
  rw [Finset.sum_fiberwise_of_maps_to h, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [reversalSigns.1 n s (Finset.mem_filter.mp hs).2]

private abbrev productAction (k : ℕ) : Representation ℂ G (P.Degree k) :=
  FiniteProduct.representation (fun s : {s : Cuts n // s.card = k} => π s.1)

private theorem diagram_trace (hadm : ∀ k, IsAdmissible (productAction P π k))
    (d : ∀ k, (productAction P π k).IntertwiningMap (productAction P π (k+1)))
    (hc : ∀ k v, signedDegree P L (k+1) (d k v) = d k (signedDegree P L k v))
    (f : SchwartzBruhat G) :
    let C : TraceDiagram G :=
      { V := P.Degree, ρ := productAction P π, adm := hadm, d := d,
        op := signedDegree P L, comm := hc }
    C.alternating μ (n - 1) f =
      ∑ s : Cuts n with reflect s = s, (-1 : ℂ) ^ (s.filter fun i => i ≤ roots n i).card *
        twistedDistribution μ (π s) (ha s) (cutOperator P L s) f :=
  stable_trace μ P L π ha hadm f

end

namespace GLComplex
open GeneralLinear
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {D : E.TopologicalData} {n : ℕ} (X : GLComplex.{u,v} D n)

abbrev termRep (s : Cuts n) : Representation ℂ (GeneralLinear n E.Carrier)
    ((diagram D (action D X.A)).Obj s) :=
  Transition.term D (shape s) (action D X.A)

theorem term_admissible (s : Cuts n) : letI := D.topology
    IsAdmissible (X.termRep s) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  exact glFiniteLengthAdmissibility E D n
    (SmoothRep.of (Transition.term D (shape s) X.A.representation)
      (Induction.smoothInduced_smooth _ _))
    (term_hasFiniteLength.{u,v} E D (shape s) X.A X.finite)

set_option maxHeartbeats 280000 in
/-- The sum through the last support degree equals the orbit-signed sum of
the unsigned twisted traces over all reflection-stable cuts. -/
theorem trace_cuts (B : BlockShape n) (h : X.Supported B) :
    letI := D.topology
    ∀ [IsTopologicalGroup (GeneralLinear n E.Carrier)] [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure]
      (f : SchwartzBruhat (GeneralLinear n E.Carrier)),
    X.traceDiagram.alternating μ (B.length - 1) f =
      ∑ s : Cuts n with reflect s = s,
        (-1 : ℂ) ^ (s.filter fun i => i ≤ roots n i).card *
          twistedDistribution μ _ (X.term_admissible s)
            (cutOperator (diagram D (action D X.A))
              (unsigned D X.θ X.A X.T X.ht X.m X.c) s) f := by
  let := D.topology
  intro _ _ _ _ _ _ μ _ f
  refine (TraceDiagram.truncate μ X.traceDiagram _ (n-1) (Nat.sub_le_sub_right B.length_le 1)
    (X.vanishes B h) f).symm.trans ?_
  exact diagram_trace μ (diagram D (action D X.A)) (unsigned D X.θ X.A X.T X.ht X.m X.c)
    X.termRep X.term_admissible X.admissible (differential D (action D X.A))
      (fun k x => (X.laws k x).2.1) f

end GLComplex
end Langlands.Endoscopy.TwistedAubert
