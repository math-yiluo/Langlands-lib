import Langlands.Stabilization.Local.PadicTable
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalInterpolation
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Solving the simultaneous transfer equations by orbital interpolation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.PadicTable

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted Epsilon
open HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : SourceSpace F}
  {U : Set (rationalPoints G.G)} {L : SourceLevi G M} {J : Type} [Fintype J]

private theorem off (p : Regular G.α) (f : SchwartzBruhat (rationalPoints G.G))
    (hu : ∀ g x, (rationalTwist G.α).conj g x ∈ U → x ∈ U)
    (hf : Function.support f ⊆ U) (hp : p.val ∉ U) : G.D.normalized G.d p f = 0 := by
  have avoid (g : rationalPoints G.G) : f ((rationalTwist G.α).conj g p.val) = 0 :=
    not_ne_iff.mp fun hn => hp (hu g p.val (hf hn))
  have hz : weightedOrbit (rationalTwist G.α) p.val (G.D.le p) G.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [descend_mk, Pi.zero_apply, avoid g, mul_zero]
    · rfl
  change sqrtDiscriminant G.α p.val * orbital (rationalTwist G.α) p.val (G.D.le p)
    (G.D.neutral p) G.D.ω f = 0
  simp [orbital, hz]

private theorem conj (coh : G.D.Coherent) (p q : Regular G.α) (g : rationalPoints G.G)
    (hg : (rationalTwist G.α).conj g p.val = q.val) (f : SchwartzBruhat (rationalPoints G.G)) :
    G.D.normalized G.d q f = ((G.D.ω g)⁻¹ : ℂˣ).val * G.D.normalized G.d p f := by
  rw [(Source.index_normalized_conj coh orbitalCharacter G.d p q g hg).2]
  rfl

private theorem ker (T : Table L J) (p : Regular G.α) (hp : p ∈ T.columns) :
    (rationalTwist G.α).centralizer p.val ≤ G.D.ω.ker := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
  let m : L.L.regular := ⟨r.val, T.reg j r.val r.property⟩
  change (rationalTwist G.α).centralizer (L.L.ambient m).val ≤ G.D.ω.ker
  rw [← L.L.centralizer_map_eq m]
  rintro _ ⟨g, hg, rfl⟩
  have hm := (NormData.consistent ((T.A j).reps (T.p j))).classes.mem r
  have he := (T.A j).A.centralizer_le_ker hm hg
  rw [L.measures.character] at he
  exact he

variable [CharZero F]

private theorem solve (T : Table L J) (coh : G.D.Coherent) (ho : IsOpen U)
    (hu : ∀ g x, (rationalTwist G.α).conj g x ∈ U → x ∈ U)
    (z : Regular G.α → ℂ) (hz : T.Compatible U z) (s : Finset (Regular G.α))
    (hs : s ⊆ T.columns) : ∃ f : SchwartzBruhat (rationalPoints G.G),
      Function.support f ⊆ U ∧ ∀ p ∈ s, G.D.normalized G.d p f = z p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hc : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ ∃ g, (rationalTwist G.α).conj g p.val = q.val
    · obtain ⟨p, hp, q, hq, hne, g, hg⟩ := hc
      obtain ⟨f, hf, hval⟩ := ih (s.erase q) (Finset.erase_ssubset hq)
        ((Finset.erase_subset q s).trans hs)
      refine ⟨f, hf, ?_⟩
      intro r hr
      by_cases h : r = q
      · subst r
        rw [conj coh p q g hg f, hval p (Finset.mem_erase.mpr ⟨hne, hp⟩),
          hz.2 p (hs hp) q (hs hq) g hg]
      · exact hval r (Finset.mem_erase.mpr ⟨h, hr⟩)
    let a := s.filter fun p => p.val ∈ U
    have mem (i : ↥a) : i.val ∈ s ∧ i.val.val ∈ U := Finset.mem_filter.mp i.property
    have sep (i j : ↥a) (h : (rationalTwist G.α).IsConjugate ⊤ i.val.val j.val.val) : i = j := by
      obtain ⟨g, _, hg⟩ := h
      apply Subtype.ext
      by_contra hn
      exact hc ⟨_, (mem i).1, _, (mem j).1, hn, g, hg⟩
    have proper (i : ↥a) := semisimpleOrbitProper G.G G.D.reductive G.α G.D.finiteOrder
      i.val.val (G.D.model i.val).toSemisimpleModel (G.D.le i.val)
    obtain ⟨f, hf, hv⟩ := orbitalInterpolation G.D G.d a sep proper
      (fun i => ker T i.val (hs (mem i).1)) (fun i => G.D.discriminant_ne_zero i.val)
      U ho (fun i => (mem i).2) (fun i => z i.val)
    refine ⟨f, hf, ?_⟩
    intro p hp
    by_cases h : p.val ∈ U
    · exact hv ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩
    · exact (off p f hu hf h).trans (hz.1 p (hs hp) h).symm

private theorem evaluate (T : Table L J) (laws : DescentLaws.{0})
    (f : SchwartzBruhat (rationalPoints G.G)) (z : Regular G.α → ℂ)
    (hv : ∀ p ∈ T.columns, G.D.normalized G.d p f = z p) (j : J) :
    auxiliaryValue (T.A j) (T.p j) (L.constant laws (G.tests.classOf f)) = T.row z j := by
  simp only [auxiliaryValue, auxiliarySum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_attach (T.reps j)]
  refine Finset.sum_congr rfl ?_
  intro r hr
  refine congrArg (HMul.hMul _) ?_
  have hp : T.point j r ∈ T.columns :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
  exact (L.eval laws ⟨r.val, T.reg j r.val r.property⟩ _).trans (hv _ hp)

theorem padicTable : Statement := by
  intro F _ _ _ _ _ G M t L J _ T coh laws Z _ _ _ Q U ho hu hx b
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨f, hf, hv⟩ := solve T coh ho hu z hz T.columns (Finset.Subset.refl _)
    refine ⟨f, hf, ?_, evaluate T laws f z hv, ?_⟩
    · let P := sourceTests G.d Q
      have hmem : G.tests.classOf f ∈ P.away (Twisted.exceptional t Q.value) := by
        apply P.classOf_mem_away
        intro x h
        exact not_ne_iff.mp fun hn => hx x (hf hn) h
      change G.tests.classOf f ∈ tests00 G.tests P.index (Twisted.exceptional t Q.value)
      simpa only [tests00, regularNear, nhdsSet_singleton, ClopenTests.away,
        Endoscopy.Weighted.classFilter] using hmem
    · intro N B h
      apply SourceRestriction.eq_of_eval (L := B.L) N.d laws.separation
      intro i
      rw [map_zero]
      exact (B.eval laws i _).trans (off _ f hu hf (h i))
  · rintro ⟨f, hf, _, hb, _⟩
    let z := fun p => G.D.normalized G.d p f
    refine ⟨z, ⟨fun p _ h => off p f hu hf h, fun p _ q _ g hg => conj coh p q g hg f⟩, ?_⟩
    funext j
    exact (evaluate T laws f z (fun _ _ => rfl) j).symm.trans (hb j)

end Langlands.Stabilization.Local.PadicTable
