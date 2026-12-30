import Langlands.Stabilization.Local.PadicTest
import Langlands.Stabilization.Local.AuxiliaryDetectionProof
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Levi descent and support of the transferred constant-term test -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted Epsilon
open HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F} {Y : StableSpace F}

omit [CharZero F] in
private theorem ambient_ker (L : SourceLevi G M) (A : LocalMatching M Y)
    (p : A.N.rows Y.E) (j : L.L.regular) (hj : j.val.val ∈ A.N.locus Y.E p.val) :
    (rationalTwist G.α).centralizer (L.L.ambient j).val ≤ G.D.ω.ker := by
  rw [← L.L.centralizer_map_eq j]
  rintro _ ⟨g, hg, rfl⟩
  have he := A.A.centralizer_le_ker hj hg
  rw [L.measures.character] at he
  exact he

private theorem prescribe_near (L : SourceLevi G M) (A : LocalMatching M Y)
    (p : A.N.rows Y.E) (laws : DescentLaws.{0}) (i : L.L.regular)
    (hi : i.val.val ∈ A.N.locus Y.E p.val) {Z : Type w} [TopologicalSpace Z]
    (Q : OrbitParameter G.α Z) {U : Set Z} (hu : IsOpen U) (hiu : Q.value (L.L.ambient i).val ∈ U)
    (a : ℂ) : ∃ f : SchwartzBruhat (rationalPoints G.G), Function.support f ⊆ Q.value ⁻¹' U ∧
      auxiliaryValue A p (L.constant laws (G.tests.classOf f)) = a := by
  let R := NormData.consistent (A.reps p)
  have hc := L.L.corresponds_regular i
  have he := A.N.locus_eq_fiber normClass Y.E p
    (baseChangeBasePoint (toAlgebraicClosure F) M.G i.val.val) hi.2.2
  have hm (r : ↥R.reps) : r.val.val ∈ rationalFiber M.α
      (baseChangeBasePoint (toAlgebraicClosure F) M.G i.val.val) := by
    rw [← he]
    exact R.classes.mem r
  have hreg (r : ↥R.reps) : r.val ∈ L.L.regular := (hc.image _ (hm r)).1
  obtain ⟨r, g, _, hg⟩ := R.classes.covers _ hi
  have hq : Q.value (L.L.chart.j r.val.val) ∈ U := by
    change Q.value (L.L.chart.j i.val.val) ∈ U at hiu
    rwa [← hg, L.L.j_conj, Q.invariant] at hiu
  exact auxiliaryInterpolation L laws A p hreg r
    (ambient_ker L A p ⟨r.val, hreg r⟩ (R.classes.mem r))
    (fun s h => R.classes.separates s r (hc.reflects _ (hm s) _ (hm r) h))
    _ (hu.preimage Q.continuous) hq a

private theorem off_cut {A : Tests.{0,0}} {B : Type} {Z : Type w} [TopologicalSpace Z]
    (P : ClopenTests A B Z) {U : Set Z} (hu : IsClopen U) (f : A.Test)
    (hf : Function.support (P.fn f) ⊆ P.point ⁻¹' U) (i : A.Index) (hi : P.index i ∉ U) :
    A.eval i (A.classOf f) = 0 := by
  classical
  have eq : P.cut hu f = f := by
    apply P.inj
    rw [P.cut_fn, Set.indicator_eq_self.2 hf]
  have hz := P.eval_project hu (A.classOf f) i
  rwa [ite_eq_right hi, P.project_classOf, eq] at hz

set_option maxHeartbeats 900000 in
theorem prescribe : Prescribe.{w} := by
  intro F _ _ _ _ _ G M Y L A p Z _ _ _ Q X hx laws i hi hiX W hw hiW a
  obtain ⟨U, hu, hiu, hsub⟩ := exists_isClopen_mem_of_isOpen (hw.sdiff hx)
    (show Q.value (L.L.ambient i).val ∈ W \ X from ⟨hiW, hiX⟩)
  obtain ⟨f, hf, he⟩ := prescribe_near L A p laws i hi Q hu.isOpen hiu a
  let P := sourceTests G.d Q
  refine ⟨f, hf.trans (Set.preimage_mono hsub), ?_, he, ?_⟩
  · have hmem : G.tests.classOf f ∈ P.away X := by
      apply P.classOf_mem_away
      intro x h
      exact not_ne_iff.mp fun hne => (hsub (hf hne)).2 h
    simpa only [tests00, regularNear, nhdsSet_singleton, ClopenTests.away,
      Endoscopy.Weighted.classFilter] using hmem
  intro V B r hr
  let R := NormData.consistent (B.reps r)
  simp only [auxiliaryValue, auxiliarySum, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hreg, hn⟩ := hr j (R.classes.mem ⟨j, hj⟩)
  let k : L.L.regular := ⟨j, hreg⟩
  have hz : M.tests.eval j (L.constant laws (G.tests.classOf f)) = 0 :=
    (L.eval laws k _).trans (off_cut P hu f hf (L.L.ambient k) fun h => hn (hsub h).1)
  rw [hz, smul_zero]

theorem detection : Detection.{w} := by
  intro F _ _ _ _ _ G M t L C Z _ _ _ Q X hx laws h e p
  let A := (C.E.levi e).pair
  rcases h e p with ⟨i, hi, hiX⟩ | hn
  · left
    obtain ⟨f, _, hf, he, _⟩ := prescribe L A p Q X hx laws i hi hiX Set.univ isOpen_univ
      (Set.mem_univ _) 1
    intro hz
    let y : tests00 G.tests (sourceTests G.d Q).index X := ⟨G.tests.classOf f, hf⟩
    have h0 : constantRow (sourceTests G.d Q).index X laws L A p y = 0 :=
      DFunLike.congr_fun hz y
    exact one_ne_zero (he.symm.trans h0)
  right
  filter_upwards [hn] with r hr
  have hempty : (NormData.consistent (A.reps r)).reps = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hm := (NormData.consistent (A.reps r)).classes.mem ⟨j, hj⟩
    rw [hr] at hm
    exact hm
  change epsilonRow C (sourceTests G.d Q).index X A r = 0
  unfold epsilonRow almostAuxiliaryValue
  rw [hempty, Finset.sum_empty, LinearMap.zero_comp]

theorem padicTest : TestStatement.{w} := ⟨prescribe, detection⟩

end Langlands.Stabilization.Local.PadicKey
