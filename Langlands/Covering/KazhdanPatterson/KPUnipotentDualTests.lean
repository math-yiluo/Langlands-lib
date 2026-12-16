import Langlands.Covering.KazhdanPatterson.KPSmoothOrbitalInterpolation
import Langlands.Covering.KazhdanPatterson.KPLeviUnipotentIndex

/-! Simultaneous finite-level tests for the unipotent coefficient comparison. -/

noncomputable section
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open _root_.MeasureTheory _root_.Topology
open scoped Classical

namespace Langlands.Covering.CentralCover
open _root_.AlgebraicGeometry _root_.CategoryTheory Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj
open private smooth_level_inf from Langlands.Covering.KazhdanPatterson.KPSmoothCoverTestAlgebra
variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}

/-- A smooth test with prescribed support bound and two-sided level. -/
structure IsBoundedCoverTest (π : E →* AdelicGroupPoints F G) (R : Set E) (L : Subgroup E)
    (f : E → ℂ) : Prop where
  test : IsCoverTestFunction π f
  support : tsupport f ⊆ R
  left : IsLeftInvariantUnder L f
  right : IsRightInvariantUnder L f

/-- Uniform bounds for a finite collection, including the empty collection. -/
theorem exists_common_test_bounds [IsTopologicalGroup E] {J : Type*} [Finite J]
    {f : J → E → ℂ} (hf : ∀ i, IsCoverTestFunction π (f i)) :
    ∃ (R : Set E) (L : Subgroup E), IsCompact R ∧ IsFiniteLevelSubgroup π L ∧
      ∀ i, IsBoundedCoverTest π R L (f i) := by
  let := Fintype.ofFinite J
  suffices ∀ s : Finset J, ∃ (R : Set E) (L : Subgroup E), IsCompact R ∧
      IsFiniteLevelSubgroup π L ∧ ∀ i ∈ s, IsBoundedCoverTest π R L (f i) by
    simpa only [Finset.mem_univ, forall_true_left] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let L := ((AdelicGroupPoints.infinite F G).toMonoidHom.comp π).ker
    have hL : IsFiniteLevelSubgroup π L :=
      ⟨fun _ h => h, Set.univ, Filter.univ_mem, fun _ _ h => h⟩
    exact ⟨∅, L, isCompact_empty, hL, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨R, L, hR, hL, hs⟩ := ih
    obtain ⟨M, hM, hl⟩ := (hf i).2.2
    obtain ⟨N, hN, hr⟩ := (hf i).1.2.2
    refine ⟨tsupport (f i) ∪ R, (M ⊓ N) ⊓ L, (show IsCompact (tsupport (f i)) from (hf i).2.1).union hR,
      smooth_level_inf (smooth_level_inf hM hN) hL, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact ⟨hf _, Set.subset_union_left, fun y hy => hl y hy.1.1, fun y hy => hr y hy.1.2⟩
    · exact ⟨hf j, (hs j h).support.trans Set.subset_union_right,
        fun y hy => (hs j h).left y hy.2, fun y hy => (hs j h).right y hy.2⟩

end Langlands.Covering.CentralCover

namespace Langlands.KazhdanPatterson
open Global TraceFormula QuotientIntegration Covering.CentralCover KPLeviClass
namespace KPTraceCoverData
open BaseChange
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "E" => C.datum.cocycle.Extension
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "U" => unipotentIndex B K
local notation "Y" => fun i : U => C.rationalLift (B.leviEmbedding K ((unipotentIndex.rep i) ^ n))

/-- Dual tests to the orbital integrals indexed by nonidentity unipotent classes.
The support and level bounds are independent of the distinguished class. -/
theorem exists_unipotent_dual_tests (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) i)))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) i) id))) →
      ∃ (R : Set E) (L : Subgroup E) (f : U → E → ℂ), IsCompact R ∧
        IsFiniteLevelSubgroup π L ∧ ∀ j, kpTraceAntiGenuine κ C.ε (f j) ∧
          IsBoundedCoverTest π R L (f j) ∧
          ∀ i, orbitalIntegral ((Y) i) (ν i) (f j) = if j = i then 1 else 0 := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace E := borel E
  intro ν hn hf
  have hs := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := Nat.card (Fin r × Fin r))
      (f := (kpLinearScheme K r).X.hom)
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := inferInstance
  choose f hanti ht he using fun j : U => C.interpolate_powerOrbitalIntegrals B hr h1 hB
    (fun i : U => i.rep) unipotentIndex.injective ν hn hf (Finsupp.single j 1)
  obtain ⟨R, L, hR, hL, hb⟩ := exists_common_test_bounds ht
  exact ⟨R, L, f, hR, hL, fun j => ⟨hanti j, hb j, fun i =>
    by rw [he, Finsupp.single_apply]⟩⟩

/-- For fixed orbital measures a single compact bound and level suffice, uniformly
in the set of places, coefficients and nonzero orbit normalizations. -/
theorem exists_unipotent_comparison_bounds (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    letI := Fintype.ofFinite (U)
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) i)))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) i) id))) →
      ∃ (R : Set E) (L : Subgroup E), IsCompact R ∧ IsFiniteLevelSubgroup π L ∧
        ∀ {S : Set (KTheory.NumberFieldPlace K)} {a b : KPLeviClass B K → ℂ}
          (D : C.CoefficientDescent B S a b) (z : U → ℂ), (∀ i, z i ≠ 0) →
          (∀ f, kpTraceAntiGenuine κ C.ε f → IsBoundedCoverTest π R L f →
            ∑ i : U, (b i.val - a i.val) * z i * orbitalIntegral ((Y) i) (ν i) f = 0) →
          (∀ x, CoefficientSupport B S x → unipotentOrbit B x ≠ {1} →
            ¬(B.length = 1 ∧ ∃ t : Kˣ, kpLeviSemisimple B x = B.blockScalarLevi K (fun _ => t)) →
            let H := kpLeviCoefficientCentralizer B x
            D.u H (unipotentOrbit B x) = D.v (H.comap (kpNumberFieldAdelicProjection C.datum))
              (unipotentOrbit B x)) → D.NontrivialComparison := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace E := borel E
  let := Fintype.ofFinite (U)
  intro ν hn hf
  obtain ⟨R, L, f, hR, hL, h⟩ := C.exists_unipotent_dual_tests B hr h1 hB ν hn hf
  refine ⟨R, L, hR, hL, ?_⟩
  intro S a b D z hz hv hsmall
  refine D.nontrivialComparison_of_unipotent hr h1 (fun _ j => ?_) hsmall
  obtain ⟨ha, ht, he⟩ := h j
  have hj := hv (f j) ha ht
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hj
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (hz j))).symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
