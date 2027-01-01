import Langlands.Stabilization.Local.WeightedPadic.OrbitMatrix
import Langlands.Endoscopy.Weighted.SplittingAtZeroProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry
import Langlands.Endoscopy.SimultaneousTransfer.RegularOrbit

/-! # Summation of the individual matrix coefficient expansions -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open GMFamily Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

namespace OrbitWindow
variable {W : OrbitWindow X}

private theorem add_expansion {J K : ℕ → W.Λ → ℂ} {b c : ℂ}
    (h : W.Expansion J b) (g : W.Expansion K c) :
    W.Expansion (fun k x => J k x + K k x) (b + c) := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := g
  refine ⟨fun k => p k + q k, ?_, fun k x => ?_⟩
  · simpa only [Finsupp.add_apply, map_add] using hp.add hq
  · have hsum (y : W.Λ) :
        ∑ χ ∈ (p k + q k).support, χ y * MvPolynomial.eval (W.Y y) ((p k + q k) χ) =
          (∑ χ ∈ (p k).support, χ y * MvPolynomial.eval (W.Y y) (p k χ)) +
            ∑ χ ∈ (q k).support, χ y * MvPolynomial.eval (W.Y y) (q k χ) := by
      exact Finsupp.sum_add_index' (f := p k) (g := q k)
        (h := fun χ a => χ y * MvPolynomial.eval (W.Y y) a)
        (fun _ => by simp) (fun _ _ _ => by simp [mul_add])
    have H := (ep k x).add (eq k x)
    rw [zero_add] at H
    exact H.congr fun n => by dsimp only; rw [hsum]; ring

private theorem sum_expansion {idx : Type} (S : Finset idx)
    (J : idx → ℕ → W.Λ → ℂ) (b : idx → ℂ) (h : ∀ i, W.Expansion (J i) (b i)) :
    W.Expansion (fun k x => ∑ i ∈ S, J i k x) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun k x => ?_⟩ <;> simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_expansion (h i) ih

private theorem to_lattice {J : ℕ → W.Λ → ℂ} {b : ℂ} (h : W.Expansion J b) :
    LatticeExpansion W.v J b := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨_, hp, fun k => ?_⟩
  let S := (p k).support.erase 1
  let e := (Fintype.equivFin S).symm
  refine ⟨W.d, W.Y, p k 1, Fintype.card S, fun i => (e i).val,
    fun i => p k (e i).val, rfl, fun i => (Finset.mem_erase.mp (e i).property).1, fun x => ?_⟩
  refine (he k x).congr fun m => ?_
  let y := x + m • W.v
  let a := fun χ : AddChar W.Λ ℂ => χ y * MvPolynomial.eval (W.Y y) (p k χ)
  have hs : ∑ i, a (e i).val = ∑ χ ∈ S, a χ :=
    (e.sum_comp (fun i => a i.val)).trans (Finset.sum_attach S (fun i => a i))
  change J k y - ∑ χ ∈ (p k).support, a χ =
    J k y - (MvPolynomial.eval (W.Y y) (p k 1) + ∑ i, a (e i).val)
  rw [hs]
  by_cases h1 : 1 ∈ (p k).support
  · rw [← Finset.add_sum_erase _ a h1]
    simp only [a, AddChar.one_apply, one_mul, S]
  · simp only [S, Finset.erase_eq_of_notMem h1, Finsupp.notMem_support_iff.mp h1, map_zero, zero_add]

end OrbitWindow

namespace OrbitMatrixFamily

variable {D : OrbitMatrix X} {M : SourceSpace F} {L : SourceLevi X M}
  {τ : TemperedOmega.{u} M} {w : D.Ω}

/-- Evaluate at the selected point, then pair the finitely supported vector with the entries. -/
private def contract {I Ω : Type} (A : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] I →₀ (Ω → ℂ))
    (t : Ω) (c : I → ℂ) : Distribution (rationalPoints X.G) where
  toFun h := (A h).sum fun i v => v t * c i
  map_add' h g := by
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])
  map_smul' b h := by
    rw [map_smul, Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [Finsupp.sum, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem contract_apply {I Ω : Type}
    (A : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] I →₀ (Ω → ℂ))
    (t : Ω) (c : I → ℂ) (h : SchwartzBruhat (rationalPoints X.G)) :
    contract (X := X) A t c h = ∑ i ∈ (A h).support, A h i t * c i := rfl

section Families
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

private theorem sum_family {I : Type} (S : Finset I) (b : I → ℂ)
    {c : I → Finset E → StrongDual ℝ a → ℂ} (hc : ∀ i, IsFamily R a (c i)) :
    IsFamily R a (fun P z => ∑ i ∈ S, b i * c i P z) := by
  refine ⟨fun P hP => ?_, fun P hP Q hQ v hv z hz => ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul ((hc i).1 P hP)
  · exact Finset.sum_congr rfl fun i _ => congrArg (b i * ·) ((hc i).2 P hP Q hQ v hv z hz)

private theorem sum_face {I : Type} (S : Finset I) (b : I → ℂ)
    (c : I → Finset E → StrongDual ℝ a → ℂ) (Q : Finset E) (z : StrongDual ℝ a) :
    cQM R a (fun P z => ∑ i ∈ S, b i * c i P z) Q z = ∑ i ∈ S, b i * cQM R a (c i) Q z := by
  simp only [cQM, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem value_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c : Finset E → StrongDual ℝ a → ℂ} (hc : IsFamily R a c) :
    Tendsto (cM R a c) (𝓝[weightRegular R a] 0) (𝓝 (familyZeroValue R a c)) := by
  obtain ⟨g, hg, eg⟩ := smoothExtension R a hR ha _ hc
  have hne : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  have H : Tendsto (cM R a c) (𝓝[weightRegular R a] 0) (𝓝 (g 0)) :=
    ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn fun z hz => eg z hz)
  rw [familyZeroValue, H.limUnder_eq]
  exact H

private theorem value_sum (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {I J : Type} (S : Finset I) (T : Finset J) (b : I → ℂ) (e : J → ℂ)
    {c : I → Finset E → StrongDual ℝ a → ℂ} {d : J → Finset E → StrongDual ℝ a → ℂ}
    (hc : ∀ i, IsFamily R a (c i)) (hd : ∀ j, IsFamily R a (d j)) :
    familyZeroValue R a (familyMul a (fun P z => ∑ i ∈ S, b i * c i P z)
      (fun P z => ∑ j ∈ T, e j * d j P z)) =
      ∑ i ∈ S, ∑ j ∈ T, b i * e j * familyZeroValue R a (familyMul a (c i) (d j)) := by
  have hne : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  apply Tendsto.limUnder_eq
  have H := tendsto_finsetSum S fun i _ => tendsto_finsetSum T fun j _ =>
    (value_limit hR ha (isFamily_familyMul (hc i) (hd j))).const_mul (b i * e j)
  refine H.congr fun z => ?_
  simp only [cM, familyMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := S)]
  rw [Finset.sum_comm (s := parabolics R a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := parabolics R a)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => ?_
  ring
end Families

private def product (C : OrbitMatrixFamily D M L τ w) : ChamberProduct X M L τ where
  E := C.E
  R := C.R
  a := C.a
  roots := C.roots
  levi := C.levi
  c P z := contract (X := X) D.A w (fun i => C.c i P z)
  d P z := contract (X := X) D.B w (fun j => C.d j P z)
  family h := sum_family (D.A h).support (fun i => D.A h i w) C.family
  dual f := by
    simp only [contract_apply, star_sum, star_mul']
    exact sum_family (D.B f).support (fun j => star (D.B f j w)) C.dual
  trace P hP := LinearMap.ext (C.trace P hP)
  face Q hQ hn := by
    obtain ⟨N, U, hu, b, hb⟩ := C.face Q hQ hn
    refine ⟨N, U, hu, fun h hh => ?_⟩
    have H := hb h
    rw [hh, map_zero] at H
    exact H.congr fun z => (sum_face (R := C.R) (D.A h).support (fun i => D.A h i w) C.c Q z).symm

private theorem value_product (C : OrbitMatrixFamily D M L τ w)
    (h f : SchwartzBruhat (rationalPoints X.G)) :
    C.product.value h f = ∑ i ∈ (D.A h).support, ∑ j ∈ (D.B f).support, C.pair h f i j := by
  simp only [ChamberProduct.value, product, contract_apply, star_sum, star_mul']
  exact value_sum C.roots C.levi (D.A h).support (D.B f).support
    (fun i => D.A h i w) (fun j => star (D.B f j w)) C.family C.dual

end OrbitMatrixFamily

namespace OrbitMatrixTerm
variable {D : OrbitMatrix X}

private def term (U : OrbitMatrixTerm.{u} D) : OrbitTerm.{u} X where
  T := U.T
  dm := U.dm
  M := U.M
  L := U.L
  admissible := U.admissible
  τ := U.τ
  product t := (U.C t).product
  continuous h f := by
    simp only [OrbitMatrixFamily.value_product]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => U.continuous h f i j

private theorem zero_column (U : OrbitMatrixTerm.{u} D)
    (h : SchwartzBruhat (rationalPoints X.G)) (hh : D.A h = 0) :
    ∀ r P z, (U.term.product r).c P z h = 0 := by
  intro r P z
  simp only [term, OrbitMatrixFamily.product, OrbitMatrixFamily.contract_apply, hh,
    Finsupp.support_zero, Finset.sum_empty]

private theorem term_integral (U : OrbitMatrixTerm.{u} D)
    (h f : SchwartzBruhat (rationalPoints X.G)) :
    (∫ r, (U.term.product r).value h f ∂U.term.dm) =
      ∑ i ∈ (D.A h).support, ∑ j ∈ (D.B f).support, ∫ r, (U.C r).pair h f i j ∂U.dm := by
  have hi (i j) : Integrable (fun t => (U.C t).pair h f i j) U.dm :=
    (U.continuous h f i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [term, OrbitMatrixFamily.value_product]
  exact (integral_finsetSum (D.A h).support (fun i _ =>
    integrable_finsetSum (D.B f).support fun j _ => hi i j)).trans
    (Finset.sum_congr rfl fun i _ => integral_finsetSum (D.B f).support fun j _ => hi i j)

end OrbitMatrixTerm

namespace OrbitWindow
private lemma center_closed {G : Type} [Group G] [TopologicalSpace G]
    [T2Space G] [IsTopologicalGroup G] (B : Endoscopy.TwistedSpace G G) (hB : B.IsTopological) :
    IsClosed (↑(Subgroup.center G ⊓ B.centralizer 1) : Set G) := by
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    change IsClosed (Set.center G)
    rw [← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hc := Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj B hB
  have hconj : Continuous fun g : G => B.conj g 1 :=
    hc.comp (continuous_id.prodMk (continuous_const (y := (1 : G))))
  have hfix : IsClosed {g : G | B.conj g 1 = 1} := isClosed_eq hconj continuous_const
  exact hZ.inter hfix

open Aubert.General Langlands.AlgebraicGeometry.PointTopology in
private lemma center_measure (X : SourceSpace F) : Nonempty (OrbitMeasure X.D.dg (fixedCenter X)) := by
  have hC : IsClosed (fixedCenter X : Set (rationalPoints X.G)) :=
    center_closed _ (rationalTwist_isTopological X.α)
  let := X.D.reductive.smooth
  let : NonarchimedeanGroup (rationalPoints X.G) := Plancherel.rationalPoints_nonarchimedeanGroup X.G
  have : X.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.isMulRightInvariant_of_modularCharacter_eq_one _
      (RationalPointFamily.rationalReductiveUnimodularity F X.G X.D.reductive standardCocharacter)
  have : LocallyCompactSpace (fixedCenter X) := hC.locallyCompactSpace
  have : (Measure.haar (G := fixedCenter X)).IsMulRightInvariant := by
    constructor
    intro g
    have hcomm : (fun x : fixedCenter X => x * g) = (g * ·) :=
      funext fun x => Subtype.ext (Subgroup.mem_center_iff.mp g.property.1 x.val)
    rw [hcomm, map_mul_left_eq_self]
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (fixedCenter X) hC X.D.dg Measure.haar
  exact ⟨{ closed := hC, dh := Measure.haar, ν := ν, compat := hν }⟩

private theorem compact_fiber (Z : Subgroup (rationalPoints X.G)) :
    CompactSpace (LeftQuotient (Z.subgroupOf Z)) := by
  rw [Subgroup.subgroupOf_self]
  let : Subsingleton (LeftQuotient (⊤ : Subgroup Z)) := ⟨by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h x y => exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _))⟩
  infer_instance

private theorem eval_cut {Q : Type} (K : Set Q) (H : Q → ℂ) :
    (fun q => K.indicator (fun _ => (1 : ℂ)) q * H q) = K.indicator H := by
  funext q
  by_cases h : q ∈ K <;> simp [h]

private theorem integrate_entries (W : OrbitWindow X) (D : OrbitMatrix X)
    (m : OrbitMeasure X.D.dg (fixedCenter X)) (h f : SchwartzBruhat (rationalPoints X.G))
    (H : rationalPoints X.G ⧸ fixedCenter X → ℂ)
    (he : ∀ q, H q = ∑ i ∈ (D.A h).support, ∑ j ∈ (D.B f).support, D.entry h f i j q)
    (k : ℕ) (x : W.Λ) :
    letI : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
    let e := Induction.quotientInversion (fixedCenter X)
    let G := fun q => (W.region k x).indicator (fun _ => (1 : ℂ)) q * H q
    Integrable G (m.ν.map e) ∧
      (∫ q, G q ∂m.ν.map e) = ∑ i ∈ (D.A h).support, ∑ j ∈ (D.B f).support,
        ∫ q in W.region k x, D.entry h f i j q ∂m.ν.map e := by
  let : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
  let : BorelSpace (rationalPoints X.G ⧸ fixedCenter X) := ⟨rfl⟩
  let : IsClosed (fixedCenter X : Set (rationalPoints X.G)) := m.closed
  let : m.ν.Regular := m.compat.regular
  let e := Induction.quotientInversion (fixedCenter X)
  have : IsFiniteMeasureOnCompacts (m.ν.map e) := by
    constructor
    intro K hK
    rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top
  have hm := (W.compact k x).measurableSet
  have hi (i j) : IntegrableOn (D.entry h f i j) (W.region k x) (m.ν.map e) :=
    (D.continuous h f i j).continuousOn.integrableOn_compact (W.compact k x)
  have hr i := integrable_finsetSum (D.B f).support fun j _ => hi i j
  dsimp only
  rw [eval_cut, funext he, integral_indicator hm]
  refine ⟨IntegrableOn.integrable_indicator
    (integrable_finsetSum (D.A h).support fun i _ => hr i) hm, ?_⟩
  exact (integral_finsetSum (D.A h).support (fun i _ => hr i)).trans
    (Finset.sum_congr rfl fun i _ => integral_finsetSum (D.B f).support fun j _ => hi i j)

private theorem sum_constants {D : OrbitMatrix X} {n : ℕ} (U : Fin n → OrbitMatrixTerm.{u} D)
    (h f : SchwartzBruhat (rationalPoints X.G)) :
    (∑ l, ∫ r, ((U l).term.product r).value h f ∂(U l).term.dm) =
      ∑ i ∈ (D.A h).support, ∑ j ∈ (D.B f).support,
        ∑ l, ∫ r, ((U l).C r).pair h f i j ∂(U l).dm := by
  simp only [OrbitMatrixTerm.term_integral]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end OrbitWindow

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Sum the entrywise expansions and form the two distributions before evaluating at zero. -/
theorem orbitMatrixReduction : OrbitMatrixReduction.{u} := by
  intro A F _ _ _ _ _ X hX
  obtain ⟨m⟩ := OrbitWindow.center_measure X
  obtain ⟨W, hW⟩ := A X hX m
  let e := Induction.quotientInversion (fixedCenter X)
  let cut := fun k x => (W.region k x).indicator (fun _ => (1 : ℂ))
  refine ⟨fixedCenter X, le_rfl, m, OrbitWindow.compact_fiber _, W.Λ, W.group, W.v,
    cut, ?_, ?_⟩
  · intro k x C hC
    filter_upwards [W.exhaustive k x (e '' C) (hC.image e.continuous)] with n hn
    intro q hq
    have eq : leftQuotientProjection (le_refl (fixedCenter X)) q = q := by
      induction q using Quotient.inductionOn with
      | h g => rfl
    rw [eq] at hq
    exact Set.indicator_of_mem (hn ⟨q, hq, rfl⟩) _
  · intro s t
    obtain ⟨D, n, U, H⟩ := hW s t
    refine ⟨n, fun i => (U i).term, fun h f => ?_⟩
    obtain ⟨hz, he, has⟩ := H h f
    have hi := OrbitWindow.integrate_entries W D m h f _ he
    refine ⟨fun k x => (hi k x).1, fun hh i => (U i).zero_column h (hz hh), ?_⟩
    apply OrbitWindow.to_lattice (W := W)
    rw [show (∑ i, ∫ r, ((U i).term.product r).value h f ∂(U i).term.dm) = _ from
      OrbitWindow.sum_constants U h f]
    rw [funext fun k => funext fun x => (hi k x).2]
    exact OrbitWindow.sum_expansion (D.A h).support _ _ fun i =>
      OrbitWindow.sum_expansion (D.B f).support _ _ (has i)

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
