import Langlands.Stabilization.Local.WeightedPadic.FixedCoordinates

/-! # A simultaneous regular set for standard pairs on fixed spaces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)
  (N : OpenSubgroup (rationalPoints X.G))

namespace RationalChambers

private theorem common (P Q : ↥(parabolics R a)) : CommonLevi (C.chart P) (C.chart Q) :=
  ⟨(C.inclusions P).trans (C.inclusions Q).symm, (C.origins P).trans (C.origins Q).symm,
    (C.A.sameCompact P).trans (C.A.sameCompact Q).symm⟩

private theorem regular_add {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (T : ↥(parabolics R a))
    {J : IntertwinerFraction Λ H K} (hJ : J.Relative (C.chart T) e)
    {s t : RealTorus Λ} (hs : s ∈ J.regular) (ht : C.Ambient t) : s + t ∈ J.regular := by
  have h (x : Λ) (hx : x ∈ J.num.support ∪ J.den.support) : phase x (s + t) = phase x s := by
    rw [phase_add, ht, mul_one]
    apply (C.relative x).mpr
    refine Eq.trans ?_ (hJ x hx)
    apply Subtype.ext
    funext χ
    change (e.symm x).val (Weighted.leviFixedCharacter L.L χ) =
      (e.symm x).val (Weighted.leviFixedCharacter (C.chart T).L χ)
    apply congrArg (e.symm x).val
    apply Subtype.ext
    exact congrArg (fun f => characterRestrict f χ.val) (C.inclusions T).symm
  have hd : laurent J.den (fun x => phase x (s+t)) = laurent J.den (fun x => phase x s) :=
    Finset.sum_congr rfl fun x hx =>
      congrArg (fun z : ℂ => z • J.den x) (h x (Finset.mem_union_right _ hx))
  have hn : laurent J.num (fun x => phase x (s+t)) = laurent J.num (fun x => phase x s) :=
    Finset.sum_congr rfl fun x hx =>
      congrArg (fun z : ℂ => z • J.num x) (h x (Finset.mem_union_left _ hx))
  refine ⟨hd.trans_ne hs.1, ?_⟩
  unfold IntertwinerFraction.imaginary IntertwinerFraction.value
  rw [hd, hn]
  exact hs.2

private abbrev Coord (n : ℕ) := EuclideanSpace ℂ (Fin n)

private structure Pair {n : ℕ} (i : Coord n →ₗ[ℂ] sections C.baseChart e τ 0)
    (T : ↥(parabolics R a)) where
  k : ℕ
  j : Coord k →ₗ[ℂ] sections (C.chart T) e τ 0
  m : RadicalMeasure C.baseChart (C.chart T)
  m' : RadicalMeasure (C.chart T) C.baseChart
  J : IntertwinerFraction Λ (Coord n) (Coord k)
  O : IntertwinerFraction Λ (Coord k) (Coord n)
  fixed : FixedBlock (C.chart T) e τ N j
  fwd : J.Continues C.baseChart (C.chart T) e τ m i j
  rev : O.Continues (C.chart T) C.baseChart e τ m' j i
  rel : J.Relative C.baseChart e
  rel' : O.Relative (C.chart T) e
  op : IsOpen (J.regular ∩ O.regular)
  dense : Dense (J.regular ∩ O.regular)

variable [CharZero F]

private theorem pair_exists (hst : StandardIntertwiningStatement.{u,v,0,0,0})
    (hl : FullLattice Λ) (hn : N.toSubgroup ≤ C.baseChart.L.chart.K)
    {n : ℕ} (i : Coord n →ₗ[ℂ] sections C.baseChart e τ 0) (hi : FixedBlock C.baseChart e τ N i)
    (T : ↥(parabolics R a)) : Nonempty (Pair C τ N i T) := by
  obtain ⟨⟨m⟩, hflat, hf⟩ := hst C.baseChart (C.chart T) e τ (C.common C.A.base T) hl
  obtain ⟨⟨m'⟩, _, hg⟩ := hst (C.chart T) C.baseChart e τ (C.common T C.A.base) hl
  obtain ⟨_, _, hp, hq⟩ := hflat N
  have hp' := hp.of_le_compact hn
  have hq' : FlatLevel (C.chart T) N := hq.of_le_compact (by
    change _ ≤ (C.A.parabolic T).chart.K
    rw [C.A.sameCompact T]
    exact hn)
  obtain ⟨k, j, hj⟩ := FixedBlock.exists_euclidean (C.chart T) e τ N (C.A.factor T)
  obtain ⟨⟨J, hJ, hrel⟩, hf'⟩ := hf m N i j hp' hq' hi hj
  obtain ⟨⟨O, hO, hrel'⟩, hg'⟩ := hg m' N j i hq' hp' hj hi
  obtain ⟨ho, hd, _⟩ := hf' J hJ
  obtain ⟨ho', hd', _⟩ := hg' O hO
  exact ⟨⟨k, j, m, m', J, O, hj, hJ, hO, hrel, hrel', ho.inter ho',
    hd.inter_of_isOpen_right hd' ho'⟩⟩

set_option maxHeartbeats 600000 in
/-- A common open dense regular locus and a choice of both standard operators
for every chamber at the prescribed level. -/
theorem standardPairs (hst : StandardIntertwiningStatement.{u,v,0,0,0})
    (hl : FullLattice Λ) (hn : N.toSubgroup ≤ C.baseChart.L.chart.K) :
    ∃ D S, C.HasStandardPairs τ N D S := by
  obtain ⟨n, i, hi⟩ := FixedBlock.exists_euclidean C.baseChart e τ N (C.A.factor C.A.base)
  let p := fun T => Classical.choice (C.pair_exists τ N hst hl hn i hi T)
  let r := fun T : Finset B => if h : T ∈ parabolics R a then (⟨T, h⟩ : ↥(parabolics R a)) else C.A.base
  let V := fun T => (p T).J.regular ∩ (p T).O.regular
  let S := ⋂ T, V T
  let D : C.Block τ :=
    { H := Coord n
      incl := i
      inj := hi.1
      K := fun T => Coord (p (r T)).k
      J := fun s T => if T ∈ parabolics R a then
          fun l => (p (r T)).J.imaginary (s + C.shift l) else 0
      opp := fun s T => if T ∈ parabolics R a then
          fun l => (p (r T)).O.imaginary (s + C.shift l) else 0
      numerator := 0
      denominator := 0 }
  have : CompactSpace (RealTorus Λ) := hl.compact
  have : T2Space (RealTorus Λ) := (spectralMeasure Λ hl).2.1
  have ho : ∀ T, IsOpen (V T) := fun T => (p T).op
  refine ⟨D, S, hn, hi, isOpen_iInter_of_finite ho,
    dense_iInter_of_isOpen ho (fun T => (p T).dense), ?_, ?_, ?_⟩
  · intro s hs t ht
    refine Set.mem_iInter.mpr fun T => ?_
    have hv : s ∈ V T := Set.mem_iInter.mp hs T
    exact ⟨C.regular_add C.A.base (p T).rel hv.1 ht, C.regular_add T (p T).rel' hv.2 ht⟩
  · intro T
    have hr : r T.val = T := dite_eq_left T.prop
    have hpair (U : ↥(parabolics R a)) (he : U = T) :
        ∃ (j : Coord (p U).k →ₗ[ℂ] sections (C.chart T) e τ 0)
          (m : RadicalMeasure C.baseChart (C.chart T)) (m' : RadicalMeasure (C.chart T) C.baseChart),
          FixedBlock (C.chart T) e τ N j ∧
          (p U).J.Continues C.baseChart (C.chart T) e τ m i j ∧
          (p U).O.Continues (C.chart T) C.baseChart e τ m' j i ∧
          (p U).O.Relative (C.chart T) e := by
      subst U
      exact ⟨(p T).j, (p T).m, (p T).m', (p T).fixed, (p T).fwd, (p T).rev, (p T).rel'⟩
    obtain ⟨j, m, m', hfix, hf, hg, hrel'⟩ := hpair (r T.val) hr
    refine ⟨inferInstanceAs (FiniteDimensional ℂ (Coord (p (r T.val)).k)), j, m, m',
      (p (r T.val)).J, (p (r T.val)).O, hfix, hf, hg, (p (r T.val)).rel, hrel',
      Set.iInter_subset V (r T.val), ?_⟩
    intro s l
    simp only [D, ite_eq_left T.prop, and_self]
  · intro T hT s
    simp only [D, ite_eq_right hT, and_self]

open WeightedReal.RegularWeight

omit [CharZero F] in
private theorem smooth_phase (s : RealTorus Λ) (x : Λ) :
    ContDiff ℝ ∞ (fun l => phase x (s + C.shift l)) := by
  simp only [phase_add, shift, phase_mk, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe]
  have hc : ContDiff ℝ ∞ (fun l : StrongDual ℝ a => (l (C.realize x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.clm_apply contDiff_const)
  exact contDiff_const.mul (hc.mul contDiff_const).cexp

omit [CharZero F] in
private theorem smooth_fraction {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (J : IntertwinerFraction Λ H K)
    {s : RealTorus Λ} (hs : s ∈ J.regular) :
    ∀ᶠ l in 𝓝 (0 : StrongDual ℝ a), ContDiffAt ℝ ∞ (fun y => J.imaginary (s + C.shift y)) l := by
  have hden : ContDiff ℝ ∞ (fun y => laurent J.den (fun x => phase x (s + C.shift y))) := by
    unfold laurent Finsupp.sum
    exact ContDiff.sum fun x _ => (C.smooth_phase s x).smul contDiff_const
  have hnum : ContDiff ℝ ∞ (fun y => laurent J.num (fun x => phase x (s + C.shift y))) := by
    unfold laurent Finsupp.sum
    exact ContDiff.sum fun x _ => (C.smooth_phase s x).smul contDiff_const
  have hn : laurent J.den (fun x => phase x (s + C.shift 0)) ≠ 0 := by
    rw [show C.shift 0 = 0 from rfl, add_zero]
    exact hs.1
  filter_upwards [hden.continuous.continuousAt.eventually_ne hn] with l hl
  exact (hden.contDiffAt.inv hl).smul hnum.contDiffAt

variable {C τ N} {D : C.Block τ} {S : Set (RealTorus Λ)}

set_option maxHeartbeats 500000 in
/-- Invertibility and smoothness follow from the fractions themselves. Only
the adjacent identities are used from the wall hypothesis. -/
theorem HasStandardPairs.regularData (h : C.HasStandardPairs τ N D S)
    (hw : ChamberWallStatement.{u,v,r}) (hl : FullLattice Λ) (s : RealTorus Λ) (hs : s ∈ S) :
    RegularData R a (D.J s) (D.opp s) := by
  refine ⟨?_, ?_, hw C τ hl N D S h s hs⟩
  · intro T hT
    obtain ⟨_, _, _, _, J, O, _, _, _, _, _, hr, he⟩ := h.2.2.2.2.2.1 ⟨T, hT⟩
    obtain ⟨hJ, hO⟩ := hr hs
    obtain ⟨hj, ho⟩ := he s 0
    rw [show C.shift 0 = 0 from rfl, add_zero] at hj ho
    unfold product
    rw [hj, ho]
    have hi := hO.2.comp hJ.2
    exact ⟨hJ.2, isUnit_iff_exists.mpr ⟨_, hi.self_comp_inverse, hi.inverse_comp_self⟩⟩
  · rw [eventually_all_finset]
    intro T hT
    obtain ⟨_, _, _, _, J, O, _, _, _, _, _, hr, he⟩ := h.2.2.2.2.2.1 ⟨T, hT⟩
    obtain ⟨hJ, hO⟩ := hr hs
    rw [funext (fun l => (he s l).1), funext (fun l => (he s l).2)]
    exact (C.smooth_fraction J hJ).and (C.smooth_fraction O hO)

end RationalChambers
end Langlands.Stabilization.Local.WeightedPadic
