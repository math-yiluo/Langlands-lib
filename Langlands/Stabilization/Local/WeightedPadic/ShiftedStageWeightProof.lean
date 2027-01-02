import Langlands.Stabilization.Local.WeightedPadic.ShiftedStageWeight
import Langlands.Stabilization.Local.WeightedPadic.ShiftedLaurent
import Langlands.Stabilization.Local.WeightedPadic.ProjectedDenominatorProof
import Langlands.Stabilization.Local.WeightedPadic.ShiftedStageCompressionProof
import Langlands.Stabilization.Local.WeightedPadic.ShiftedStageIntertwiningProof
import Langlands.Stabilization.Local.WeightedPadic.FaceGalleryProof
import Langlands.Stabilization.Local.WeightedPadic.BlockComparisonProof

/-! # Specialization at the inner inducing parameter -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter WeightedReal FaceLaurent
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u v w r

open private FaceGallery.Level FaceGallery.Level.atParam FaceGallery.Level.compress
  FaceGallery.apply_sum FaceGallery.exists_level from
  Langlands.Stabilization.Local.WeightedPadic.FaceGalleryProof
open private RationalChambers.chamber_germ RationalChambers.shift_tendsto from
  Langlands.Stabilization.Local.WeightedPadic.BlockComparisonProof
open private StageOperators.product_unit StageOperators.extend_tendsto from
  Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof
open private FaceLaurent.shift_continuous from
  Langlands.Stabilization.Local.WeightedPadic.FaceLaurentProof

namespace ShiftedWeight

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
  {K : OpenSubgroup (rationalPoints X.G)} {f : SchwartzBruhat (rationalPoints X.G)}
  {π : TemperedOmega.{u} M} {τ : TemperedOmega.{u} N}
  {G : DescentGeometry C Q d} {ν : RealTorus Γ}

private theorem same_level [CharZero F] (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    {s : RealTorus Λ} (A A' : C.Compression π s f) (he : A'.level = A.level)
    (hs : s ∈ A.S) (hs' : s ∈ A'.S) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b), ∀ P ∈ parabolics R b, A.raw P ℓ = A'.raw P ℓ := by
  obtain ⟨i,hi⟩ := A.block.2.1.inclusion A'.block.2.1 he.le
  obtain ⟨j,hj⟩ := A'.block.2.1.inclusion A.block.2.1 he.ge
  let u : A.D.H ≃ₗ[ℂ] A'.D.H :=
    { i.toLinearMap with
      invFun := j
      left_inv := fun x => A.D.inj ((hj _).trans (hi x))
      right_inv := fun x => A'.D.inj ((hi _).trans (hj x)) }
  obtain ⟨hr,hp⟩ := twistedInduction.{u,v,0} C.baseChart e π hX hΛ
  obtain ⟨r,hr'⟩ := hr.exists
  obtain ⟨p,hp'⟩ := (hp r hr').1.exists
  have ht (x) : u (A.testOp x) = (1 : ℂ) • A'.testOp (u x) := by
    rw [one_smul]
    apply A'.D.inj
    change A'.D.incl (i (A.U (A.D.incl x))) = A'.D.incl (A'.U (A'.D.incl (i x)))
    rw [hi, hi]
    exact LinearMap.congr_fun ((A.factors r p hr' hp').symm.trans (A'.factors r p hr' hp')) _
  rw [eventually_all_finset]
  intro P hP
  filter_upwards [RationalChambers.chamber_germ hΛ A.block A'.block he.le hi ⟨hs,hs'⟩ P hP]
    with ℓ hℓ
  exact (ShiftedLaurent.trace u (A := RegularWeight.chamber b (A.D.J s) (A.D.opp s) P ℓ)
    (A' := RegularWeight.chamber b (A'.D.J s) (A'.D.opp s) P ℓ) hℓ ht).trans (one_mul _)

private theorem polynomial [CharZero F] (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    (A : FaceGallery.Level C π K f) : ∃ (I : Finset Λ) (T : Λ → (FaceGallery.Level.atParam A 0).D.H →L[ℂ] (FaceGallery.Level.atParam A 0).D.H),
      ∀ s, (FaceGallery.Level.atParam A s).testOp = ∑ y ∈ I, phase y s • T y := by
  obtain ⟨hres, hind⟩ := twistedInduction.{u,v,0} C.baseChart e π hX hΛ
  obtain ⟨R₀, hR⟩ := hres.exists
  obtain ⟨P, hP⟩ := (hind R₀ hR).1.exists
  have hpoly := ((hind R₀ hR).2 P hP).2.2.2.1
  obtain ⟨I, hI⟩ := PolynomialIntegration.polynomial P X.D.dg hpoly (tsupport f) f.hasCompactSupport
  obtain ⟨T, hT⟩ := hI f (subset_tsupport f)
  have he (s : RealTorus Λ) : (FaceGallery.Level.atParam A s).testOp = ∑ y ∈ I, phase y s • (FaceGallery.Level.compress A) (T y) := by
    have hmap := FaceGallery.apply_sum (V := C.Space π) (W := (FaceGallery.Level.atParam A 0).D.H) (FaceGallery.Level.compress A) I
      (P.integrated X.D.dg s f) s T (hT s)
    refine Eq.trans ?_ hmap
    apply ContinuousLinearMap.ext
    intro x
    change (FaceGallery.Level.atParam A s).U ((FaceGallery.Level.atParam A s).D.incl x) = (FaceGallery.Level.atParam A s).D.incl.leftInverse ((P.integrated X.D.dg s f).val ((FaceGallery.Level.atParam A s).D.incl x))
    rw [(FaceGallery.Level.atParam A s).factors R₀ P hR hP, LinearMap.comp_apply,
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (FaceGallery.Level.atParam A s).D.inj)]
  exact ⟨I, fun y => (FaceGallery.Level.compress A) (T y),he⟩

open ShiftedLaurent

private theorem composite_agreement {t : RealTorus Γ} (A : G.A.Compression τ t f)
    (ht : t ∈ A.S) {P U : Finset B} (hP : P ∈ parabolics R b) (hU : U ∈ parabolics R G.a)
    (hs : P ⊆ U) : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b),
    inducedFamily R b G.a A.raw P ℓ = A.raw U (extendParam b G.a ℓ) := by
  obtain ⟨g,hg,he⟩ := A.raw_germ ht
  filter_upwards [(StageOperators.extend_tendsto b G.a).eventually he] with ℓ hℓ
  have eq : inducedFamily R b G.a A.raw P ℓ = inducedFamily R b G.a g P ℓ := by
    unfold inducedFamily
    split
    · next ht => exact hℓ _ ht.choose_spec.1
    · rfl
  rw [eq, inducedFamily_eq_of_extension C.A.roots G.le hg hP hU hs, ← hℓ U hU]

private theorem one_chamber [CharZero F] (G : DescentGeometry C Q d) (m : InnerModel Q d τ ν π)
    (hΛ : FullLattice Λ) (hΓ : FullLattice Γ) (hX : AdmissibleCharacter X)
    (pull : RealTorus Λ →+ RealTorus Γ) (hd : DualProjection (projectLinear Q d e) pull)
    (A : FaceGallery.Level G.A τ K f) (W : C.Block π) {S : Set (RealTorus Λ)}
    (hW : C.IsWeightBlock π K W S)
    (i : W.H ≃ₗ[ℂ] (FaceGallery.Level.atParam A 0).D.H)
    (hi : ∀ x k, k ∈ C.baseChart.L.chart.K →
      ((FaceGallery.Level.atParam A 0).D.incl (i x)).val k = (m.T ((W.incl x).val k)).val 1)
    (T : ↥(parabolics R b)) :
    ∃ (O : Set (RealTorus Γ)) (c : RealTorus Γ → StrongDual ℝ b → ℂ),
      IsOpen O ∧ (∃ L : Set (RealTorus Λ), IsOpen L ∧ Dense L ∧ ∀ s ∈ S ∩ L, ν + pull s ∈ O) ∧
      (∀ O' ⊆ O, Fraction O' c) ∧
      (∀ t ∈ O, t ∈ (FaceGallery.Level.atParam A 0).S →
        ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b),
          inducedFamily R b G.a (FaceGallery.Level.atParam A t).raw T.val ℓ = c t ℓ) ∧
      (∀ s ∈ S, ν + pull s ∈ O → ∀ (Z : W.H →L[ℂ] W.H) (z : ℂ),
        (∀ x, i (Z x) = z • (FaceGallery.Level.atParam A (ν + pull s)).testOp (i x)) →
        ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b),
          weightedBlock (RegularWeight.chamber b (W.J s) (W.opp s) T.val ℓ) Z =
            z * c (ν + pull s) ℓ) := by
  let V := (FaceGallery.Level.atParam A 0).D
  let S' := (FaceGallery.Level.atParam A 0).S
  have hV : G.A.IsWeightBlock τ K V S' := (FaceGallery.Level.atParam A 0).block
  obtain ⟨U,hTU,j,a,a',J,J',ha,_,hdense,hagree,hcompare⟩ :=
    shiftedStageIntertwining projectedDenominator G m hΛ hΓ hX pull hd W V hW hV i hi T
  let : FiniteDimensional ℂ (V.K U.val) := (hV.2.2.2.2.2.1 U).1
  let : FiniteDimensional ℂ (W.K T.val) := (hW.2.2.2.2.2.1 T).1
  let φ := G.A.shift ∘ extendParam b G.a
  have hφ : Continuous φ := (FaceLaurent.shift_continuous G.A).comp (by
    rw [← coe_extendParamL]; exact (extendParamL b G.a).continuous)
  have h0 : φ 0 = 0 := by unfold φ; rw [Function.comp_apply, ← coe_extendParamL, map_zero]; rfl
  have htend (t : RealTorus Γ) : Tendsto (fun y => t + φ y) (𝓝 0) (𝓝 t) := by
    have h : Continuous (fun y => t + φ y) := continuous_const.add hφ
    simpa only [h0,add_zero] using h.tendsto 0
  let O := J.regular ∩ J'.regular
  have ho : IsOpen O := (StandardChart.open_regular J).inter (StandardChart.open_regular J')
  let c (t : RealTorus Γ) (ℓ : StrongDual ℝ b) :=
    weightedBlock (op J J' φ t ℓ) (FaceGallery.Level.atParam A t).testOp
  refine ⟨O,c,ho,?_,?_,?_,?_⟩
  · obtain ⟨o,l,o',l'⟩ := hdense ν
    refine ⟨_,o.inter o',l.inter_of_isOpen_left l' o,?_⟩
    rintro s ⟨hs,h₁,h₂⟩
    have h0' : G.A.shift (extendParam b G.a 0) = 0 := h0
    have hc := hcompare s 0
    dsimp only at hc
    rw [h0', add_zero, show C.shift 0 = 0 from rfl, add_zero] at hc
    exact ⟨⟨h₁,(hc hs h₁ h₂).1⟩,h₂,(hc hs h₁ h₂).2.1⟩
  · intro O' hO'
    obtain ⟨I,p,hp⟩ := polynomial hΓ hX A
    unfold c
    simp_rw [hp]
    exact ((fraction J J' φ hφ h0 hO').comp (Operator.polynomial I p)).trace
  · intro t ht ht'
    have hnear : ∀ᶠ y in 𝓝 (0 : StrongDual ℝ b),
        V.J t U.val (extendParam b G.a y) = J.imaginary (t + φ y) ∧
        V.opp t U.val (extendParam b G.a y) = J'.imaginary (t + φ y) := by
      filter_upwards [(htend t).eventually ((ho.inter hV.2.2.1).eventually_mem ⟨ht,ht'⟩)] with y hy
      exact hagree t _ hy.2 hy.1.1.1 hy.1.2.1
    have hh : Tendsto (fun y : StrongDual ℝ b => (2 : ℝ)⁻¹ • y) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero,id_eq] using
        (tendsto_id (α := StrongDual ℝ b) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹
    have hz := hnear.self_of_nhds
    rw [← coe_extendParamL, map_zero] at hz
    filter_upwards [composite_agreement (G := G) (FaceGallery.Level.atParam A t) ht'
      T.property U.property hTU, hnear, hh.eventually hnear] with ℓ he h1 h2
    rw [he]
    unfold c
    apply congrArg (fun X => weightedBlock X (FaceGallery.Level.atParam A t).testOp)
    change RegularWeight.chamber G.a (V.J t) (V.opp t) U.val (extendParam b G.a ℓ) = _
    simp only [RegularWeight.chamber, RegularWeight.product, op, term, ← coe_extendParamL,
      map_smul, hz.1, hz.2] at h1 h2 ⊢
    rw [h1.1,h2.1,h2.2]
  · intro s hs ht Z z hZ
    let t := ν + pull s
    let D := fun y => J.imaginary (t + φ y)
    let D' := fun y => J'.imaginary (t + φ y)
    have h : ∀ᶠ y in 𝓝 (0 : StrongDual ℝ b),
        (∀ x, j (W.J s T.val y x) = a • D y (i x)) ∧
        (∀ x, i (W.opp s T.val y x) = a' • D' y (j x)) := by
      filter_upwards [(htend t).eventually (ho.eventually_mem ht),
        (RationalChambers.shift_tendsto C s).eventually (hW.2.2.1.eventually_mem hs)] with y hy hy'
      exact (hcompare s y hy' hy.1.1 hy.2.1).2.2
    have hr := (hW.2.2.2.2.2.2.2.2 s hs).1
    have hd0 : (D 0).IsInvertible := by simp only [D,h0,add_zero]; exact ht.1.2
    have hu : ∀ᶠ y in 𝓝 (0 : StrongDual ℝ b), IsUnit ((D' y).comp (D y)) := by
      filter_upwards [(htend t).eventually (ho.eventually_mem ht)] with y hy
      exact ShiftedLaurent.unit (hy.2.2.comp hy.1.2)
    have hc := ShiftedLaurent.compare (J := W.J s T.val) (A := W.opp s T.val)
      (J' := D) (A' := D') (c' := a') i j.toContinuousLinearEquiv.toContinuousLinearMap ha
      (hr.base T.val T.property).1 hd0 (StageOperators.product_unit hr T.property) hu h
    filter_upwards [hc] with y hy
    exact ShiftedLaurent.trace i
      (A := RegularWeight.chamber b (W.J s) (W.opp s) T.val y) (A' := op J J' φ t y) hy hZ

private theorem divide {c c' : Finset B → StrongDual ℝ b → ℂ} {w z : ℂ} (hz : z ≠ 0)
    (hw : HasWeight R b c w)
    (he : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b), ∀ T ∈ parabolics R b, c T ℓ = z * c' T ℓ) :
    HasWeight R b c' (z⁻¹ * w) := by
  unfold HasWeight at hw ⊢
  refine ((tendsto_const_nhds (x := z⁻¹)).mul hw).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with ℓ hℓ
  simp only [cM, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [hℓ T hT, ← mul_assoc, inv_mul_cancel_left₀ hz]

private theorem induced_congr {A A' : Finset B → StrongDual ℝ G.a → ℂ}
    (h : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ G.a), ∀ P ∈ parabolics R G.a, A P ℓ = A' P ℓ) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b), ∀ P ∈ parabolics R b,
      inducedFamily R b G.a A P ℓ = inducedFamily R b G.a A' P ℓ := by
  filter_upwards [(StageOperators.extend_tendsto b G.a).eventually h] with ℓ hℓ P _
  unfold inducedFamily
  split
  · next ht => exact hℓ _ ht.choose_spec.1
  · rfl

end ShiftedWeight

open ShiftedWeight

set_option maxHeartbeats 3400000 in
theorem shiftedStageWeight : ShiftedStageWeightStatement.{u,v,w,r} := by
  intro hb hb' F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G τ π ν m hΛ hΓ hX
    J hJ f hcont K hK hf g hg S hd hS
  obtain ⟨pull,hpull,-⟩ := existsUnique_dualProjection hΓ (projectLinear Q d e)
  have hk : K.toSubgroup ≤ C.baseChart.L.chart.K := by
    rw [RationalChambers.baseChart,G.compact] at hK
    exact hK
  obtain ⟨W,U,hW⟩ := (hb C π hΛ).1 K hk
  obtain ⟨A⟩ := FaceGallery.exists_level hb' hΓ hX G.A τ hK hf
  let V := (FaceGallery.Level.atParam A 0).D
  let U' := (FaceGallery.Level.atParam A 0).S
  have hV : G.A.IsWeightBlock τ K V U' := (FaceGallery.Level.atParam A 0).block
  obtain ⟨i,hi,hf'⟩ := shiftedStageCompression G m hΛ hΓ hX pull hpull W V hW hV
  choose O c ho hL hr he he' using one_chamber G m hΛ hΓ hX pull hpull A W hW i hi
  let Ω := ⋂ T, O T
  have hΩ : IsOpen Ω := isOpen_iInter_of_finite ho
  let a (t : RealTorus Γ) (P : Finset B) := if h : P ∈ parabolics R b then c ⟨P,h⟩ t else 0
  have hfrac (T) (hT : T ∈ parabolics R b) : Fraction Ω (fun t => a t T) := by
    simp only [a,dite_eq_left hT]
    exact hr ⟨T,hT⟩ Ω (Set.iInter_subset _ _)
  have hgeneric (t) (ht : t ∈ (S ∩ U') ∩ Ω) : HasWeight R b (a t) (g t) := by
    obtain ⟨D',hl,ht',hw⟩ := hS t ht.1.1
    have hs := same_level hΓ hX D' (FaceGallery.Level.atParam A t) hl.symm ht' ht.1.2
    apply (hw.congr (induced_congr (G := G) hs)).congr
    rw [eventually_all_finset]
    intro T hT
    simp only [a,dite_eq_left hT]
    exact he ⟨T,hT⟩ t (Set.mem_iInter.mp ht.2 _) ht.1.2
  choose D₀ ho₀ hd₀ hm using hL
  have : CompactSpace (RealTorus Λ) := hΛ.compact
  have : T2Space (RealTorus Λ) := (spectralMeasure Λ hΛ).2.1
  have hD : Dense (U ∩ ⋂ T, D₀ T) :=
    hW.2.2.2.1.inter_of_isOpen_left (dense_iInter_of_isOpen ho₀ hd₀) hW.2.2.1
  let x := e ((Weighted.twistedHeight M.α).height (Q.L.chart.j 1))
  have eq : (fun s => J π s f) = fun s => phase x s * g (ν + pull s) := by
    apply Continuous.ext_on hD hcont ((phase_continuous x).mul
      (hg.comp (continuous_const.add (ShiftedLaurent.continuous_pull hΓ hpull))))
    intro s hs
    let t := ν + pull s
    have ht : t ∈ Ω := Set.mem_iInter.mpr fun T => hm T s ⟨hs.1,Set.mem_iInter.mp hs.2 T⟩
    let A' := FaceGallery.Level.atParam A t
    obtain ⟨Z,hZ,hTest⟩ := hf' s f A'.U A'.factors
    let Y : C.Compression π s f := ⟨K,W,U,hW,Z,hZ⟩
    have hw : HasWeight R b Y.raw (J π s f) := by
      rw [← Y.value_eq hJ]
      exact Y.hasWeight_of_compares (Y.compares_of_raw hs.1 (Eventually.of_forall fun _ _ _ => rfl))
    have hx : phase x s ≠ 0 := Complex.exp_ne_zero _
    have ha : HasWeight R b (a t) ((phase x s)⁻¹ * J π s f) := by
      apply divide hx hw
      rw [eventually_all_finset]
      intro T hT
      simp only [a,dite_eq_left hT]
      exact he' ⟨T,hT⟩ s hs.1 (Set.mem_iInter.mp ht _) Y.testOp (phase x s) hTest
    have h := ShiftedLaurent.specialize C.A.roots C.A.flat hΩ hfrac hg
      (hd.inter_of_isOpen_right hV.2.2.2.1 hV.2.2.1) hgeneric ht ha
    exact (mul_inv_cancel_left₀ hx (J π s f)).symm.trans (congrArg (phase x s * ·) h)
  have hzero : phase x 0 = 1 := by
    change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
    rw [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  simpa only [hzero,one_mul,map_zero,add_zero] using congrFun eq 0

end Langlands.Stabilization.Local.WeightedPadic
