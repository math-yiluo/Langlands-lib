import Langlands.Covering.KazhdanPatterson.KPWeylTorusPowerIntegral
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.WeylTorusAffineHaar
import Langlands.BaseChange.RegularCentralizerCompact
import Langlands.Analysis.Local.WeightedProductChart
import Langlands.Analysis.CountableBranchPushforward
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Group.Integral

/-! # Integration of the power map on a rational Weyl torus -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Set _root_.Topology Metric BaseChange JacquetLanglands
open scoped NNReal ENNReal

namespace PowerIntegral

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] (p : G →* G)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem finite_kernel (hp : Continuous p) (hK : HasLargestCompactOpenSubgroup G)
    (ht : ∀ x ∈ p.ker, IsOfFinOrder x) {B : Set G} (hB : IsOpen B) (h1 : 1 ∈ B)
    (hi : InjOn p B) : Finite p.ker := by
  obtain ⟨K, hc, hmax⟩ := hK
  have hs : (p.ker : Set G) ⊆ K := by
    intro x hx
    have := finite_zpowers.mpr (ht x hx)
    exact hmax (Subgroup.zpowers x) (Set.finite_coe_iff.mp this).isCompact
      (Subgroup.mem_zpowers x)
  have hclosed : IsClosed (p.ker : Set G) := isClosed_eq hp continuous_const
  have : CompactSpace p.ker := isCompact_iff_compactSpace.mp (hc.of_isClosed_subset hclosed hs)
  have : DiscreteTopology p.ker := by
    apply discreteTopology_of_isOpen_singleton_one
    have he : ({1} : Set p.ker) = Subtype.val ⁻¹' B := by
      ext x
      constructor
      · rintro (rfl : x = 1)
        exact h1
      · intro hx
        exact Subtype.ext (hi hx h1 ((p.mem_ker.mp x.property).trans (map_one p).symm))
    rw [he]
    exact hB.preimage continuous_subtype_val
  exact finite_of_compact_of_discrete

private def kerEquiv (x : G) : p.ker ≃ {y // p y = p x} where
  toFun k := ⟨k.val * x, by rw [map_mul, p.mem_ker.mp k.property, one_mul]⟩
  invFun y := ⟨y.val * x⁻¹, by rw [p.mem_ker, map_mul, map_inv, y.property, mul_inv_cancel]⟩
  left_inv k := Subtype.ext (mul_inv_cancel_right _ _)
  right_inv y := Subtype.ext (inv_mul_cancel_right _ _)

private theorem map_power (hp : Continuous p) [Finite p.ker] {B : Set G}
    (hB : IsOpen B) (hc : IsCompact B) (h1 : 1 ∈ B) (hi : InjOn p B) (d : ℝ≥0)
    (hm : ((d • μ).restrict B).map p = μ.restrict (p '' B)) :
    (d • μ).map p = (Nat.card p.ker : ℝ≥0∞) • μ.restrict (range p) := by
  refine Analysis.map_eq_smul_restrict_range_of_locally p (d • μ) μ hp.measurable ?_
    Nat.card_pos ?_
  · intro x
    let a := Homeomorph.mulLeft x
    let b := Homeomorph.mulLeft (p x)
    have he : p ∘ a = b ∘ p := funext fun y => map_mul p x y
    have hinj : InjOn p (a '' B) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
      exact congrArg a (hi hu hv (b.injective
        ((congrFun he u).symm.trans (h.trans (congrFun he v)))))
    have : CompactSpace (a '' B) := isCompact_iff_compactSpace.mp (hc.image a.continuous)
    refine ⟨a '' B, ⟨1, h1, mul_one _⟩, a.isOpenMap _ hB,
      ((hp.comp continuous_subtype_val).isClosedEmbedding hinj.injective).measurableEmbedding, ?_⟩
    have ha : (d • μ).map a = d • μ := map_mul_left_eq_self _ x
    have hb : μ.map b = μ := map_mul_left_eq_self _ (p x)
    have h := Analysis.map_restrict_image_of_embedding a.measurableEmbedding (d • μ) B
    rw [ha] at h
    rw [← h, Measure.map_map hp.measurable a.continuous.measurable, he,
      ← Measure.map_map b.continuous.measurable hp.measurable, hm,
      Analysis.map_restrict_image_of_embedding b.measurableEmbedding, hb,
      ← image_comp, ← image_comp, he]
  · rintro _ ⟨x, rfl⟩
    exact Nat.card_congr (kerEquiv p x).symm

end Group

section Chart

variable {F A : Type} [NontriviallyNormedField F]
    [NormedRing A] [NormedAlgebra F A]

private theorem power_derivative (n : ℕ) :
    HasStrictFDerivAt (fun x : A => (x + 1) ^ n - 1)
      ((n : F) • ContinuousLinearMap.id F A) 0 := by
  have h := ((((hasStrictFDerivAt_id (𝕜 := F) (0 : A)).add_const 1).pow' n).sub_const 1)
  apply h.congr_fderiv
  simp only [id_eq, zero_add, one_pow, MulOpposite.op_one, one_smul, Finset.sum_const,
    Finset.card_range]
  exact (Nat.cast_smul_eq_nsmul F n _).symm

variable [IsUltrametricDist A] [ProperSpace A] [MeasurableSpace A] [BorelSpace A]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G]

private theorem chart_branch (μ : Measure G) (ξ : Measure A) [ξ.IsAddHaarMeasure]
    (q : G → A) (hq : IsOpenEmbedding q) (hq1 : q 1 = 0)
    (U : OpenSubgroup G) (c : ℝ≥0)
    (hμ : (μ.restrict (U : Set G)).map q = c • ξ.restrict (q '' (U : Set G)))
    (p : G → G) (hp : Continuous p) (hU : MapsTo p U U)
    (ψ : A → A) (hψ : Continuous ψ) (he : q ∘ p = ψ ∘ q)
    (L : A ≃L[F] A) (hL : HasStrictFDerivAt ψ (L : A →L[F] A) 0)
    (d : ℝ≥0) (hd : d ≠ 0) (hscale : ξ.map L = d⁻¹ • ξ) :
    ∃ B : Set G, IsOpen B ∧ IsCompact B ∧ 1 ∈ B ∧ InjOn p B ∧
      ((d • μ).restrict B).map p = μ.restrict (p '' B) := by
  have hneigh : q '' (U : Set G) ∈ 𝓝 (0 : A) :=
    (hq.isOpenMap _ U.isOpen).mem_nhds ⟨1, U.one_mem, hq1⟩
  obtain ⟨R, hR, hchange⟩ := Analysis.local_map_restrict_eq_of_hasStrictFDerivAt ξ L hL
  obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.mp hneigh
  let r := min s R
  have hr : 0 < r := lt_min hs hR
  let D := closedBall (0 : A) r
  let B := q ⁻¹' D
  have hD : D ⊆ q '' (U : Set G) := (closedBall_subset_closedBall (min_le_left s R)).trans hsU
  have hB : B ⊆ (U : Set G) := (preimage_mono hD).trans (preimage_image_eq _ hq.injective).le
  have hBD : q '' B = D := image_preimage_eq_of_subset (hD.trans (image_subset_range _ _))
  have ho : IsOpen B := (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage hq.continuous
  have hcompact : IsCompact B := hq.isEmbedding.isCompact_iff.mpr (hBD.symm ▸ isCompact_closedBall _ _)
  obtain ⟨hbij, hpush⟩ := hchange r ⟨hr, min_le_right _ _⟩
  refine ⟨B, ho, hcompact, show q 1 ∈ D by rw [hq1]; exact mem_closedBall_self hr.le, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hq.injective (hbij.injOn hx hy ((congrFun he x).symm.trans
      ((congrArg q hxy).trans (congrFun he y))))
  have hs₁ := Analysis.map_restrict_subset_of_eq hq.measurableEmbedding μ ξ ho.measurableSet hB hμ
  have hs₂ := Analysis.map_restrict_subset_of_eq hq.measurableEmbedding μ ξ
    (hcompact.image hp).measurableSet (image_subset_iff.mpr (hB.trans hU)) hμ
  rw [hBD] at hs₁
  rw [← image_comp, he, image_comp, hBD] at hs₂
  rw [hscale, Measure.restrict_smul] at hpush
  apply hq.measurableEmbedding.map_injective
  rw [hs₂, Measure.restrict_smul, Measure.map_map hq.continuous.measurable hp.measurable,
    he, ← Measure.map_map hψ.measurable hq.continuous.measurable,
    Measure.map_smul _ hq.continuous.measurable.aemeasurable, hs₁,
    Measure.map_smul _ hψ.measurable.aemeasurable, Measure.map_smul _ hψ.measurable.aemeasurable,
    hpush, smul_comm d c, smul_smul d d⁻¹, mul_inv_cancel₀ hd, one_smul]

end Chart
section Integration

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (p : G →* G)

private theorem integral_of_map [Fintype p.ker] (hp : Continuous p) (d : ℝ≥0)
    (hm : (d • μ).map p = (Nat.card p.ker : ℝ≥0∞) • μ.restrict (range p))
    (f g : G → ℂ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hz : ∀ y ∉ range p, g y = 0) (R : Set G) (hr : ∀ᵐ y ∂μ, y ∈ R)
    (hs : ∀ x, p x ∈ R → g (p x) = ∑ k : p.ker, f (k.val * x)) :
    (∫ y, g y ∂μ) = d • ∫ x, f x ∂μ := by
  have hr' : ∀ᵐ x ∂d • μ, p x ∈ R := by
    apply ae_of_ae_map hp.measurable.aemeasurable
    rw [hm]
    exact ae_smul_measure (hr.filter_mono (ae_mono restrict_le_self)) _
  have hg' : AEStronglyMeasurable g ((d • μ).map p) := by
    rw [hm]
    exact hg.aestronglyMeasurable.restrict.smul_measure _
  have h : (∫ y, g y ∂(d • μ).map p) = ∫ x, ∑ k : p.ker, f (k.val * x) ∂d • μ := by
    rw [integral_map hp.measurable.aemeasurable hg']
    exact integral_congr_ae (hr'.mono hs)
  rw [hm, integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_smul_nnreal_measure, integral_finsetSum _ (fun k _ => hf.comp_mul_left k.val)] at h
  simp only [integral_mul_left_eq_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.toReal_natCast, Nat.card_eq_fintype_card, NNReal.smul_def, Complex.real_smul,
    Complex.ofReal_natCast] at h
  have hn : (Fintype.card p.ker : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [h, NNReal.smul_def, Complex.real_smul, mul_left_comm]

end Integration

section Polynomial

open _root_.Polynomial

variable {F : Type} [Field F] {r m : ℕ} {a : GeneralLinear r F}

-- Restrict the characteristic polynomial resultant to the centralizer algebra.
private theorem regular_polynomial (ha : IsRegularSemisimple a)
    (b : Module.Basis (Fin m) F (weylTorusAlgebra a)) :
    ∃ p : MvPolynomial (Fin m) F, p ≠ 0 ∧ ∀ x : weylTorusAlgebra a,
      x.val.charpoly.Separable ↔ MvPolynomial.eval (b.equivFun x) p ≠ 0 := by
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) F) :=
    Matrix.of fun i j => ∑ k, MvPolynomial.X k * MvPolynomial.C ((b k).val i j)
  have he (x : weylTorusAlgebra a) : M.map (MvPolynomial.eval (b.equivFun x)) = x.val := by
    have hx := b.equivFun.symm_apply_apply x
    rw [Module.Basis.equivFun_symm_apply] at hx
    have hv := congrArg (weylTorusAlgebra a).val hx
    rw [_root_.map_sum] at hv
    ext i j
    refine Eq.trans ?_ (congrArg (fun z : Matrix (Fin r) (Fin r) F => z i j) hv)
    simp [M, Matrix.sum_apply]
  let p := M.charpoly.resultant M.charpoly.derivative r (r - 1)
  have hcrit (x : weylTorusAlgebra a) :
      x.val.charpoly.Separable ↔ MvPolynomial.eval (b.equivFun x) p ≠ 0 := by
    have hp : MvPolynomial.eval (b.equivFun x) p =
        x.val.charpoly.resultant x.val.charpoly.derivative r (r - 1) := by
      unfold p
      rw [← resultant_map_map, ← derivative_map, ← Matrix.charpoly_map, he]
    let q := x.val.charpoly
    have hmonic : q.Monic := Matrix.charpoly_monic _
    have hdeg : q.natDegree = r := by simp [q, Matrix.charpoly_natDegree_eq_dim]
    have hder : q.derivative.natDegree ≤ r - 1 := hdeg ▸ natDegree_derivative_le q
    have hr : q.resultant q.derivative r (r - 1) = q.resultant q.derivative := calc
      _ = q.resultant q.derivative r (q.derivative.natDegree +
          (r - 1 - q.derivative.natDegree)) := by rw [Nat.add_sub_of_le hder]
      _ = _ := by
        rw [resultant_add_right_deg _ _ _ _ _ le_rfl, ← hdeg, coeff_natDegree,
          hmonic.leadingCoeff, one_pow, one_mul]
    rw [hp, hr, ← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime hmonic, separable_def]
  refine ⟨p, ?_, hcrit⟩
  let x : weylTorusAlgebra a := ⟨a.val, by simp [weylTorusAlgebra, Subalgebra.mem_centralizer_iff]⟩
  intro hp
  exact (hcrit x).mp ha (by rw [hp, map_zero])

end Polynomial

section Conull

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} {a : GeneralLinear r F}

private theorem ae_regular_units (ha : IsRegularSemisimple a)
    [MeasurableSpace (weylTorusAlgebra a)ˣ] [BorelSpace (weylTorusAlgebra a)ˣ]
    (μ : Measure (weylTorusAlgebra a)ˣ) [μ.IsHaarMeasure] :
    ∀ᵐ u ∂μ, u.val.val.charpoly.Separable := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let A := weylTorusAlgebra a
  let M := Matrix (Fin r) (Fin r) F
  let : IsTopologicalRing M := Matrix.topologicalRing
  let : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin r → Fin r → F))
  let : IsTopologicalRing A := Subring.instIsTopologicalRing A.toSubring
  let : Module.Finite F A := A.toSubmoduleEquiv.finiteDimensional
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : SecondCountableTopology A := IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let m := Module.finrank F A
  let b := Module.finBasis F A
  let e : A ≃L[F] (Fin m → F) := b.equivFun.toContinuousLinearEquiv
  let : LocallyCompactSpace A := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have hu := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : SecondCountableTopology Aˣ := hu.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace Aˣ := hu.locallyCompactSpace
  obtain ⟨p, hp, hcrit⟩ := regular_polynomial ha b
  let νF : Measure F := Measure.addHaar
  let νcoords : Measure (Fin m → F) := Measure.pi fun _ => νF
  let : νcoords.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let ν : Measure A := νcoords.map e.symm
  let : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map νcoords
  let Z : Set A := {x | MvPolynomial.eval (e x) p = 0}
  have hZ : MeasurableSet Z :=
    (isClosed_eq ((MvPolynomial.continuous_eval p).comp e.continuous) continuous_const).measurableSet
  have hz : ν Z = 0 := by
    unfold ν
    rw [Measure.map_apply e.symm.continuous.measurable hZ]
    simpa only [Z, preimage, mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply, not_not]
      using ae_iff.mp (Analysis.ae_eval_ne_zero νF m p hp)
  have hnull := Analysis.measure_preimage_unitsVal_eq_zero ν μ hu.isOpen_range hZ hz
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with u hu'
  exact (hcrit u.val).mpr hu'

end Conull

section Algebra

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {A : Type} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G]

set_option maxHeartbeats 600000 in
private theorem algebra_branch (e : G ≃ₜ* Aˣ) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] (n : ℕ) [NeZero n] :
    let p : G → G := fun x => x ^ n
    let d := residueAbsoluteNNReal F (n : F) ^ Module.finrank F A
    ∃ B : Set G, IsOpen B ∧ IsCompact B ∧ 1 ∈ B ∧ InjOn p B ∧
      ((d • μ).restrict B).map p = μ.restrict (p '' B) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : NormedRing A := finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := finiteAlgebraNormedAlgebra F A
  let : ProperSpace A := FiniteDimensional.proper F _
  let : IsUltrametricDist A := finiteAlgebraNormedRing_ultrametric F _
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace Aˣ := borel Aˣ
  let : BorelSpace Aˣ := ⟨rfl⟩
  have hu := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : SecondCountableTopology Aˣ := hu.isEmbedding.secondCountableTopology
  let ξ : Measure A := Measure.addHaar
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let V := U.comap e.symm.toMonoidHom e.symm.continuous
  have hV : IsCompact (V : Set Aˣ) := by
    change IsCompact (e.toHomeomorph.symm ⁻¹' (U : Set G))
    rw [e.toHomeomorph.preimage_symm]
    exact hU.image e.continuous
  obtain ⟨c, -, hchart⟩ := unitsAffineHaar A hu V hV ν ξ
  let q : G → A := fun x => (e x).val - 1
  have hq : IsOpenEmbedding q := (Homeomorph.subRight (1 : A)).isOpenEmbedding.comp
    (hu.comp e.toHomeomorph.isOpenEmbedding)
  have hμ : (μ.restrict (U : Set G)).map q = c • ξ.restrict (q '' (U : Set G)) := by
    have he : ν.restrict (V : Set Aˣ) = (μ.restrict (U : Set G)).map e := by
      refine (e.toHomeomorph.measurableEmbedding.restrict_map μ (V : Set Aˣ)).trans ?_
      apply congrArg (fun s => (μ.restrict s).map e)
      ext x
      change e.symm (e x) ∈ U ↔ x ∈ U
      rw [e.symm_apply_apply]
    have he' : range (fun x : V => x.val.val - 1) = q '' (U : Set G) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨e.symm v.val, v.property, by simp [q]⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨e x, ?_⟩, rfl⟩
        change e.symm (e x) ∈ U
        rwa [e.symm_apply_apply]
    rw [he, he', Measure.map_map (show Measurable (fun u : Aˣ => u.val - 1) from
      (hu.continuous.sub continuous_const).measurable)
      (show Measurable e from e.continuous.measurable)] at hchart
    exact hchart
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let L : A ≃L[F] A := (LinearEquiv.smulOfUnit (Units.mk0 (n : F) hn)).toContinuousLinearEquiv
  have hdet : L.toLinearEquiv.toLinearMap.det = (n : F) ^ Module.finrank F A := by
    change LinearMap.det ((n : F) • (LinearMap.id : A →ₗ[F] A)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hscale := map_linearEquiv_residueAbsolute F ξ L
  rw [hdet, map_pow] at hscale
  refine chart_branch μ ξ q hq (by simp [q]) U c hμ (fun x => x ^ n) (continuous_id.pow n)
    (fun x hx => U.pow_mem hx n) (fun x => (x + 1) ^ n - 1) (by fun_prop) ?_
    L (power_derivative (F := F) n) _
    (pow_ne_zero _ ((isUnit_iff_ne_zero.mpr hn).map (residueAbsoluteNNReal F)).ne_zero) hscale
  funext x
  simp [q, Units.val_pow_eq_pow_val]

end Algebra

section Torus

variable {F : Type} [Field F] {r : ℕ} (T : WeylTorus F r) (n : ℕ)

private def power : T.val →* T.val where
  toFun x := x ^ n
  map_one' := one_pow n
  map_mul' x y := (show Commute x y from T.val_mul_comm x y).mul_pow n

open Classical in
private theorem fibre_sum [Fintype (power T n).ker] (f : T.val → ℂ) (x : T.val) :
    (∑ᶠ (y : GeneralLinear r F) (_ : y ^ n = (power T n x).val),
      if h : y ∈ T.val then f ⟨y, h⟩ else 0) =
      ∑ k : (power T n).ker, f (k.val * x) := by
  let p := power T n
  let j : p.ker → GeneralLinear r F := fun k => (k.val * x).val
  have hj : Function.Injective j := by
    intro k l h
    exact Subtype.ext (mul_right_cancel (show k.val * x = l.val * x from Subtype.ext h))
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.image j), Finset.sum_image hj.injOn]
  · apply Finset.sum_congr rfl
    intro k _
    rw [dite_eq_left (k.val * x).property]
  · intro y hy
    have ht : y ∈ T.val := by
      by_contra ht
      exact hy (dite_eq_right ht)
    let t : T.val := ⟨y, ht⟩
    constructor
    · intro he
      have he' : p t = p x := Subtype.ext he
      let z : {u // p u = p x} := ⟨t, he'⟩
      exact Finset.mem_image.mpr ⟨(kerEquiv p x).symm z, Finset.mem_univ _,
        congrArg (fun u : {u // p u = p x} => u.val.val) ((kerEquiv p x).apply_symm_apply z)⟩
    · intro h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact congrArg Subtype.val ((kerEquiv p x k).property)

open Classical in
private theorem fibre_empty (f : T.val → ℂ) (x : T.val) (hx : x ∉ range (power T n)) :
    (∑ᶠ (y : GeneralLinear r F) (_ : y ^ n = x.val),
      if h : y ∈ T.val then f ⟨y, h⟩ else 0) = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro y
  rw [finsum_eq_if]
  split_ifs with h ht
  · exact (hx ⟨⟨y, ht⟩, Subtype.ext h⟩).elim
  all_goals rfl

end Torus

end PowerIntegral

open PowerIntegral

set_option maxHeartbeats 800000 in
/-- The power-fibre change of variables, for arbitrary Haar normalization. -/
theorem kpWeylTorusPowerIntegral : KPWeylTorusPowerIntegralStatement := by
  classical
  intro F _ _ _ _ _ r n _ T _ _ μ _ f g hf hg hz hs
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : SecondCountableTopology (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F r
  let : SecondCountableTopology T.val := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨a, ha, hT⟩ := T.property
  let A := weylTorusAlgebra a
  let M := Matrix (Fin r) (Fin r) F
  let : IsTopologicalRing M := Matrix.topologicalRing
  let : IsTopologicalRing A := Subring.instIsTopologicalRing A.toSubring
  let : Module.Finite F A := A.toSubmoduleEquiv.finiteDimensional
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : MeasurableSpace Aˣ := borel Aˣ
  let : BorelSpace Aˣ := ⟨rfl⟩
  let e : Aˣ ≃ₜ* T.val := T.algebraUnitsEquiv hT
  let : (μ.map e.symm).IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hr : ∀ᵐ y ∂μ, y ∈ T.regularPoints := by
    have h := ae_regular_units ha (μ.map e.symm)
    filter_upwards [ae_of_ae_map e.symm.continuous.measurable.aemeasurable h] with y hy
    rw [← e.apply_symm_apply y]
    exact hy
  have hK : HasLargestCompactOpenSubgroup T.val :=
    hT ▸ regularCentralizer_hasLargestCompactOpenSubgroup F r a ha
  obtain ⟨U, hU, hmax⟩ := hK
  obtain ⟨B, ho, hc, h1, hi, hmap⟩ := algebra_branch F e.symm U hU μ n
  let p := power T n
  have hp : Continuous p := continuous_id.pow n
  let : Finite p.ker := finite_kernel p hp ⟨U, hU, hmax⟩ (fun x hx =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, p.mem_ker.mp hx⟩) ho h1 hi
  let : Fintype p.ker := Fintype.ofFinite _
  have hdim : Module.finrank F A = r :=
    (weylTorusAlgebraLieEquiv a).finrank_eq.trans (finrank_ker_adjointDefect a ha)
  let d := residueAbsoluteNNReal F (n : F) ^ Module.finrank F A
  have hm := map_power μ p hp ho hc h1 hi d hmap
  have hz' : ∀ y ∉ range p, g y = 0 := by
    intro y hy
    by_cases h : y ∈ T.regularPoints
    · exact (hs y h).trans (fibre_empty T n f y hy)
    · exact hz y h
  have h := integral_of_map μ p hp d hm f g hf hg hz' T.regularPoints hr
    (fun x hx => (hs _ hx).trans (fibre_sum T n f x))
  rw [h, NNReal.smul_def, Complex.real_smul]
  unfold d
  rw [hdim, NNReal.coe_pow, Complex.ofReal_pow]
  rfl

end Langlands.KazhdanPatterson
