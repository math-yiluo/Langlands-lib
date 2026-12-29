import Langlands.Stabilization.Local.WeightedReal.RealOrbitalRestriction
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Invariant measures on individual real twisted orbits -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped ENNReal SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace OrbitalRestriction

section Comparison

variable {A Y : Type} [Group A] [MeasurableSpace A] [MeasurableMul A]
  [MeasurableSpace Y] (B : TwistedSpace A Y) (p : Y)
  (hB : Measurable fun t : A × Y => B.conj t.1 t.2)
  (dg : Measure A) [dg.IsMulLeftInvariant] [SFinite dg] [NeZero dg]

include hB dg in
private lemma dominated (ν σ : Measure Y) [SFinite ν] [SFinite σ]
    (hν : ∀ g, MeasurePreserving (B.conj g) ν ν)
    (hσ : ∀ g, MeasurePreserving (B.conj g) σ σ)
    (hc : ∀ᵐ y ∂ν, y ∈ Set.range fun g => B.conj g p)
    (hp : σ (Set.range fun g => B.conj g p) ≠ 0) : ν ≪ σ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  let P := fun g y => B.conj g y ∉ s
  have swap (m : Measure Y) [SFinite m] :
      (∀ᵐ g ∂dg, ∀ᵐ y ∂m, P g y) ↔ ∀ᵐ y ∂m, ∀ᵐ g ∂dg, P g y :=
    Measure.ae_ae_comm (hs.compl.preimage hB)
  have h0 := (swap σ).mp (Eventually.of_forall fun g =>
    (hσ g).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hz))
  obtain ⟨_, ⟨a,rfl⟩, ha⟩ := ((frequently_ae_mem_iff.mpr hp).and_eventually h0).exists
  have h1 : ∀ᵐ y ∂ν, ∀ᵐ g ∂dg, P g y := by
    filter_upwards [hc] with y hy
    obtain ⟨b,rfl⟩ := hy
    filter_upwards [(measurePreserving_mul_left dg (a⁻¹ * b)).quasiMeasurePreserving.ae ha]
      with g hg
    unfold P at *
    rw [← B.conj_mul, ← mul_assoc, mul_inv_cancel_left, B.conj_mul] at hg
    exact hg
  obtain ⟨g,hg⟩ := ((swap ν).mpr h1).exists
  rw [← (hν g).map_eq, Measure.map_apply (hν g).measurable hs]
  exact measure_eq_zero_iff_ae_notMem.mpr hg

include hB dg in
private lemma proportional (ν σ : Measure Y) [SigmaFinite ν] [SigmaFinite σ]
    (he : ∀ g, MeasurableEmbedding (B.conj g))
    (hν : ∀ g, MeasurePreserving (B.conj g) ν ν)
    (hσ : ∀ g, MeasurePreserving (B.conj g) σ σ) (hn : ν ≠ 0)
    (hs : MeasurableSet (Set.range fun g => B.conj g p))
    (hc : ∀ᵐ y ∂ν, y ∈ Set.range fun g => B.conj g p)
    (hp : σ (Set.range fun g => B.conj g p) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • σ.restrict (Set.range fun g => B.conj g p) := by
  let d := ν.rnDeriv σ
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hv : ∀ᵐ y ∂σ, ∀ᵐ g ∂dg, d (B.conj g y) = d y := by
    have hm := measurableSet_eq_fun (f := fun t : A × Y => d (B.conj t.1 t.2))
      (g := fun t => d t.2) (hd.comp hB) (hd.comp measurable_snd)
    refine (Measure.ae_ae_comm (p := fun g y => d (B.conj g y) = d y) hm).mp
      (Eventually.of_forall fun g => ?_)
    have h := (he g).rnDeriv_map ν σ
    rw [(hν g).map_eq, (hσ g).map_eq] at h
    exact h
  obtain ⟨_, ⟨a,rfl⟩, ha, ht⟩ := ((frequently_ae_mem_iff.mpr hp).and_eventually
    (hv.and (Measure.rnDeriv_lt_top ν σ))).exists
  let c := d (B.conj a p)
  have hc' : d =ᵐ[σ.restrict (Set.range fun g => B.conj g p)] fun _ => c := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hv] with y hy h
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨g,hg,hg'⟩ := (h.and
      ((measurePreserving_mul_left dg (a⁻¹ * b)).quasiMeasurePreserving.ae ha)).exists
    change d (B.conj ((a⁻¹ * b) * g) (B.conj a p)) = c at hg'
    rw [← B.conj_mul, ← mul_assoc, mul_inv_cancel_left, B.conj_mul] at hg'
    exact hg.symm.trans hg'
  have hdom := dominated B p hB dg ν σ hν hσ hc hp
  have hscale : ν = c • σ.restrict (Set.range fun g => B.conj g p) := by
    calc
      ν = ν.restrict (Set.range fun g => B.conj g p) :=
        (Measure.restrict_eq_self_of_ae_mem hc).symm
      _ = (σ.restrict (Set.range fun g => B.conj g p)).withDensity d := by
        rw [← restrict_withDensity hs, show d = ν.rnDeriv σ from rfl,
          Measure.withDensity_rnDeriv_eq _ _ hdom]
      _ = _ := by rw [withDensity_congr_ae hc', withDensity_const]
  have hne : c ≠ 0 := by
    intro hz
    exact hn (by rw [hscale, hz, zero_smul])
  exact ⟨c.toReal, ENNReal.toReal_pos hne ht.ne, by rw [ENNReal.ofReal_toReal ht.ne]; exact hscale⟩

end Comparison

section FiniteFibers

variable {A Y : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  (B : TwistedSpace A Y) (p : Y) {H : Subgroup A} (h : H ≤ B.centralizer p)

private lemma finite_over_compact
    (hfin : Finite (LeftQuotient (H.subgroupOf (B.centralizer p))))
    (dq : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts dq]
    (K : Set A) (hK : IsCompact K) :
    dq (cosetOrbit B p h ⁻¹' ((fun g => B.conj g p) '' K)) < ∞ := by
  classical
  let J := B.centralizer p
  let Q := LeftQuotient (H.subgroupOf J)
  let T := fun q : Q => (fun g => leftQuotientMap H (q.out.val * g)) '' K
  have hT : IsCompact (⋃ q, T q) := isCompact_iUnion fun q =>
    hK.image ((leftQuotient_isOpenQuotientMap H).continuous.comp
      (continuous_const.mul continuous_id))
  refine lt_of_le_of_lt (measure_mono ?_) (hT.measure_lt_top (μ := dq))
  intro z
  induction z using Quotient.inductionOn with
  | h x =>
    rintro ⟨y,hy,hxy⟩
    change B.conj y p = B.conj x p at hxy
    let a : J := ⟨x * y⁻¹, (TwistedSpace.conj_eq_conj_iff B p x y).mp hxy.symm⟩
    let q : Q := Quotient.mk'' a
    refine Set.mem_iUnion.mpr ⟨q, y, hy, ?_⟩
    have hr : a.val * q.out.val⁻¹ ∈ H := by
      have hrel := Quotient.mk_out' (s₁ := QuotientGroup.rightRel (H.subgroupOf J)) a
      rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf] at hrel
      exact hrel
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [mul_inv_rev, ← mul_assoc]
    exact hr

private lemma sigma_image [SigmaCompactSpace A] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (hfin : Finite (LeftQuotient (H.subgroupOf (B.centralizer p))))
    (dq : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts dq]
    (hcont : Continuous fun g => B.conj g p) (ho : Measurable (cosetOrbit B p h))
    (hc : ∀ᵐ y ∂dq.map (cosetOrbit B p h), y ∈ Set.range fun g => B.conj g p) :
    SigmaFinite (dq.map (cosetOrbit B p h)) := by
  let F := fun g => B.conj g p
  let T := fun n => F '' compactCovering A n
  refine ⟨⟨⟨fun n => T n ∪ (Set.range F)ᶜ, fun _ => Set.mem_univ _, ?_, ?_⟩⟩⟩
  · intro n
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    have hz : (dq.map (cosetOrbit B p h)) (Set.range F)ᶜ = 0 := ae_iff.mp hc
    have ht : MeasurableSet (T n) := ((isCompact_compactCovering A n).image hcont).measurableSet
    rw [hz, add_zero, Measure.map_apply ho ht]
    exact finite_over_compact B p h hfin dq _ (isCompact_compactCovering A n)
  · apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y ∈ Set.range F
    · obtain ⟨x,rfl⟩ := hy
      obtain ⟨n,hn⟩ := exists_mem_compactCovering x
      exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨x,hn,rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨0, Or.inr hy⟩

end FiniteFibers

end OrbitalRestriction

open OrbitalRestriction
open scoped CategoryTheory.MonObj

private lemma orbital_comparison {A : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [SigmaCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (B : TwistedSpace A A) (htop : B.IsTopological) (p : A) {H : Subgroup A}
    (h : H ≤ B.centralizer p) (hfin : Finite (LeftQuotient (H.subgroupOf (B.centralizer p))))
    (dm : Measure A) [dm.IsHaarMeasure] (m : OrbitMeasure dm H) :
    let ν := m.ν.map (cosetOrbit B p h)
    let S := Set.range fun x => B.conj x p
    SigmaFinite ν ∧ (∀ x, MeasurePreserving (B.conj x) ν ν) ∧
      ∀ σ : Measure A, IsFiniteMeasureOnCompacts σ →
        (∀ x, MeasurePreserving (B.conj x) σ σ) → σ S ≠ 0 →
        IsFiniteMeasureOnCompacts ν ∧ ∃ c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • σ.restrict S := by
  intro ν S
  have hB := TwistedSpace.continuous_conj B htop
  have hF : Continuous fun g => B.conj g p := hB.comp (continuous_id.prodMk continuous_const)
  have hs : MeasurableSet S := by
    obtain ⟨K,hK,hS⟩ := isSigmaCompact_range hF
    unfold S
    rw [← hS]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  let O := cosetOrbit B p h
  have ho : Measurable O :=
    ((leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
      (show Continuous (O ∘ leftQuotientMap H) from hF)).measurable
  have hc : ∀ᵐ y ∂ν, y ∈ S := by
    apply (ae_map_iff ho.aemeasurable hs).mpr
    apply Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨x,rfl⟩
  have : m.ν.Regular := m.compat.regular
  have hf : SigmaFinite ν := sigma_image B p h hfin m.ν hF ho hc
  have hi (g) : MeasurePreserving (B.conj g) ν ν := by
    have hg : Measurable (B.conj g) := (hB.comp (continuous_const.prodMk continuous_id)).measurable
    refine ⟨hg, ?_⟩
    have he : B.conj g ∘ O = O ∘ rightTranslate H g := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => exact (B.conj_mul x g p).symm
    change (m.ν.map O).map _ = m.ν.map O
    rw [Measure.map_map hg ho, he, ← Measure.map_map ho (rightTranslate H g).continuous.measurable,
      (m.compat.right_invariant g).map_eq]
  refine ⟨hf, hi, ?_⟩
  intro σ _ hσ hp
  have hn : ν ≠ 0 := (Measure.map_ne_zero_iff ho.aemeasurable).mpr m.compat.nonzero
  have he (g) : MeasurableEmbedding (B.conj g) := by
    let e : A ≃ₜ A :=
      { toFun := B.conj g
        invFun := B.conj g⁻¹
        left_inv := TwistedSpace.conj_inv_conj B g
        right_inv := fun x => by rw [← B.conj_mul, inv_mul_cancel, TwistedSpace.conj_one]
        continuous_toFun := hB.comp (continuous_const.prodMk continuous_id)
        continuous_invFun := hB.comp (continuous_const.prodMk continuous_id) }
    exact e.measurableEmbedding
  obtain ⟨c,hc',heq⟩ := proportional B p hB.measurable dm ν σ he hi hσ hn hs hc hp
  refine ⟨?_, c, hc', heq⟩
  rw [heq]
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

theorem realOrbitalRestriction
    {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (τ : M ≅ M) (p : rationalPoints M)
    (C : RealCentralizer τ p) (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure]
    (m : OrbitMeasure dm (neutralPoints C.i)) :
    RealOrbitalRestrictionStatement τ p C dm m := by
  let := rationalPoint_t2Space ℝ M
  let := rationalPoint_locallyCompactSpace ℝ M
  obtain ⟨_, h, ⟨e⟩⟩ := schemeCentralizer M τ p C.Z C.i C.represents
  have htop : (rationalTwist τ).IsTopological :=
    Langlands.Endoscopy.TwistedSpace.ofAut_isTopological
      { toMulEquiv := rationalPoints.mapEquiv τ
        continuous_toFun := continuous_rationalPointMap ℝ τ.hom.hom.hom
        continuous_invFun := continuous_rationalPointMap ℝ τ.inv.hom.hom }
  exact orbital_comparison (rationalTwist τ) htop p h (Finite.of_equiv _ e.symm) dm m

end Langlands.Stabilization.Local.WeightedReal
