import Langlands.Stabilization.Local.WeightedPadic.GradedParabolicTransport
import Langlands.Stabilization.Local.WeightedPadic.DynamicChamber
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobian
import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent
import Langlands.Endoscopy.SimultaneousTransfer.TowerSeparation
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular
import Langlands.Endoscopy.SimultaneousTransfer.TransitionAlignment

/-! # Transport of normalized constant terms on the orbital quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

section Integral
open _root_.Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {X : Type} [TopologicalSpace X]
  {M : Type} [Group M] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type} [TopologicalSpace Y]
  {N : Type} [Group N] [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
  {Z : Type} [TopologicalSpace Z]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} {D : TwistedSpace N Z}
  (P : ParabolicChart B C) (Q : ParabolicChart B D)

/-- Translate Iwasawa coordinates on the left and change just the Levi variable. -/
private theorem translatedIwasawa (dg : Measure G) [dg.IsHaarMeasure]
    (dm : Measure M) [dm.IsHaarMeasure] (dn : Measure N) [dn.IsHaarMeasure]
    (hI : P.Iwasawa dg dm) (x : G) (w : M ≃ₜ* N)
    (hw : ∀ m, x * P.i m = Q.i (w m) * x) (c : ℝ≥0) (he : dm.map w = c • dn) :
    dg = c • (dn.prod (P.du.prod P.dk)).map
      (fun z : N × (P.U × P.K) => Q.i z.1 * (x * P.uk z.2)) := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  let t (z : M × (P.U × P.K)) := P.i z.1 * P.uk z.2
  let s (z : N × (P.U × P.K)) := Q.i z.1 * (x * P.uk z.2)
  have ht : Measurable t := by unfold t ParabolicChart.uk; fun_prop
  have hs : Measurable s := by unfold s ParabolicChart.uk; fun_prop
  have hm : Measurable w := w.continuous.measurable
  have hts : (x * ·) ∘ t = s ∘ Prod.map w id := by
    funext z
    change x * (P.i z.1 * P.uk z.2) = Q.i (w z.1) * (x * P.uk z.2)
    rw [← mul_assoc, hw, mul_assoc]
  change dg = c • Measure.map s _
  change dg = Measure.map t _ at hI
  rw [← map_mul_left_eq_self dg x, hI, Measure.map_map (measurable_const_mul _) ht,
    hts, ← Measure.map_map hs (hm.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id, he,
    ← Measure.coe_nnreal_smul, Measure.prod_smul_left, Measure.map_smul]
  · rfl
  · exact hs.aemeasurable

omit [MeasurableSpace M] [BorelSpace M] in
/-- Integral over the radical and compact subgroup at a single Levi representative. -/
private theorem integralFiber (p : Y) (a : ℝ≥0) (hJ : P.Jacobian p a)
    (ω : G →* ℂˣ) (hω : Continuous (fun x => (ω x : ℂ))) (hU : P.U ≤ ω.ker)
    (f : SchwartzBruhat X) (m : M) :
    (∫ z : P.U × P.K, (ω (P.uk z) : ℂ) * f (B.conj (P.i m * P.uk z) (P.j p))
      ∂P.du.prod P.dk) =
      ((a : ℂ) * (P.root p : ℂ))⁻¹ * P.constant ω f (C.conj m p) := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  have hconj : Continuous (fun z : G × X => B.conj z.1 z.2) := by
    unfold TwistedSpace.conj
    exact P.ambient.continuous_right.comp
      ((P.ambient.continuous_left.comp ((continuous_inv.comp continuous_fst).prodMk
        continuous_snd)).prodMk continuous_fst)
  let g : P.U × P.K → ℂ := fun z =>
    (ω z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j (C.conj m p)) z.1.val))
  have hg : Continuous g :=
    (hω.comp (continuous_subtype_val.comp continuous_snd)).mul
      (f.continuous.comp (hconj.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (P.ambient.continuous_right.comp (continuous_const.prodMk
          (continuous_subtype_val.comp continuous_fst))))))
  have hcm : Measurable (P.commutator (C.conj m p)) :=
    (((P.adU (C.conj m p)).symm.continuous.comp continuous_inv).mul continuous_id).measurable
  have h1 (z : P.U × P.K) : (ω (P.uk z) : ℂ) * f (B.conj (P.i m * P.uk z) (P.j p)) =
      g (Prod.map (P.commutator (C.conj m p)) id z) := by
    have hu : ω z.1.val = 1 := hU z.1.property
    rw [ParabolicChart.uk, P.conj_iuk, map_mul, hu, one_mul]
    rfl
  have h2 : ∫ z, g (Prod.map (P.commutator (C.conj m p)) id z) ∂(P.du.prod P.dk) =
      ((a : ℝ) : ℂ)⁻¹ * ∫ z, g z ∂(P.du.prod P.dk) := by
    rw [← integral_map (hcm.prodMap measurable_id).aemeasurable hg.aestronglyMeasurable,
      ← Measure.map_prod_map _ _ hcm measurable_id, (hJ.2 m).1, Measure.map_id,
      Measure.prod_smul_left, integral_smul_measure]
    simp [ENNReal.toReal_inv, Complex.real_smul]
  simp_rw [h1]
  rw [h2, ParabolicChart.constant, (hJ.2 m).2]
  change _ = _ * (_ * ∫ z, g z ∂(P.du.prod P.dk))
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hJ.1.ne'
  have hroot : (P.root p : ℂ) ≠ 0 := by exact_mod_cast (P.positive p).ne'
  field_simp

variable [T2Space G] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
  [SecondCountableTopology N]

/-- Descent in translated coordinates using the centralizer measures at the target point. -/
private theorem translatedOrbit (dg : Measure G) [dg.IsHaarMeasure]
    (dm : Measure M) [dm.IsHaarMeasure] (dn : Measure N) [dn.IsHaarMeasure]
    (hI : P.Iwasawa dg dm) (x : G) (w : M ≃ₜ* N)
    (hw : ∀ m, x * P.i m = Q.i (w m) * x) (c : ℝ≥0) (hc : c ≠ 0) (hcw : dm.map w = c • dn)
    (p : Y) (v : Z) (hx : P.j p = B.conj x (Q.j v))
    (A : Subgroup N) (H : Subgroup G) (l : OrbitMeasure dn A) (r : OrbitMeasure dg H)
    (e : A ≃ₜ* H) (he : ∀ b : A, (e b).val = Q.i b.val) (hp : MeasurePreserving e l.dh r.dh)
    (hl : A ≤ D.centralizer v) (hr : H ≤ B.centralizer (Q.j v))
    (a : ℝ≥0) (dG dN : ℂ) (hJ : P.Jacobian p a) (hd : dG = dN * (P.root p : ℂ) * (a : ℂ))
    (ω : G →* ℂˣ) (hω : Continuous (fun y => (ω y : ℂ))) (hU : P.U ≤ ω.ker)
    (f : SchwartzBruhat X) (hf : Integrable (weightedOrbit B (Q.j v) hr ω f) r.ν)
    (g : Z → ℂ) (hg : ∀ m, g (D.conj (w m) v) =
      (c : ℂ) * ((ω x : ℂ) * P.constant ω f (C.conj m p))) :
    dN * orbital D v hl l (ω.comp Q.i.toMonoidHom) g =
      dG * orbital B (Q.j v) hr r ω f := by
  classical
  by_cases hH : H ≤ ω.ker
  swap
  · have hA : ¬ A ≤ (ω.comp Q.i.toMonoidHom).ker := by
      intro hA
      apply hH
      intro h hh
      obtain ⟨b, hb⟩ := e.surjective ⟨h, hh⟩
      have h1 : ω (Q.i b.val) = 1 := hA b.property
      rw [← he b, hb] at h1
      exact h1
    simp only [orbital, weightedOrbit, hH, hA, ↓reduceDIte, Pi.zero_apply, integral_zero,
      mul_zero]
  have hA : A ≤ (ω.comp Q.i.toMonoidHom).ker := by
    intro y hy
    have h1 : (e ⟨y, hy⟩).val ∈ H := (e ⟨y, hy⟩).property
    rw [he] at h1
    exact hH h1
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : l.ν.Regular := l.compat.regular
  let t (z : P.U × P.K) := x * P.uk z
  have ht : Continuous t := by unfold t ParabolicChart.uk; fun_prop
  let q := quotientProductMap A H Q.i t (fun b => he b ▸ (e b).property)
  have hqm : Measurable q := (continuous_quotientProductMap A H Q.i t ht _).measurable
  have hν : r.ν = c • (l.ν.prod (P.du.prod P.dk)).map q :=
    quotientMeasure_eq_smul_map_product A H Q.i t l.closed r.closed ht e he dn dg
      l.dh r.dh hp.map_eq (P.du.prod P.dk) l.ν r.ν l.compat r.compat c
      (translatedIwasawa P Q dg dm dn hI x w hw c hcw)
  let F := weightedOrbit B (Q.j v) hr ω f
  change Integrable F r.ν at hf
  rw [hν, ← Measure.coe_nnreal_smul, integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc)
    ENNReal.coe_ne_top] at hf
  have hFm := hf.aestronglyMeasurable
  have hfi : Integrable (F ∘ q) (l.ν.prod (P.du.prod P.dk)) :=
    (integrable_map_measure hFm hqm.aemeasurable).mp hf
  have hamb : orbital B (Q.j v) hr r ω f =
      ∫ y, (c : ℂ) * ∫ z, F (q (y, z)) ∂(P.du.prod P.dk) ∂l.ν := by
    change ∫ y, F y ∂r.ν = _
    rw [hν, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
      integral_map hqm.aemeasurable hFm, integral_const_mul]
    exact congrArg ((c : ℂ) * ·) (integral_prod (F ∘ q) hfi)
  have key : ∀ y : LeftQuotient A, (c : ℂ) * ∫ z, F (q (y, z)) ∂(P.du.prod P.dk) =
      ((a : ℂ) * (P.root p : ℂ))⁻¹ * weightedOrbit D v hl (ω.comp Q.i.toMonoidHom) g y := by
    intro y
    induction y using Quotient.inductionOn with
    | h n =>
      obtain ⟨m, rfl⟩ := w.surjective n
      have h1 (z : P.U × P.K) : F (q (Quotient.mk _ (w m), z)) =
          ((ω (Q.i (w m)) : ℂ) * (ω x : ℂ)) *
            ((ω (P.uk z) : ℂ) * f (B.conj (P.i m * P.uk z) (P.j p))) := by
        have h0 : F (q (Quotient.mk _ (w m), z)) =
            (ω (Q.i (w m) * (x * P.uk z)) : ℂ) *
              f (B.conj (Q.i (w m) * (x * P.uk z)) (Q.j v)) := by
          simp only [F, weightedOrbit, hH, ↓reduceDIte]
          rfl
        rw [h0, map_mul, map_mul, Units.val_mul, Units.val_mul, ← mul_assoc (Q.i (w m)),
          ← hw, mul_assoc x, B.conj_mul, ← hx]
        ring
      have h2 : weightedOrbit D v hl (ω.comp Q.i.toMonoidHom) g (Quotient.mk _ (w m)) =
          (ω (Q.i (w m)) : ℂ) * g (D.conj (w m) v) := by
        simp only [weightedOrbit, hA, ↓reduceDIte]
        rfl
      simp_rw [h1]
      rw [integral_const_mul, integralFiber P p a hJ ω hω hU f m, h2, hg]
      ring
  rw [hamb]
  simp_rw [key]
  rw [integral_const_mul, hd]
  change dN * ∫ y, weightedOrbit D v hl (ω.comp Q.i.toMonoidHom) g y ∂l.ν = _
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hJ.1.ne'
  have hroot : (P.root p : ℂ) ≠ 0 := by exact_mod_cast (P.positive p).ne'
  field_simp

end Integral

section Geometry
open Langlands.AlgebraicGeometry.PointTopology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}
  {C : SourceLevi M L} {D : SourceLevi M N} {x : rationalPoints M.G}
  (E : Transport C D x)

/-- The affine change of coordinates identifies the two twisted embeddings up to conjugacy. -/
private theorem embeddingShift (m : rationalPoints L.G) :
    C.L.chart.j m = (rationalTwist M.α).conj x (D.L.chart.j (E.f m * E.a)) := by
  rw [C.L.origin, D.L.origin, map_mul]
  change _ = x⁻¹ * _ * rationalPoints.mapEquiv M.α x
  apply mul_left_cancel (a := x)
  rw [← mul_assoc, E.conjugates, mul_assoc, E.origin, ← mul_assoc x, mul_inv_cancel_left]
  group

private theorem conjugationShift (m y : rationalPoints L.G) :
    E.f ((rationalTwist L.α).conj y m) * E.a =
      (rationalTwist N.α).conj (E.f y) (E.f m * E.a) := by
  apply D.L.j_injective
  let B := rationalTwist M.α
  suffices B.conj x (D.L.chart.j (E.f ((rationalTwist L.α).conj y m) * E.a)) =
      B.conj x (D.L.chart.j ((rationalTwist N.α).conj (E.f y) (E.f m * E.a))) by
    simpa only [ParabolicChart.conj_inv_conj] using congrArg (B.conj x⁻¹) this
  rw [← embeddingShift E, ← C.L.chart.conj_i, embeddingShift E m, ← D.L.chart.conj_i,
    ← B.conj_mul, ← B.conj_mul, E.conjugates]

/-- The pointwise transport also identifies the algebraic twisted adjoint actions. -/
private def chartShift (E : Transport C D x) : ChartIso L.α N.α where
  group := E.e
  offset := E.a
  transports := by
    have := L.D.reductive.smooth
    have := L.D.reductive.connectedSpace
    have : IsReduced L.G.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ L.G.X.hom
    apply Grp.hom_ext
    apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F L.G)
    intro m
    have h := conjugationShift E 1 m
    change E.f (m⁻¹ * 1 * rationalPoints.map L.α.hom m) * E.a =
      (E.f m)⁻¹ * (E.f 1 * E.a) * rationalPoints.map N.α.hom (E.f m) at h
    rw [mul_one, map_one, one_mul, map_mul, map_inv, mul_assoc, mul_assoc,
      mul_left_cancel_iff] at h
    rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, Grp.comp_hom_hom, Grp.comp_hom_hom,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    simp only [E.points] at h
    exact (eq_mul_inv_iff_mul_eq.mpr h)

variable [CharZero F]

private theorem toralShift (p : D.L.regular) (m : rationalPoints L.G)
    (hm : E.f m * E.a = p.val.val) : C.L.Toral m := by
  have hr : Nonempty (RegularModel M.α (C.L.chart.j m)) := by
    rw [embeddingShift E, hm]
    obtain ⟨R⟩ := p.property
    exact ⟨R.transport (M.G.innerIso x) (adjointAt_conj _ _ _)⟩
  obtain ⟨S⟩ := C.L.regular_of_ambient m (leviSemisimpleDescent _ _ _ _ C.L m hr) hr
  obtain ⟨R⟩ := hr
  exact ⟨⟨S.toSemisimpleModel, S.torus⟩, ⟨R.toSemisimpleModel, R.torus⟩⟩

private theorem shiftedEvaluation (c : ℝ≥0) (hc : c ≠ 0) (he : L.D.dg.map E.f = c • N.D.dg)
    (f : SchwartzBruhat (rationalPoints M.G)) (g : SchwartzBruhat (rationalPoints N.G))
    (hg : ∀ m, g (E.f m * E.a) = (c : ℂ) * ((M.D.ω x : ℂ) * C.L.chart.constant M.D.ω f m))
    (p : D.L.regular) :
    N.D.normalized N.d p.val g = M.D.normalized M.d (D.L.ambient p) f := by
  obtain ⟨m, hm⟩ := E.f.surjective (p.val.val * E.a⁻¹)
  have hmp : E.f m * E.a = p.val.val := by rw [hm, inv_mul_cancel_right]
  have hx := embeddingShift E m
  rw [hmp] at hx
  have ht := toralShift E p m hmp
  obtain ⟨hmod, jac⟩ := leviJacobian _ _ _ _ C.L
  have hd := leviDiscriminant _ _ _ _ C.L m ht
  have hdisc : sqrtDiscriminant N.α p.val.val = sqrtDiscriminant L.α m := by
    have hi : (chartShift E).map m = p.val.val := by
      change rationalPoints.map E.e.hom m * E.a = _
      rw [← E.points, hmp]
    rw [← hi, ChartIso.discriminant]
  rw [← hmod, NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg _), hx,
    sqrtDiscriminant_conj, ← hdisc] at hd
  obtain ⟨e, heb, hp⟩ := D.measures.common p
  change sqrtDiscriminant N.α p.val.val *
    orbital (rationalTwist N.α) p.val.val (N.D.le p.val) (N.D.neutral p.val) N.D.ω g =
      sqrtDiscriminant M.α (D.L.ambient p).val * orbital (rationalTwist M.α) (D.L.ambient p).val
        (M.D.le (D.L.ambient p)) (M.D.neutral (D.L.ambient p)) M.D.ω f
  rw [D.measures.character]
  apply translatedOrbit C.L.chart D.L.chart M.D.dg L.D.dg N.D.dg C.measures.iwasawa
    x E.f E.conjugates c hc he m p.val.val hx _ _ (N.D.neutral p.val)
    (M.D.neutral (D.L.ambient p)) e heb hp (N.D.le p.val) (M.D.le (D.L.ambient p))
    _ _ _ (jac _ ht) hd M.D.ω M.D.continuous C.measures.radical f (M.d (D.L.ambient p) f) g
  intro y
  rw [← hmp, ← conjugationShift, hg]

end Geometry

/-- The two constant terms agree modulo the orbital kernel after transport and scaling. -/
theorem transportConstantTerm : TransportConstantTerm := by
  intro F _ _ _ _ _ M L N C D x E c hc he f g hg
  apply leviSeparation _ _ _ _ D.L N.D N.d
  intro p
  rw [map_sub, sub_eq_zero, shiftedEvaluation E c hc he f g hg p]
  exact (D.measures.evaluation M.d N.d leviJacobian leviDiscriminant parabolicOrbit p f _
    (fun _ => rfl)).symm

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
