import Langlands.Endoscopy.Weighted.TorusSmallChart
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedProductProof
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus

/-! # Lie product normalization on the covering stabilizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme QuotientIntegration MulAction CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

namespace TorusChart

private theorem equiv_range {K E D : Type*} [Field K] [TopologicalSpace K]
    [AddCommGroup E] [AddCommGroup D] [Module K E] [Module K D]
    [TopologicalSpace E] [TopologicalSpace D] [IsModuleTopology K E] [IsModuleTopology K D]
    [ContinuousAdd E] [ContinuousAdd D]
    (f : E →ₗ[K] D) (hi : Function.Injective f) (p : Submodule K D) (hp : LinearMap.range f = p) :
    ∃ e : p ≃ₜ+ E, ∀ y, f (e y) = y.val := by
  subst p
  let a := LinearEquiv.ofInjective f hi
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h : ∀ y : LinearMap.range f, f (a.symm y) = y.val := fun y =>
    congrArg Subtype.val (a.apply_symm_apply y)
  have hc : Continuous a.symm := by
    have he : (⇑a.symm) = fun y => g y.val := by
      funext y
      rw [← h y]
      exact (LinearMap.congr_fun hg _).symm
    rw [he]
    exact (IsModuleTopology.continuous_of_linearMap g).comp continuous_subtype_val
  exact ⟨{ a.symm.toAddEquiv with
            continuous_toFun := hc
            continuous_invFun := (IsModuleTopology.continuous_of_linearMap f).subtype_mk _ },h⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]

open GroupScheme.Lie in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem range_commutant (X : Space H) {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.X.hom] (t : T ⟶ H) (he : (elementCentralizer H X.toMul).IsRepresentedBy t) :
    LinearMap.range (targetMapLinear t F) = commutant X := by
  rw [← SubgroupFunctor.lie_eq_range _ F t he]
  apply Submodule.ext
  intro Y
  change Y ∈ elementCentralizerLie H X.toMul ↔ ⁅X, Y⁆ = 0
  refine ⟨fun h => ?_, mem_elementCentralizerLie_of_lie_eq_zero H X Y⟩
  let c := finiteCoordinates H
  let e := c.equiv (.of (CommRingCat.of F) F)
  have h' := (mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mp h
  change adjointDifferentialFamily c X (e Y) = 0 at h'
  have hbr : adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    adjointDifferentialLieHom_apply_bracket c X Y
  apply e.injective
  rw [← hbr, h']
  exact e.map_zero.symm

private theorem stabilizer_chart {X : Space H} (hx : RegularTorus X) :
    (∀ s t : stabilizer (rationalPoints H) X, s * t = t * s) ∧
    ∃ e : SubgroupExp (commutant X) (stabilizer (rationalPoints H) X),
      ∀ x ∈ e.src, IsLieExponential H x.val (e.f x).val := by
  obtain ⟨_, T, t, ht, he⟩ := hx
  let := ht.1.smooth
  let : IsAffineHom T.toGrp.X.hom := ht.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : Mono t.hom.hom := he.1
  obtain ⟨b,hb⟩ := (stabilizerStatement H X).2 t ht.2.1 he
  constructor
  · intro s u
    obtain ⟨v,rfl⟩ := b.surjective s
    obtain ⟨w,rfl⟩ := b.surjective u
    rw [← map_mul, ← map_mul, mul_comm v w]
  have : IsModuleTopology F (Space H) := ⟨rfl⟩
  have : IsModuleTopology F (Space T.toGrp) := ⟨rfl⟩
  obtain ⟨a, ha⟩ := equiv_range (Lie.targetMapLinear t F) (Lie.targetMapLinear_injective t F)
    (commutant X) (range_commutant X t he)
  obtain ⟨d, hd⟩ := exists_chart ht.1
  refine ⟨d.transport a b, fun x hx => ?_⟩
  change IsLieExponential H x.val (b (d.f (a x))).val
  rw [hb, ← ha x]
  exact (hd (a x) hx).map t

open private CentralProjection.cover_mem from Langlands.Endoscopy.Weighted.CentralProjection.NormalizedProductProof

private theorem product_chart {G Z H L P : Type*} [Group G] [Group Z] [Group H]
    [TopologicalSpace G] [TopologicalSpace Z] [TopologicalSpace H] [IsTopologicalGroup G]
    [IsTopologicalGroup Z] [IsTopologicalGroup H] [T2Space G]
    {T : Subgroup G} {S : Subgroup H} [LocallyCompactSpace T]
    [SigmaCompactSpace Z] [SigmaCompactSpace S]
    {a : G} {i : Z →* G} {j : H →* G} {f : Z × H →* G}
    (prod : ∀ b c, f (b,c) = i b * j c) (hf : Continuous f)
    (hs : IsStabilizer j T S a) (hi : ∀ b, a * i b * a⁻¹ ∈ T)
    (U : OpenSubgroup Z) (V : OpenSubgroup H) (W : OpenSubgroup G)
    (hbij : Set.BijOn f ((U : Set Z) ×ˢ (V : Set H)) W)
    [AddCommGroup L] [AddCommGroup P] [TopologicalSpace L] [TopologicalSpace P]
    (ez : SubgroupExp L Z) (es : SubgroupExp P S) :
    ∃ et : SubgroupExp (L × P) T, ∀ x y,
      (et.f (x,y)).val = a * (i (ez.f x) * j (es.f y).val) * a⁻¹ := by
  let k := (MonoidHom.id Z).prodMap S.subtype
  have hk : Continuous k := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let q := (MulAut.conj a).toMonoidHom.comp (f.comp k)
  have hq (x : Z × S) : q x ∈ T := by
    change a * f (x.1,x.2.val) * a⁻¹ ∈ T
    rw [prod, show a * (i x.1 * j x.2.val) * a⁻¹ =
        a * i x.1 * a⁻¹ * (a * j x.2.val * a⁻¹) by group]
    exact T.mul_mem (hi x.1) ((hs _).mp x.2.property)
  let r := q.codRestrict T hq
  have hc : Continuous r :=
    ((continuous_const.mul (hf.comp hk)).mul continuous_const).subtype_mk _
  have hn : Set.range r ∈ 𝓝 (1 : T) := by
    have h : Continuous (fun t : T => a⁻¹ * t.val * a) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    refine Filter.mem_of_superset ((W.isOpen.preimage h).mem_nhds ?_) ?_
    · change a⁻¹ * (1 : G) * a ∈ W
      simp
    · intro t ht
      obtain ⟨⟨b,c⟩,_,he⟩ := hbij.surjOn ht
      refine ⟨(b,⟨c,CentralProjection.cover_mem prod hs hi t he⟩), Subtype.ext ?_⟩
      change a * f (b,c) * a⁻¹ = t.val
      rw [he]
      group
  let D := (U.toSubgroup.prod V.toSubgroup).comap k
  have hd : IsOpen (D : Set (Z × S)) := (U.isOpen.prod V.isOpen).preimage hk
  have hinj : Set.InjOn r D := by
    intro x hx y hy he
    have hxy : f (k x) = f (k y) := (MulAut.conj a).injective (congrArg Subtype.val he)
    have e : k x = k y := hbij.injOn hx hy hxy
    have h₁ : (k x).1 = (k y).1 := congrArg Prod.fst e
    have h₂ : (k x).2 = (k y).2 := congrArg Prod.snd e
    exact Prod.ext h₁ (Subtype.ext h₂)
  obtain ⟨et, het⟩ := (ez.prod es).post r hc (SubgroupExp.open_hom r hc hn) D hd hinj
  refine ⟨et, fun x y => ?_⟩
  rw [het]
  change a * f (ez.f x, (es.f y).val) * a⁻¹ = _
  rw [prod]

private theorem normalize {Z S T L P : Type*} [Group Z] [Group S] [Group T]
    [TopologicalSpace Z] [TopologicalSpace S] [TopologicalSpace T]
    [IsTopologicalGroup Z] [IsTopologicalGroup S] [IsTopologicalGroup T]
    [T2Space Z] [T2Space S] [T2Space T]
    [LocallyCompactSpace Z] [LocallyCompactSpace S] [LocallyCompactSpace T]
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace T]
    [BorelSpace Z] [BorelSpace S] [BorelSpace T]
    [AddCommGroup L] [AddCommGroup P] [TopologicalSpace L] [TopologicalSpace P]
    [IsTopologicalAddGroup L] [IsTopologicalAddGroup P] [T2Space L] [T2Space P]
    [LocallyCompactSpace L] [LocallyCompactSpace P]
    [SecondCountableTopology L] [SecondCountableTopology P]
    [MeasurableSpace L] [MeasurableSpace P] [BorelSpace L] [BorelSpace P]
    (ez : SubgroupExp L Z) (es : SubgroupExp P S) (et : SubgroupExp (L × P) T)
    (dz : Measure Z) [dz.IsHaarMeasure] (dt : Measure T) [dt.IsHaarMeasure] :
    ∃ (ds : Measure S) (dx : Measure L) (dy : Measure P),
      ds.IsHaarMeasure ∧ dx.IsAddHaarMeasure ∧ dy.IsAddHaarMeasure ∧
      (∀ A : Set L, IsOpen A → A ⊆ ez.src → dz (ez.f '' A) = dx A) ∧
      (∀ A : Set P, IsOpen A → A ⊆ es.src → ds (es.f '' A) = dy A) ∧
      (∀ A : Set (L × P), IsOpen A → A ⊆ et.src → dt (et.f '' A) = (dx.prod dy) A) := by
  obtain ⟨c,hc,hz⟩ := ez.volume addHaar dz
  obtain ⟨d,hd,hs⟩ := es.volume addHaar haar
  let dx : Measure L := c • addHaar
  let dy : Measure P := d • addHaar
  have hx : dx.IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul _ hc.ne'
  have hy : dy.IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul _ hd.ne'
  obtain ⟨b,hb,ht⟩ := et.volume (dx.prod dy) dt
  refine ⟨b • haar, dx, b • dy, IsHaarMeasure.nnreal_smul _ hb.ne', hx,
    IsAddHaarMeasure.nnreal_smul _ hb.ne', hz, ?_, ?_⟩
  · intro A ho ha
    rw [Measure.smul_apply, hs A ho ha, Measure.smul_apply]
    rfl
  · intro A ho ha
    rw [Measure.prod_smul_right, Measure.smul_apply, ht A ho ha]

omit [CharZero F] in
private theorem lie_top (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [Smooth H.X.hom] :
    T2Space (Space H) ∧ SecondCountableTopology (Space H) ∧ LocallyCompactSpace (Space H) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : IsModuleTopology F (Space H) := ⟨rfl⟩
  have : Module.Free F (Space H) := Module.Free.of_divisionRing F (Space H)
  let b := Module.finBasis F (Space H)
  let e : Space H ≃ₜ (Fin (Module.finrank F (Space H)) → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  exact ⟨e.isEmbedding.t2Space, e.isEmbedding.secondCountableTopology,
    e.isOpenEmbedding.locallyCompactSpace⟩

end TorusChart

open private RationalLie.completeIntegers from Langlands.Endoscopy.Weighted.CoverNormalization

open TorusChart in
set_option maxHeartbeats 2400000 in
/-- Transport the toral charts along the local product, and normalize the second factor. -/
theorem coverTorusMeasures : CoverTorusMeasuresStatement.{u} := by
  intro F _ _ _ _ _ G H _ _ _ _ i M N A _ hH _ Y X _ hx a hs dt ht
  let := rationalPoint_t2Space F G
  let := rationalPoint_t2Space F H
  let := rationalPoint_t2Space F A.Z
  let := rationalPoint_secondCountableTopology F H
  let := rationalPoint_secondCountableTopology F A.Z
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_locallyCompactSpace F H
  let := rationalPoint_locallyCompactSpace F A.Z
  have : LocallyCompactSpace (stabilizer (rationalPoints G) Y) :=
    (stabilizerStatement G Y).1.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace (stabilizer (rationalPoints H) X) :=
    (stabilizerStatement H X).1.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (stabilizer (rationalPoints H) X) :=
    (stabilizerStatement H X).1.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let := RationalLie.completeIntegers F
  obtain ⟨ez,hz⟩ := exists_chart A.torus
  obtain ⟨hcomm,es,he⟩ := stabilizer_chart hx
  obtain ⟨et,hp⟩ := product_chart A.prod A.continuous hs (A.center Y a)
    A.zmodel.data.first A.h.data.first A.g.data.first A.fibers.bijOn ez es
  have : Smooth H.X.hom := hH.smooth
  have : Smooth A.Z.X.hom := A.torus.smooth
  obtain ⟨_,_,_⟩ := lie_top A.Z
  obtain ⟨_,_,_⟩ := lie_top H
  have : IsModuleTopology F (Space H) := ⟨rfl⟩
  have : IsModuleTopology F (Space A.Z) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space H) := IsModuleTopology.isTopologicalAddGroup F _
  have : IsTopologicalAddGroup (Space A.Z) := IsModuleTopology.isTopologicalAddGroup F _
  have hclosed : IsClosed (commutant X : Set (Space H)) :=
    isClosed_eq (IsModuleTopology.continuous_of_linearMap (LieAlgebra.ad F _ X))
      (continuous_const (y := (0 : Space H)))
  have : LocallyCompactSpace (commutant X) := hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (commutant X) :=
    hclosed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨ds,dx,dy,hds,hdx,hdy,vz,vs,vt⟩ := normalize ez es et (groupHaar A.O) dt
  refine ⟨ds,hds,⟨fun s => ?_⟩, ⟨{
    dx := dx
    dy := dy
    hx := hdx
    hy := hdy
    ez := ez.measured vz
    es := es.measured vs
    et := et.measured vt
    graphZ := hz
    graphS := he
    product := fun x _ y _ _ => hp x y }⟩⟩
  rw [show (· * s) = (s * ·) from funext (fun t => hcomm t s)]
  exact map_mul_left_eq_self ds s

end Langlands.Endoscopy.Weighted.RationalLie
