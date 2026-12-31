import Langlands.Stabilization.Global.HeckeFactorDetection
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Representation.Unitary.IntegratedOperator
import Langlands.Global.AdelicGroupPolish
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Detection by products of slices of one Hecke test -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Archimedean Langlands.Analysis

namespace Langlands.Stabilization.Global

universe w i k z d a₁ b₁ c₁ y

namespace FactorDetection

variable {H X Y : Type} [Group H] [Group X] [Group Y]
  {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem nonzero_product (π : H →* (V →L[ℂ] V)) (hir : IsTopologicallyIrreducible π)
    (j : X →* H) (k : Y →* H) (hs : ∀ g, ∃ a b, g = k b * j a)
    {A B : V →L[ℂ] V} (ha : A ≠ 0) (hb : B ≠ 0)
    (hA : ∀ b, Commute A (π (k b))) (hB : ∀ a, Commute B (π (j a))) : A * B ≠ 0 := by
  intro h
  let W : Submodule ℂ V := ⨅ g, (A * π g).ker
  have hW (v : V) : v ∈ W ↔ ∀ g, (A * π g) v = 0 := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hc : IsClosed (W : Set V) := by
    simp only [W, Submodule.coe_iInf]
    exact isClosed_iInter fun g => (A * π g).isClosed_ker
  have hi (g : H) (v : V) (hv : v ∈ W) : π g v ∈ W := by
    apply (hW _).mpr
    intro t
    change ((A * π t) * π g) v = 0
    rw [mul_assoc, ← map_mul]
    exact (hW v).mp hv _
  rcases hir.2 W hc hi with hbot | htop
  · apply hb
    ext v
    change B v = 0
    rw [← Submodule.mem_bot (R := ℂ), ← hbot, hW]
    intro g
    obtain ⟨a, b, rfl⟩ := hs g
    change ((A * π (k b * j a)) * B) v = 0
    rw [map_mul, ← mul_assoc, (hA b).eq, mul_assoc, ← (hB a).eq,
      ← mul_assoc, mul_assoc (π (k b)), h, mul_zero, zero_mul]
    rfl
  · apply ha
    ext v
    have hv := (hW v).mp (htop.symm ▸ Submodule.mem_top) 1
    rwa [map_one, mul_one] at hv

private theorem slice [MeasurableSpace X] (m : Measure X) (π : X →* (V →L[ℂ] V))
    (hn : ∀ g v, ‖π g v‖ = ‖v‖) (hm : ∀ v, AEStronglyMeasurable (fun g => π g v) m)
    (f : X → ℂ) (hf : AEStronglyMeasurable f m) (v : V)
    (h : (∫ g, f g • π g v ∂m) ≠ 0) :
    ∃ A : V →L[ℂ] V, A ≠ 0 ∧
      (∀ T : V →L[ℂ] V, (∀ g, Commute T (π g)) → Commute A T) ∧
      ∀ u, Integrable (fun g => f g • π g u) m ∧ A u = ∫ g, f g • π g u ∂m := by
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have hi : Integrable f m := by
    apply (integrable_norm_iff hf).mp
    refine ((Integrable.of_integral_ne_zero h).norm.div_const ‖v‖).congr ?_
    exact Filter.Eventually.of_forall fun g => by
      change ‖f g • π g v‖ / ‖v‖ = ‖f g‖
      rw [norm_smul, hn, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hv)]
  let A := integratedIsometricAction m π hn hm f hi
  have hu (u : V) := isometricActionIntegrand_integrable m π hn hm f hi u
  refine ⟨A, fun he => h (show A v = 0 by rw [he]; rfl), ?_, fun u => ⟨hu u, rfl⟩⟩
  intro T ht
  change A * T = T * A
  ext u
  change (∫ g, f g • π g (T u) ∂m) = T (∫ g, f g • π g u ∂m)
  rw [← T.integral_comp_comm (hu u)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  dsimp only
  rw [map_smul]
  exact congrArg (f g • ·) (DFunLike.congr_fun (ht g).eq.symm u)

private theorem normalize [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (M : HaarData H) (e : (X × Y) ≃ₜ* H) :
    let := M.measurable
    ∃ (m : Measure X) (ν : Measure Y), SigmaFinite m ∧ SigmaFinite ν ∧
      MeasurePreserving e (m.prod ν) M.vol := by
  let := M.measurable
  let := M.borel
  let := M.haar
  let m := (Measure.haar : Measure X)
  let ν := (Measure.haar : Measure Y)
  let c := Measure.haarScalarFactor M.vol ((m.prod ν).map e)
  refine ⟨c • m, ν, inferInstance, inferInstance, e.continuous.measurable, ?_⟩
  rw [Measure.prod_smul_left, Measure.map_smul]
  exact (Measure.isMulLeftInvariant_eq_smul M.vol ((m.prod ν).map e)).symm
  exact e.continuous.measurable.aemeasurable

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}

set_option maxHeartbeats 650000 in
private theorem detect (R : TestAction.{z} M Q) (hir : IsTopologicallyIrreducible R.π)
    (hu : R.PreservesInner) (p : Q) (hp : R.act p ≠ 0) (hpc : Continuous p.val)
    (j : X →* H) (k : Y →* H) (hj : Continuous j) (hk : Continuous k)
    (hc : ∀ a b, Commute (j a) (k b))
    (e : (X × Y) ≃ₜ* H) (he : ∀ a b, e (a,b) = j a * k b) :
    ∃ (x : X) (y : Y), ∀ f : Q, (∀ a b, f.val (e (a,b)) = p.val (e (a,y)) * p.val (e (x,b))) →
      R.act f ≠ 0 ∧ ∃ A B : R.V →L[ℂ] R.V,
        (∀ T : R.V →L[ℂ] R.V, (∀ g, Commute T (R.π (j g))) → Commute A T) ∧
        (∀ g, Commute B (R.π (j g))) ∧ R.act f = A * B := by
  let := M.measurable
  let := M.borel
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨m, n, hm, hn, hmn⟩ := normalize M e
  have hjk (a b) : Commute (R.π (j a)) (R.π (k b)) := (hc a b).map R.π
  have hnorm (g : H) (v : R.V) : ‖R.π g v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner]
  have ho (v : R.V) : Continuous fun g => R.π g v :=
    R.continuous.comp (continuous_id.prodMk continuous_const)
  have ha (f : Q) (v : R.V) :
      Integrable (fun t : X × Y => f.val (e t) • R.π (e t) v) (m.prod n) ∧
        R.act f v = ∫ t, f.val (e t) • R.π (e t) v ∂m.prod n := by
    refine ⟨hmn.integrable_comp_of_integrable (R.integrable f v), ?_⟩
    rw [R.integrated]
    exact (hmn.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding
      (fun g => f.val g • R.π g v)).symm
  obtain ⟨v,hv⟩ : ∃ v, R.act p v ≠ 0 := by
    by_contra! h
    exact hp (ContinuousLinearMap.ext h)
  rw [(ha p v).2] at hv
  obtain ⟨x,hx⟩ := exists_ne_zero_of_integral_ne_zero
    (show (∫ a, ∫ b, p.val (e (a,b)) • R.π (e (a,b)) v ∂n ∂m) ≠ 0 by
      rwa [← integral_prod _ (ha p v).1])
  obtain ⟨y,hy⟩ := exists_ne_zero_of_integral_ne_zero
    (show (∫ b, ∫ a, p.val (e (a,b)) • R.π (e (a,b)) v ∂m ∂n) ≠ 0 by
      rwa [← integral_prod_symm _ (ha p v).1])
  obtain ⟨A,hA,hAT,hAv⟩ := slice m (R.π.comp j) (fun a => hnorm (j a))
    (fun u => ((ho u).comp hj).aestronglyMeasurable) (fun a => p.val (e (a,y)))
    ((hpc.comp (e.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (R.π (k y) v) (by
      simpa only [he, map_mul, MonoidHom.comp_apply, mul_apply_eq_comp] using hy)
  obtain ⟨B,hB,hBT,hBv⟩ := slice n (R.π.comp k) (fun b => hnorm (k b))
    (fun u => ((ho u).comp hk).aestronglyMeasurable) (fun b => p.val (e (x,b)))
    ((hpc.comp (e.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (R.π (j x) v) (by
      simpa only [he, (hc x _).eq, map_mul, MonoidHom.comp_apply, mul_apply_eq_comp]
        using hx)
  have hAj (b : Y) : Commute A (R.π (k b)) := hAT _ fun a => (hjk a b).symm
  have hBk (a : X) : Commute B (R.π (j a)) := hBT _ (hjk a)
  have hs (g : H) : ∃ a b, g = k b * j a := by
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective g
    exact ⟨a, b, (he a b).trans (hc a b).eq⟩
  refine ⟨x, y, ?_⟩
  intro f hf
  have hab : R.act f = A * B := by
    ext u
    rw [(ha f u).2, integral_prod _ (ha f u).1, mul_apply_eq_comp,
      (hAv _).2, (hBv u).2]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun a => ?_
    dsimp only
    rw [← (R.π.comp j a).integral_comp_comm (hBv u).1, ← integral_smul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun b => ?_
    dsimp only [MonoidHom.comp_apply]
    rw [hf, he a b, map_mul, mul_apply_eq_comp, mul_smul, map_smul]
  exact ⟨hab.symm ▸ nonzero_product R.π hir j k hs hA hB hAj hBk, A, B, hAT, hBk, hab⟩

end FactorDetection

open FactorDetection

set_option maxHeartbeats 1600000 in
private theorem detect_place {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G}
    {M : HaarData (AdelicGroupPoints F G)} (R : TestAction.{z} M (D.symmetric σ))
    (hir : IsTopologicallyIrreducible R.π) (hu : R.PreservesInner) (p : D.symmetric σ)
    (hp : R.act p ≠ 0) (v : Place F) (hs : D.Splits σ v) :
    let π := R.π.comp (ofPlace F G v)
    ∃ (x : PlaceGroupPoints F G v) (y : awayKernel F G {v}) (f : D.symmetric σ),
      f.val = HeckeData.multiplyAt v (fun a => p.val (ofPlace F G v a * y.val))
        (fun b => p.val (ofPlace F G v x * b.val)) ∧
      R.act f ≠ 0 ∧ ∃ A B : R.V →L[ℂ] R.V,
        (∀ T : R.V →L[ℂ] R.V, (∀ g, Commute T (π g)) → Commute A T) ∧
          (∀ g, Commute B (π g)) ∧ R.act f = A * B := by
  let J := awayKernel F G {v}
  let : SecondCountableTopology J :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F G) (fun b : J => b.val)
  let : LocallyCompactSpace J := (isClosed_awayKernel F G {v}).locallyCompactSpace
  let : SecondCountableTopology (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).locallyCompactSpace
  have hJ (g : AdelicGroupPoints F G) : g ∈ J ↔ atPlace F G v g = 1 := by
    simp only [J, mem_awayKernel, Finset.mem_singleton, forall_eq]
  have hc (a) (b : J) : Commute (ofPlace F G v a) b.val := by
    change _ * _ = _ * _
    apply ext_atPlace F G
    intro t
    simp only [map_mul]
    by_cases ht : t = v
    · subst t
      rw [(hJ _).mp b.property, mul_one, one_mul]
    · rw [atPlace_ofPlace_of_ne F G v t ht, one_mul, mul_one]
  let e := splitMulHomeomorph (atPlace F G v) (ofPlaceContinuous F G v) J
    (atPlace_ofPlace_same F G v) hJ hc
  obtain ⟨x,y,hxy⟩ := detect R hir hu p hp p.property.1.1.1 (ofPlace F G v) J.subtype
    (continuous_ofPlace F G v) continuous_subtype_val hc e (fun _ _ => rfl)
  let f : D.symmetric σ := ⟨_, (placeTests D σ v).1.mp hs p p x y⟩
  refine ⟨x, y, f, rfl, hxy f ?_⟩
  exact HeckeData.multiplyAt_apply v (fun a => p.val (ofPlace F G v a * y.val))
    (fun b => p.val (ofPlace F G v x * b.val))

theorem heckeFactorDetection : HeckeFactorDetectionStatement.{w,i,k,z,d,a₁,b₁,c₁,y} := by
  refine ⟨fun R => detect_place R, ?_⟩
  intro occ F _ _ G _ W _ _ L a D X E K C hc hu hn he
  apply occ.2 K C hc hu he
  intro l v
  let e := K.fixedDatum l
  let : LocallyOfFiniteType (X.group (E.coord l.val)).X.hom := hc.finiteType e
  obtain ⟨p,hp⟩ := hn l
  obtain ⟨_, _, f, _, hf, A, B, hA, hB, hab⟩ := detect_place (E.rep l.val)
    (E.irreducible l.val) (hu l) p hp v.val ((K.B.target e).split v)
  refine ⟨f, hf, A, B, ?_, fun g => hB (((C e).point v).symm g), hab⟩
  intro T ht
  apply hA T
  intro g
  obtain ⟨x,rfl⟩ := ((C e).point v).symm.surjective g
  exact ht x

end Langlands.Stabilization.Global
