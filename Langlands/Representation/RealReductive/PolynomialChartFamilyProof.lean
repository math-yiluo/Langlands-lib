import Langlands.Representation.RealReductive.PolynomialChartFamilyStatement
import Langlands.Representation.RealReductive.PolynomialCoordinatesProof
import Mathlib.Analysis.Calculus.FDeriv.Prod

open Module Topology
set_option autoImplicit false
namespace Langlands.RealReductive

universe u

private theorem polyPi {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Fintype ι]
    {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)]
    {a : X → ∀ i, Y i} (h : ∀ i, HasPolynomialCoordinates (fun x => a x i)) :
    HasPolynomialCoordinates a := by
  classical
  have he : a = fun x => ∑ i, LinearMap.single ℝ Y i (a x i) := by
    funext x; exact (Finset.univ_sum_single (a x)).symm
  rw [he]
  exact HasPolynomialCoordinates.sum _ fun i _ => (h i).post _

set_option maxHeartbeats 1400000 in
theorem polynomialChartFamily (A : Type u) [AddCommGroup A] [Module ℝ A]
    (d : ℕ) (ι : Type) [Fintype ι] : PolynomialChartFamilyStatement A d ι := by
  classical
  intro C
  let X := fun i => (C i).E
  let Y := fun i => (C i).F × (Fin d → ℂ)
  let E := ∀ i, X i
  let F := E × (∀ i, Y i)
  let p : E → F := fun v => (v, fun i => ((C i).p (v i), (C i).q (v i)))
  let π := fun v : E => ∑ i, (C i).π (v i)
  let U : ι → F →ₗ[ℝ] F := fun i =>
    let pr : F →ₗ[ℝ] E := .fst _ _ _
    let L : F →ₗ[ℝ] Y i := (LinearMap.proj i).comp (.snd _ _ _)
    (pr - (LinearMap.single ℝ X i).comp ((LinearMap.proj i).comp pr)).prod
      ((LinearMap.single ℝ Y i).comp (((LinearMap.fst _ _ _).comp L).prod 0))
  let q : ι → F →ₗ[ℝ] (Fin d → ℂ) := fun i =>
    (LinearMap.snd _ _ _).comp ((LinearMap.proj i).comp (LinearMap.snd _ _ _))
  have hp : HasPolynomialCoordinates p := by
    refine (HasPolynomialCoordinates.linear (LinearMap.id : E →ₗ[ℝ] E)).pair (polyPi ?_)
    intro i
    have hproj := HasPolynomialCoordinates.linear (LinearMap.proj i : E →ₗ[ℝ] X i)
    exact ((C i).polyP.pair (C i).polyQ).comp hproj
  refine ⟨E,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    p,π,U,q,hp,?_⟩
  rintro i x z D ⟨u,hu,he,hk,hz,hd⟩
  let S := ContinuousLinearMap.single ℝ X i
  let w := S ∘ u
  have hwi (t) : w t i = u t := Pi.single_eq_same _ _
  have hder := S.hasFDerivAt.comp 0 (hu.differentiableAt one_ne_zero).hasFDerivAt
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := X) i
  have hp' := ((hp.contDiffAt (w 0) (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hfst (v) : (fderiv ℝ p (w 0) v).1 = v := by
    have h := (ContinuousLinearMap.fst ℝ E (∀ i, Y i)).hasFDerivAt.comp (w 0) hp'
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v
  let L : F →L[ℝ] Y i := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hs := ((C i).polyP.contDiffAt (w 0 i) (n := 1)).differentiableAt one_ne_zero
  have ht := ((C i).polyQ.contDiffAt (w 0 i) (n := 1)).differentiableAt one_ne_zero
  have hpp := (hs.hasFDerivAt.prodMk ht.hasFDerivAt).comp (w 0) P.hasFDerivAt
  have hpair := (L.hasFDerivAt.comp (w 0) hp').unique hpp
  have hpair' (v) : (fderiv ℝ p (w 0) v).2 i =
      (fderiv ℝ (C i).p (u 0) (v i), fderiv ℝ (C i).q (u 0) (v i)) := by
    rw [← hwi]
    exact DFunLike.congr_fun hpair v
  refine ⟨w,S.contDiff.contDiffAt.comp 0 hu,?_,?_,?_,?_⟩
  · filter_upwards [he] with t ht'
    constructor
    · unfold π
      rw [Finset.sum_eq_single i, hwi, ht'.1]
      · intro j _ hji
        change (C j).π (Pi.single (M := X) i (u t) j) = 0
        rw [Pi.single_eq_of_ne hji, map_zero]
      · simp
    · change (w t - Pi.single i (w t i), Pi.single (M := Y) i ((C i).p (w t i), 0)) = 0
      rw [hwi, ht'.2, show w t = Pi.single i (u t) from rfl, sub_self]
      simp
      rfl
  · intro v hv
    change ((fderiv ℝ p (w 0) v).1 - Pi.single i ((fderiv ℝ p (w 0) v).1 i),
      Pi.single (M := Y) i (((fderiv ℝ p (w 0) v).2 i).1, 0)) = 0 at hv
    rw [hfst,hpair'] at hv
    have hv' : v = Pi.single i (v i) := sub_eq_zero.mp (congrArg Prod.fst hv)
    have hpi := congrArg (fun b : F => (b.2 i).1) hv
    simp only [Pi.single_eq_same, Prod.snd_zero, Pi.zero_apply, Prod.fst_zero] at hpi
    obtain ⟨t,ht'⟩ := hk (v i) hpi
    refine ⟨t,?_⟩
    rw [hder.fderiv, ContinuousLinearMap.comp_apply, ht']
    exact hv'.symm
  · change (C i).q (w 0 i) = z
    rw [hwi,hz]
  · rw [← hd]
    congr 1
    ext j l
    change ((fderiv ℝ p (w 0) (fderiv ℝ w 0 (Pi.single l 1))).2 i).2 j = _
    rw [hpair',hder.fderiv,ContinuousLinearMap.comp_apply]
    change fderiv ℝ (C i).q (u 0) (Pi.single (M := X) i _ i) j = _
    rw [Pi.single_eq_same]
    rfl

end Langlands.RealReductive
