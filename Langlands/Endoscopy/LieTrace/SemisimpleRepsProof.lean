import Langlands.Endoscopy.LieTrace.ChartCompactnessProof
import Langlands.Endoscopy.LieTrace.TorusChartsProof
import Langlands.Endoscopy.LieKernel.RegularCartan
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Rational orbit representatives in a semisimple Lie stable class -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel Weighted.StableToralClassProof MulAction ChartCompactness
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 5000

namespace SemisimpleReps
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

private theorem representatives (A : Set (Space G))
    (hf : (orbit (rationalPoints G) '' A).Finite) : Nonempty (Orbits G A) := by
  classical
  let I := ↥(orbit (rationalPoints G) '' A)
  let : Fintype I := hf.fintype
  have h (i : I) : ∃ a ∈ A, orbit (rationalPoints G) a = i.val := i.property
  choose p hp he using h
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, p ∘ e, fun i => hp (e i), ?_, ?_⟩
  · intro a ha
    let i : I := ⟨_,a,ha,rfl⟩
    refine ⟨e.symm i, orbit_eq_iff.mp ?_⟩
    rw [Function.comp_apply, e.apply_symm_apply, he]
  · intro i j hij
    have h := orbit_eq_iff.mpr hij
    rw [Function.comp_apply, Function.comp_apply, he, he] at h
    exact e.injective (Subtype.ext h.symm)

variable [CharZero F] [IsAlgClosure F K]

private theorem finite_section (hG : IsConnectedReductive G) (x : Space G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j) :
    {t : lieKernel T.toGrp F | Additive.ofMul (Lie.targetMap j F t) ∈ stable G K x}.Finite := by
  let : IsAffineHom T.toGrp.X.hom := hj.2.1.isAffineHom
  let := hj.1.smooth
  let : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
    (hG.baseChange_fieldPoint (algebraBaseMap F K)).isAffineHom
  let p := (RegularCartan.pinning K hG j hj).toSplitPinning
  let e (t : lieKernel T.toGrp F) : lieKernel p.torus.toGrp K :=
    (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm (lieKernelMap T.toGrp (Algebra.ofId F K) t)
  let f (t : lieKernel T.toGrp F) := fun χ => coord (e t) χ
  have hf : Function.Injective f := by
    intro t t' h
    have ht : e t = e t' := coord_injective p.isSplitTorus (congrFun h)
    apply Additive.ofMul.injective
    apply Lie.lieKernelMapLinear_base_injective F K T.toGrp
    exact congrArg Additive.ofMul ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm.injective ht)
  let A := {t : lieKernel T.toGrp F | Additive.ofMul (Lie.targetMap j F t) ∈ stable G K x}
  rcases A.eq_empty_or_nonempty with ha | ⟨t₀,ht₀⟩
  · change A.Finite
    rw [ha]
    exact Set.finite_empty
  have := Ngo.finite_weylGroup p.rootDatum
  let points := fun w : p.rootDatum.weylGroup => fun χ : characterLattice p.torus =>
    coord (e t₀) (w • χ)
  let L := Lie.kernelBaseChangeLinearEquiv F K G K
  have ht (t : lieKernel T.toGrp F) : L (Ngo.toralVector p (e t)) =
      (GeometricLie.extend K G (Additive.ofMul (Lie.targetMap j F t))).val := by
    rw [show Ngo.toralVector p (e t) = _ from
      RegularCartan.toralVector_pinning K hG j hj t]
    exact L.apply_symm_apply _
  apply Set.Finite.of_finite_image (f := f) _ hf.injOn
  refine (Set.finite_range points).subset ?_
  rintro _ ⟨t,⟨g,hg⟩,rfl⟩
  obtain ⟨g₀,hg₀⟩ := ht₀
  have hh : adjoint _ K ((Lie.affineBaseChangeEquiv F K G K).symm (g₀ * g⁻¹))
      (Ngo.toralVector p (e t)) = Ngo.toralVector p (e t₀) := by
    apply L.injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply,
      ht, ht, ← hg, adjoint_mul_apply, adjoint_inv_apply, hg₀]
  obtain ⟨w,hw⟩ := conj_coord p _ hh
  exact ⟨w,(funext hw).symm⟩

end SemisimpleReps

theorem semisimpleReps : SemisimpleRepsStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ G _ _ hG x hx
  obtain ⟨X⟩ := hx
  obtain ⟨n,T,j,hj,hcover⟩ := maximalTorusRationalConjugacyFiniteness F G hG
  apply SemisimpleReps.representatives
  have hfin := fun i => (SemisimpleReps.finite_section (K := K) hG x (T i) (j i) (hj i)).image
    (fun t => orbit (rationalPoints G) (Additive.ofMul (Lie.targetMap (j i) F t)))
  refine (Set.finite_iUnion hfin).subset ?_
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨Y⟩ := stable_chart torusCharts hG X hy
  obtain ⟨i,hi⟩ := hcover Y.T Y.i Y.maximal
  obtain ⟨g,t,hgy⟩ := move_chart (T := T i) Y hi
  refine Set.mem_iUnion.mpr ⟨i,t,?_,?_⟩
  · change Additive.ofMul (Lie.targetMap (j i) F t) ∈ stable G K x
    rw [← hgy]
    obtain ⟨a,ha⟩ := hy
    refine ⟨GaloisPoint.extend F K G (AffineWeil.sectionsCoeffEquiv F G g) * a,?_⟩
    rw [adjoint_mul_apply, ha, GeometricLie.extend_smul]
    rfl
  · change orbit (rationalPoints G) (Additive.ofMul (Lie.targetMap (j i) F t)) = _
    rw [← hgy, orbit_smul]

end Langlands.Endoscopy.LieTrace
