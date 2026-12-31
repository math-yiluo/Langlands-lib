import Langlands.Endoscopy.Weighted.CoverIntegrability
import Langlands.Endoscopy.Weighted.ToralLieCentralizerProof
import Langlands.Endoscopy.LieKernel.RegularCartan
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Dynamic.RingWeightLift
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Lie.ElementCentralizerTangent
import Langlands.GroupScheme.Lie.ElementCentralizerTorus
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Detecting regularity of a toral vector on rational points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.RationalLie
open GroupScheme MulAction Langlands.Ngo Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie
open LieKernel.RegularCartan

universe u
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {t : T.toGrp ⟶ G}

/-- The vector lies in a rational maximal torus and its stabilizer on
rational points is commutative. -/
def AbelianToral (x : Space G) : Prop :=
  IsMulCommutative (stabilizer (rationalPoints G) x) ∧
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
    IsMaximalTorus t ∧ ∃ v : lieKernel T.toGrp F, Additive.ofMul (Lie.targetMap t F v) = x

/-- A toral vector can be singular. Its full centralizer is still
connected reductive in characteristic zero. -/
theorem centralizer_of_toral [CharZero F] (hG : IsConnectedReductive G) (ht : IsMaximalTorus t)
    (v : lieKernel T.toGrp F) {H : GroupScheme (Spec (CommRingCat.of F))} {j : H ⟶ G}
    (hj : IsClosedSubgroup j)
    (hc : (Lie.elementCentralizer G (Lie.targetMap t F v)).IsRepresentedBy j) :
    IsConnectedReductive H := by
  let K := SeparableClosure F
  let d := pinning K hG t ht
  let ξ := (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm
    (lieKernelMap T.toGrp (Algebra.ofId F K) v)
  obtain ⟨e, he, -⟩ := toralTangent K d.toSplitPinning.torus d.toSplitPinning.isSplitTorus
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have := hG.smooth
  apply IsConnectedReductive.of_fieldExtension (k := F) («K» := K)
  apply toralLieCentralizer d.toSplitPinning (weyl_unit d) ξ _ (he K ξ) _
    (hj.baseChange (algebraBaseMap F K))
  rw [show toralVector d.toSplitPinning ξ = _ from toralVector_pinning K hG t ht v]
  change (Lie.elementCentralizer _ (Lie.kernelFieldExtension (K := K) G
    (Lie.targetMap t F v))).IsRepresentedBy _
  rw [Lie.elementCentralizer_fieldBaseChange]
  exact hc.baseChange (algebraBaseMap F K)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Commutation with rational torus points detects membership in the torus. -/
theorem mem_maximal_of_commute (hG : IsConnectedReductive G) (ht : IsMaximalTorus t)
    {g : rationalPoints G} (h : ∀ a : rationalPoints T.toGrp, Commute (rationalPoints.map t a) g) :
    g ∈ (rationalPoints.map t).range := by
  have : IsAffineHom T.toGrp.X.hom := ht.2.1.isAffineHom
  have := ht.1.smooth
  have := ht.1.connectedSpace
  have : IsReduced T.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ T.X.hom
  have hg : g ∈ centralizerPoints t := by
    apply (mem_centralizerPoints t).mpr
    apply Grp.hom_ext
    apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F T.toGrp)
    intro a
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    have he : (a ≫ t.hom.hom) * g = g * (a ≫ t.hom.hom) := h a
    rw [← he, mul_inv_cancel_right]
  have hz := centralizerPoints_le_torusCentralizer t hg
  rw [maximalTorusCentralizer F G hG T t ht] at hz
  exact SubgroupFunctor.mem_range.mp hz

variable [LocallyOfFiniteType G.X.hom]

theorem AbelianToral.regular [CharZero F] (hG : IsConnectedReductive G) {x : Space G}
    (hx : AbelianToral x) : RegularTorus x := by
  obtain ⟨ha, T, t, ht, v, rfl⟩ := hx
  rw [stabilizer_eq_elementCentralizer] at ha
  let C := Lie.elementCentralizer G (Lie.targetMap t F v)
  obtain ⟨H, j, hj, hc⟩ := Lie.elementCentralizer_isClosedRepresentable G (Lie.targetMap t F v)
  have hH := centralizer_of_toral hG ht v hc hj
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  have hle : SubgroupFunctor.range t ≤ C := Lie.range_le_elementCentralizer_target t v
  have hr : SubgroupFunctor.range j ≤ SubgroupFunctor.range t := by
    apply SubgroupFunctor.range_le_of_localField_points ht.2.1
    rw [hj.2]
    intro g hg
    apply SubgroupFunctor.mem_range.mpr
    apply mem_maximal_of_commute hG ht
    intro a
    exact Subgroup.le_centralizer_iff_isMulCommutative.mpr ha hg _
      (hle _ (SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩))
  have hZ : C.IsRepresentedBy t := ⟨ht.2.1.mono_overHom, le_antisymm hle (hj.2.ge.trans hr)⟩
  exact ⟨lieDiscriminant_ne_zero (SeparableClosure F) hG t ht v
    (rootValue_ne_zero (SeparableClosure F) hG t ht v hZ), T, t, ht, hZ⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem RegularTorus.abelianToral {x : Space G} (hx : RegularTorus x) : AbelianToral x := by
  obtain ⟨-, T, t, ht, hc⟩ := hx
  refine ⟨?_, T, t, ht, ?_⟩
  · rw [stabilizer_eq_elementCentralizer, ← hc.2]
    apply Subgroup.le_centralizer_iff_isMulCommutative.mp
    intro g hg a ha
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp ha
    exact (show Commute w u from mul_comm w u).map (rationalPoints.map t)
  · have : IsAffineHom T.toGrp.X.hom := ht.2.1.isAffineHom
    obtain ⟨v, hv⟩ := (Lie.mem_range_targetMapLinear_iff hc x).mpr
      (Lie.mem_elementCentralizerLie_self x.toMul)
    exact ⟨v.toMul, hv⟩

end Langlands.Endoscopy.Weighted.RationalLie
