import Langlands.Stabilization.Local.WeightedPadic.AdjointCenter
import Langlands.Endoscopy.LieTrace.TorusChartsProof
import Langlands.GroupScheme.Lie.SemisimpleJordanCentralizer
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.AdjointDominance
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Derived dimension and regularity in a semisimple centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
open GroupScheme Endoscopy Endoscopy.Weighted.RationalLie LieKernel.RegularCartan
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances
open LieAlgebra MulAction

set_option maxRecDepth 6000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]

open GroupScheme.Lie in
lemma semisimple_proper (x : Space G) (hn : ¬ IsNilpotent (ad F (Space G) x)) :
    elementCentralizerLie G (semisimpleKernel G x.toMul) ≠ ⊤ := by
  let c := finiteCoordinates G
  apply elementCentralizerLie_semisimpleKernel_ne_top c
  rintro ⟨n,hn'⟩
  apply hn
  refine ⟨n, ?_⟩
  let e := c.equiv (.of (CommRingCat.of F) F)
  have hp (k : ℕ) (y : Space G) :
      (adjointDifferentialFamily c x ^ k) (e y) = e ((ad F (Space G) x ^ k) y) := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      exact adjointDifferentialLieHom_apply_bracket c x _
  apply LinearMap.ext
  intro y
  apply e.injective
  change (adjointDifferentialFamily c x ^ n) = 0 at hn'
  rw [← hp, hn']
  exact (map_zero e).symm

lemma equivariant (j : H ⟶ G) (a : rationalPoints H) (y : Space H) :
    Lie.targetMapLinear j F (a • y) = rationalPoints.map j a • Lie.targetMapLinear j F y := by
  change _ = GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map j a)) _
  rw [AffineWeil.sectionsCoeffEquiv_target, adjoint_comp_targetMapLinear]
  rfl

variable {j : H ⟶ G} {s : Space G} (hj : IsClosedSubgroup j)
  (hc : (Lie.elementCentralizer G s.toMul).IsRepresentedBy j)

include hc in
lemma fixes_iff (g : rationalPoints G) : g • s = s ↔ ∃ h, rationalPoints.map j h = g := by
  change g ∈ stabilizer (rationalPoints G) s ↔ _
  rw [stabilizer_eq_elementCentralizer, ← hc.2]
  exact SubgroupFunctor.mem_range

include hc hj in
lemma regular_maximal {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ H}
    (ht : IsMaximalTorus t) (y : Space H) (hy : (Lie.elementCentralizer H y.toMul).IsRepresentedBy t) :
    IsMaximalTorus (t ≫ j) := by
  have : IsAffineHom T.toGrp.X.hom := ht.2.1.isAffineHom
  have : Mono j.hom.hom := hj.mono_overHom
  obtain ⟨u,hu⟩ := (mem_range_iff_lie_eq_zero s j hc s).mpr (lie_self s)
  have hey : ⁅s, Lie.targetMapLinear j F y⁆ = 0 :=
    (mem_range_iff_lie_eq_zero s j hc _).mp ⟨y,rfl⟩
  have huy : ⁅y,u⁆ = 0 := by
    apply Lie.targetMapLinear_injective j F
    rw [Lie.targetMapLinear_lie, hu, ← lie_skew, hey, neg_zero, map_zero]
  obtain ⟨w,hw⟩ := (mem_range_iff_lie_eq_zero y t hy u).mpr huy
  have hw' : Lie.targetMap (t ≫ j) F w.toMul = s.toMul := by
    apply Additive.ofMul.injective
    change Lie.targetMapLieHom (t ≫ j) F w = s
    rw [Lie.targetMapLieHom_comp]
    exact (congrArg (Lie.targetMapLinear j F) hw).trans hu
  refine ⟨ht.1, ht.2.1.comp hj, ?_⟩
  intro T' i' f hT' hi' hf
  have hw'' : Lie.targetMap i' F (Lie.targetMap f F w.toMul) = s.toMul := by
    rw [← hw']
    apply Subtype.ext
    change (w.toMul.val ≫ f.hom.hom) ≫ i'.hom.hom = w.toMul.val ≫ (t ≫ j).hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hf]
  let q := Lie.elementCentralizerTorusFactor j hc i' ⟨_, hw''⟩
  have hq : q ≫ j = i' := Lie.elementCentralizerTorusFactor_comp j hc i' ⟨_, hw''⟩
  apply ht.2.2 T' q f hT' (IsClosedSubgroup.of_comp hj (by rwa [hq]))
  apply hc.hom_ext
  rw [Category.assoc, hq, hf]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

include hc hj in
lemma regular_up (hG : IsConnectedReductive G) (y : Space H) (hy : RegularTorus y)
    (ht : ∀ g : rationalPoints G, g • Lie.targetMapLinear j F y = Lie.targetMapLinear j F y →
      ∃ h, rationalPoints.map j h = g) : RegularTorus (Lie.targetMapLinear j F y) := by
  apply AbelianToral.regular hG
  have ha := hy.abelianToral.1
  obtain ⟨-,T,t,hT,hT'⟩ := hy
  have : IsAffineHom T.toGrp.X.hom := hT.2.1.isAffineHom
  refine ⟨?_,T,t ≫ j,regular_maximal hj hc hT y hT',?_⟩
  · have : Mono j.hom.hom := hj.mono_overHom
    have hstab (g : rationalPoints G) (hg : g ∈ stabilizer (rationalPoints G)
        (Lie.targetMapLinear j F y)) : ∃ h ∈ stabilizer (rationalPoints H) y,
          rationalPoints.map j h = g := by
      obtain ⟨h,rfl⟩ := ht g hg
      exact ⟨h, Lie.targetMapLinear_injective j F ((equivariant j h y).trans hg), rfl⟩
    apply Subgroup.le_centralizer_iff_isMulCommutative.mp
    intro a ha' b hb'
    obtain ⟨u,hu,rfl⟩ := hstab a ha'
    obtain ⟨v,hv,rfl⟩ := hstab b hb'
    exact (show Commute v u from Subgroup.le_centralizer_iff_isMulCommutative.mpr ha hu v hv).map
      (rationalPoints.map j)
  · obtain ⟨w,hw⟩ := (mem_range_iff_lie_eq_zero y t hT' y).mpr (lie_self y)
    refine ⟨w.toMul, ?_⟩
    change Lie.targetMapLieHom (t ≫ j) F w = _
    rw [Lie.targetMapLieHom_comp]
    exact congrArg (Lie.targetMapLinear j F) hw

lemma reductive_of_semisimple (hG : IsConnectedReductive G) (hs : Lie.IsSemisimpleElement G s.toMul)
    (hj : IsClosedSubgroup j) (hc : (Lie.elementCentralizer G s.toMul).IsRepresentedBy j) :
    IsConnectedReductive H := by
  obtain ⟨T,t,ht,v,hv⟩ := (LieTrace.TorusChartsProof.chart_of_semisimple hG s hs).some
  rw [← hv] at hc
  exact centralizer_of_toral hG ht v hj hc

lemma smaller (A B : Datum F) (s : Space A.G) (j : B.G ⟶ A.G)
    (hj : IsClosedSubgroup j) (hc : (Lie.elementCentralizer A.G s.toMul).IsRepresentedBy j)
    (hp : Lie.elementCentralizerLie A.G s.toMul ≠ ⊤) :
    Module.finrank F B.V < Module.finrank F A.V := by
  have : Mono j.hom.hom := hj.mono_overHom
  let i := Lie.targetMapLieHom j F
  let d : B.V →ₗ[F] A.V := (i.toLinearMap.comp (derivedSeries F (Space B.G) 1).toSubmodule.subtype).codRestrict
    (derivedSeries F (Space A.G) 1).toSubmodule (fun v =>
      LieIdeal.derivedSeries_map_le (f := i) 1 (LieIdeal.mem_map (f := i) v.property))
  have hi : Injective d := fun x y h => Subtype.ext (Lie.targetMapLinear_injective j F
    (congrArg Subtype.val h))
  have hnot : ¬ Surjective d := by
    intro hd
    apply hp
    change (Lie.elementCentralizer A.G s.toMul).lie F = ⊤
    rw [SubgroupFunctor.lie_eq_range _ F j hc]
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨⟨z,v⟩,rfl⟩ := A.split.surjective x
    obtain ⟨w,hw⟩ := hd v
    obtain ⟨u,hu⟩ := (mem_range_iff_lie_eq_zero s j hc z.val).mpr (z.property s)
    exact ⟨u + w.val, by rw [map_add, hu, A.split_apply, show Lie.targetMapLinear j F w.val = v.val from
      congrArg Subtype.val hw]⟩
  exact lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi)
    (fun e => hnot ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp hi))

private lemma range_sup_top {L : Type} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (f g : L →ₗ[F] L) (hd : Disjoint (LinearMap.ker f) (LinearMap.range f))
    (hk : LinearMap.ker g ≤ LinearMap.ker f)
    (hstable : ∀ z ∈ LinearMap.range f, g z ∈ LinearMap.range f) :
    LinearMap.range g ⊔ LinearMap.ker f = ⊤ := by
  let W := LinearMap.range f
  let d : W →ₗ[F] W := g.restrict hstable
  have hi : Injective d := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (Submodule.disjoint_def.mp hd z.val (hk (LinearMap.mem_ker.mpr
      (congrArg Subtype.val hz))) z.property)
  have hw : W ≤ LinearMap.range g := by
    intro z hz
    obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨z,hz⟩
    exact ⟨v.val,congrArg Subtype.val hv⟩
  have ht : W ⊔ LinearMap.ker f = ⊤ := Lie.range_sup_eq_top_of_ker_le f _ le_rfl hd
  exact eq_top_iff.mpr (ht.ge.trans (sup_le_sup hw le_rfl))

/-- The transverse summand for the semisimple part is contained in the
orbit tangent space of any commuting element with smaller kernel. -/
lemma transverse {L : Type} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (a b : L) (hab : ⁅a,b⁆ = 0)
    (hd : Disjoint (LinearMap.ker (ad F L a)) (LinearMap.range (ad F L a)))
    (hk : LinearMap.ker (ad F L b) ≤ LinearMap.ker (ad F L a)) :
    LinearMap.range (ad F L b) ⊔ LinearMap.ker (ad F L a) = ⊤ := by
  apply range_sup_top _ _ hd hk
  rintro _ ⟨v,rfl⟩
  exact ⟨⁅b,v⁆, show ⁅a,⁅b,v⁆⁆ = ⁅b,⁅a,v⁆⁆ by rw [leibniz_lie, hab, zero_lie, zero_add]⟩

end Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
