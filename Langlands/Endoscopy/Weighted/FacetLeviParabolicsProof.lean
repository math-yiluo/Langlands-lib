import Langlands.Endoscopy.Weighted.FacetLeviSlice
import Langlands.Endoscopy.Weighted.LocalVerticesProof
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.FacetCellCovering
import Langlands.GroupScheme.Dynamic.RealizedLeviNesting
import Langlands.GroupScheme.Dynamic.CentralizerRestriction
import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.Rational.ParabolicLeviRealization

/-! # Parabolics of an intermediate Levi with the inherited special compact

This file proves `Facet.LeviParabolicsStatement`. Let `J` be a parabolic of the chart group
`G` with Levi `L` containing the Levi `M` of the inherited realization. The rational
parabolics of `L` with Levi `M` are listed by `localVertices`, once one such parabolic exists
and each of them has the Iwasawa covering for the compact `K_L = K_G ∩ L(F)` induced by the
special compact `K_G` of `G`. A parabolic of `L` with Levi `M` comes from a cocharacter of `M`
restricted to `L`. A parabolic `P'` of `L` with Levi `M` extends to the parabolic `P' U` of
`G`, which has Levi `M` and is contained in the parabolic `Q = L U` of `J`. The complete
list of parabolics of `G` with Levi `M` gives `G(F) = (P' U)(F) K_G`. For `x ∈ L(F)` write
`x = y u k` with `y ∈ P'(F)`, `u ∈ U(F)` and `k ∈ K_G`. Then `k = (y⁻¹ x) u'` with
`u' ∈ U(F)`, and the Levi component `y⁻¹ x` of `k` lies in `K_G`, since `K_G` is the fixer
of the special position. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie Pointwise

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

local notation "K" => SeparableClosure F

local instance leviParabolicsRootsFintype : Fintype R := Fintype.ofFinite R

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q)

/-- An element `l b` of the parabolic, with `l` in the Levi and `b` in the radical, lies in
the special compact only if `l` does. -/
theorem levi_mem_of_mul_mem (l : rationalPoints J.L.G) (b : rationalPoints J.U)
    (hg : rationalPoints.map J.l l * J.unipotent b ∈ Y.base.model.integralPoints) :
    rationalPoints.map J.l l ∈ Y.base.model.integralPoints := by
  obtain ⟨ν, -, hL, hU⟩ := J.exists_cocharacter
  have hg' : rationalPoints.map (J.u ≫ J.Q.p) b⁻¹ * rationalPoints.map J.l l⁻¹ ∈
      Y.base.model.integralPoints := by
    rw [map_inv, map_inv, ← mul_inv_rev]
    exact inv_mem hg
  rw [Y.base.points] at hg
  rw [Y.base.points] at hg'
  rw [Y.base.points]
  unfold Chart.Fixes at hg hg' ⊢
  obtain ⟨hv, hs⟩ := hg
  obtain ⟨-, hs'⟩ := hg'
  set c := Lie.finiteCoordinates Y.C.G
  have hsum := c.sum_weightPart K ν
  have hcomm (x : rationalPoints J.L.G) (n : ℤ) :
      c.weightPart K ν n * Y.C.geometricAdjoint (rationalPoints.map J.l x) =
        Y.C.geometricAdjoint (rationalPoints.map J.l x) * c.weightPart K ν n :=
    c.weightPart_mul_adjoint_of_mem_centralizer K ν _ (J.map_mem_centralizer hL x) n
  have hunip (y : rationalPoints J.U) (n : ℤ) :
      c.weightPart K ν n * Y.C.geometricAdjoint (rationalPoints.map (J.u ≫ J.Q.p) y) *
        c.weightPart K ν n = c.weightPart K ν n :=
    c.weightPart_mul_adjoint_mul_of_mem_unipotent K ν _ (J.unipotent_mem hU y) n
  have preserve (d : ℚ) (s : Finset ℤ) (f : Module.End K (Additive (lieKernel Y.C.G K)))
      (hf : ∀ X, Y.C.splitBound v₀ d X → Y.C.splitBound v₀ d (f X))
      {X : Additive (lieKernel Y.C.G K)} (hX : Y.C.splitBound v₀ d X) :
      Y.C.splitBound v₀ d ((∑ n ∈ s, c.weightPart K ν n * f * c.weightPart K ν n) X) :=
    sum_mul_mul_apply_mem (Y.C.splitBound v₀ d) (Y.C.splitBound_zero v₀ d)
      (fun _ _ => Y.C.splitBound_add) s (c.weightPart K ν)
      (fun n _ hx => J.splitBound_weightPart hL n hx) f hf hX
  have hA : ∀ d X, Y.C.splitBound v₀ d X →
      Y.C.splitBound v₀ d (Y.C.geometricAdjoint (rationalPoints.map J.l l) X) := by
    intro d X hX
    rw [← sum_mul_mul_right_eq _ _ hsum (hcomm l) (hunip b)]
    refine preserve d _ _ (fun x hx => ?_) hX
    rw [← map_mul]
    exact (hs d x).mpr hx
  have hA' : ∀ d X, Y.C.splitBound v₀ d X →
      Y.C.splitBound v₀ d (Y.C.geometricAdjoint (rationalPoints.map J.l l⁻¹) X) := by
    intro d X hX
    rw [← sum_mul_mul_left_eq _ _ hsum (hcomm l⁻¹) (hunip b⁻¹)]
    refine preserve d _ _ (fun x hx => ?_) hX
    rw [← map_mul]
    exact (hs' d x).mpr hx
  have hinv : Y.C.geometricAdjoint (rationalPoints.map J.l l⁻¹) *
      Y.C.geometricAdjoint (rationalPoints.map J.l l) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  refine ⟨?_, fun d X => ⟨fun h => ?_, hA d X⟩⟩
  · rwa [valuationHeight_mul, J.valuationHeight_unipotent, add_zero] at hv
  · have h' := hA' d (Y.C.geometricAdjoint (rationalPoints.map J.l l) X) h
    rwa [← Module.End.mul_apply, hinv, Module.End.one_apply] at h'

/-- The original Levi `M` is the Levi of a rational parabolic of `L`. -/
theorem exists_leviParabolic :
    ∃ (P' : GroupScheme (Spec (CommRingCat.of F))) (p' : P' ⟶ J.L.G) (m : Y.M.G ⟶ P'),
      IsParabolicSubgroup p' ∧ IsRationalLeviSubgroup m ∧ m ≫ p' = J.j := by
  let A₀ := Y.parabolics.chart 0
  obtain ⟨τ, -, hM⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical Y.C.redG A₀.parabolic A₀.levi
  rw [A₀.inclusion] at hM
  have : IsClosedImmersion J.l.hom.hom.left := J.restricts.closed
  have : Mono J.l.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion J.j.hom.hom.left := J.retains.closed
  have : Mono J.j.hom.hom := Over.mono_of_mono_left _
  have hτ : SubgroupFunctor.range τ ≤ SubgroupFunctor.range J.l := by
    refine (Dynamic.range_le_centralizer τ).trans ?_
    rw [← hM, ← J.inclusion]
    exact SubgroupFunctor.range_le_of_factor J.j rfl
  let τ' := Dynamic.restrictCocharacter J.l τ hτ
  have hτ' : τ' ≫ J.l = τ := Dynamic.restrictCocharacter_comp J.l τ hτ
  have hrep : (Dynamic.centralizer τ').IsRepresentedBy J.j := by
    refine ⟨inferInstance, ?_⟩
    apply SubgroupFunctor.ext
    intro X
    apply Subgroup.ext
    intro g
    rw [← Dynamic.mem_centralizer_comp_iff J.l τ' g, hτ', ← hM, SubgroupFunctor.mem_range,
      SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      rw [← J.inclusion]
      simp only [Grp.comp_hom_hom, Category.assoc]
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply (cancel_mono J.l.hom.hom).mp
      rw [← hy, ← J.inclusion]
      simp only [Grp.comp_hom_hom, Category.assoc]
  let E := fixedLeviParabolicModel J.L.redG τ' hrep
  exact ⟨E.P, E.p, E.l, E.parabolic, E.levi, E.comp⟩

/-- Every rational parabolic of `L` with Levi `M` has the Iwasawa covering for the
compact induced by the special compact of `G`. -/
theorem covering_of_leviParabolic {P' : GroupScheme (Spec (CommRingCat.of F))}
    (p' : P' ⟶ J.L.G) (m : Y.M.G ⟶ P') (hp : IsParabolicSubgroup p')
    (hm : IsRationalLeviSubgroup m) (hi : m ≫ p' = J.j) :
    Set.range (rationalPoints.map p') *
      (J.model.integralPoints : Set (rationalPoints J.L.G)) = Set.univ := by
  have hG := Y.C.redG
  have : IsAffineHom Y.C.G.X.hom := hG.isAffineHom
  have : IsSeparated Y.C.G.X.hom := hG.isSeparated
  obtain ⟨ν, hνP, hνZ⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical J.L.redG hp hm
  rw [hi] at hνZ
  obtain ⟨χ, -, hχL, hχU⟩ := J.exists_cocharacter
  have hjc : IsClosedSubgroup J.l := J.restricts.closed
  have : IsClosedImmersion J.l.hom.hom.left := hjc
  have : Mono J.l.hom.hom := Over.mono_of_mono_left _
  have hlrep : (Dynamic.centralizer χ).IsRepresentedBy J.l := ⟨inferInstance, hχL⟩
  obtain ⟨ψ, ⟨hψP, hψZ, -⟩, -⟩ :=
    Dynamic.exists_realization_with_nestedDecomposition Y.C.G hG χ J.L.G J.l hjc hlrep ν
  have : IsClosedImmersion Y.i.hom.hom.left := Y.levi.closed
  have hirep : (Dynamic.centralizer ψ).IsRepresentedBy Y.i := by
    refine ⟨Over.mono_of_mono_left _, ?_⟩
    rw [hψZ, ← hνZ]
    apply SubgroupFunctor.ext
    intro X
    apply Subgroup.ext
    intro g
    rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_map]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ J.j.hom.hom, SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩, ?_⟩
      rw [← J.inclusion]
      simp only [Grp.comp_hom_hom, Category.assoc]
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hz
      refine ⟨y, ?_⟩
      rw [← J.inclusion]
      simp only [Grp.comp_hom_hom, Category.assoc]
  let E := fixedLeviParabolicModel hG ψ hirep
  obtain ⟨a, ha⟩ := Y.parabolics.complete E.P E.p E.l E.parabolic E.levi E.comp
  have hpa : SubgroupFunctor.range (Y.parabolics.chart a).p = Dynamic.parabolic ψ :=
    ha.trans E.parabolic_rep.2
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨_, ⟨c, rfl⟩, g, hg, hcg⟩ :=
    Set.eq_univ_iff_forall.mp (Y.parabolics.chart a).covering (rationalPoints.map J.l x)
  have hc : rationalPoints.map (Y.parabolics.chart a).p c ∈
      (Dynamic.parabolic ψ).rationalPointSubgroup := by
    rw [← hpa]
    exact SubgroupFunctor.mem_range.mpr ⟨c, rfl⟩
  rw [hψP] at hc
  obtain ⟨y, hy, n, hn, hyn⟩ :=
    (Dynamic.mem_extendFromCentralizer_rationalPointSubgroup χ J.l hlrep _ _).mp hc
  rw [← hνP] at hy
  obtain ⟨y', rfl⟩ := SubgroupFunctor.mem_range.mp hy
  rw [← hχU] at hn
  obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp hn
  have hyn' : rationalPoints.map J.l (rationalPoints.map p' y') * J.unipotent b =
      rationalPoints.map (Y.parabolics.chart a).p c := hyn
  set z := (rationalPoints.map p' y')⁻¹ * x with hz
  obtain ⟨b', hb'⟩ := J.unipotent_mul_levi z b⁻¹
  have hgz : g = rationalPoints.map J.l z * J.unipotent b' := by
    rw [← hb', hz, map_mul, map_inv, map_inv, ← mul_assoc, ← mul_inv_rev, hyn', ← hcg,
      inv_mul_cancel_left]
  have hl := J.levi_mem_of_mul_mem z b' (by rw [← hgz]; exact hg)
  refine ⟨rationalPoints.map p' y', ⟨y', rfl⟩, z, ?_, ?_⟩
  · change z ∈ J.model.integralPoints
    rw [J.compact]
    exact hl
  · change rationalPoints.map p' y' * ((rationalPoints.map p' y')⁻¹ * x) = x
    exact mul_inv_cancel_left _ _

/-- The complete list of rational parabolics of `L` with Levi `M`, with the Iwasawa
coverings for the inherited compact. -/
theorem leviParabolics : Nonempty (LocalParabolics J.model J.j) := by
  have : IsAffineHom J.L.G.X.hom := J.L.redG.isAffineHom
  obtain ⟨P', p', m, hp, hm, hi⟩ := J.exists_leviParabolic
  exact (localVertices.{u, 0} J.L.G Y.M.G J.model J.j J.L.redG ⟨P', p', m, hp, hm, hi⟩
    (fun _ p m hp hm hi => J.covering_of_leviParabolic p m hp hm hi)).1

end Inherited.Parabolic

/-- `LeviParabolicsStatement` holds. -/
theorem leviParabolics : LeviParabolicsStatement.{i,x,y,r,u,w} := by
  unfold LeviParabolicsStatement
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ N _ _ _ _ Y J
  exact J.leviParabolics

end Langlands.Endoscopy.Weighted.Facet
