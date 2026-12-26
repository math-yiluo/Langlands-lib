import Langlands.Endoscopy.Weighted.FacetAdjointLattice
import Langlands.Endoscopy.Weighted.FacetChamberDictionary
import Langlands.Endoscopy.Weighted.LocalRadicalCharacter
import Langlands.GroupScheme.Dynamic.NormalizedLimits

/-! # The radical determinant of a chamber parabolic and the sign of chamber heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

namespace Inherited

variable (Y : Inherited t S W v₀ e P) (a : Fin (Y.parabolics.n + 1))

/-- A cocharacter of `G` in the apartment of the chart, whose dynamic parabolic is the `a`-th
rational parabolic with Levi `M` and whose dynamic centralizer is `M`. -/
def chamberCocharacter : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G :=
  (Y.levi.exists_cocharacter (Y.parabolics.chart a)).choose

theorem chamberCocharacter_inApartment :
    Y.C.InApartment (Y.chamberCocharacter a) (Y.levi.pairing (Y.parabolics.chart a)) :=
  (Y.levi.exists_cocharacter (Y.parabolics.chart a)).choose_spec.1

theorem parabolic_chamberCocharacter :
    (Dynamic.parabolic (Y.chamberCocharacter a)).IsRepresentedBy (Y.parabolics.chart a).p :=
  (Y.levi.exists_cocharacter (Y.parabolics.chart a)).choose_spec.2.1

theorem centralizer_chamberCocharacter :
    Dynamic.centralizer (Y.chamberCocharacter a) = SubgroupFunctor.range Y.i :=
  (Y.levi.exists_cocharacter (Y.parabolics.chart a)).choose_spec.2.2

theorem isRepresentedBy_centralizer :
    (Dynamic.centralizer (Y.chamberCocharacter a)).IsRepresentedBy Y.i := by
  have : IsClosedImmersion Y.i.hom.hom.left := Y.levi.closed
  exact ⟨Over.mono_of_mono_left _, (Y.centralizer_chamberCocharacter a).symm⟩

/-- The rational points of the unipotent radical of the `a`-th rational parabolic. -/
abbrev radical : Subgroup (rationalPoints Y.C.G) :=
  (Dynamic.unipotent (Y.chamberCocharacter a)).rationalPoints

/-- The chamber cocharacter of `b` factors through the `a`-th rational parabolic. -/
theorem exists_factor (b : Fin (Y.parabolics.n + 1)) :
    ∃ τ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ (Y.parabolics.chart a).P,
      τ ≫ (Y.parabolics.chart a).p = Y.chamberCocharacter b := by
  have hf : SubgroupFunctor.range (Y.chamberCocharacter b) ≤
      Dynamic.parabolic (Y.chamberCocharacter a) := by
    refine (Dynamic.range_le_centralizer _).trans ?_
    rw [Y.centralizer_chamberCocharacter b, ← Y.centralizer_chamberCocharacter a]
    exact Dynamic.centralizer_le_parabolic _
  exact ⟨_, (Y.parabolic_chamberCocharacter a).liftOfLE_comp _ hf⟩

/-- **Levi decomposition of the Iwasawa factorization.** Every rational point is
`m · n · k` with `m` in the Levi `M`, `n` in the radical of the `a`-th rational parabolic and
`k` integral. -/
theorem chart_factor (g : rationalPoints Y.C.G) :
    ∃ m : rationalPoints Y.M.G, ∃ n ∈ Y.radical a, ∃ k ∈ Y.base.model.integralPoints,
      g = rationalPoints.map Y.i m * n * k := by
  obtain ⟨_, ⟨p, rfl⟩, k, hk, rfl⟩ :=
    Set.eq_univ_iff_forall.mp (Y.parabolics.chart a).covering g
  have hp : rationalPoints.map (Y.parabolics.chart a).p p ∈
      (Dynamic.parabolic (Y.chamberCocharacter a)).rationalPoints := by
    rw [← (Y.parabolic_chamberCocharacter a).2]
    exact ⟨p, rfl⟩
  obtain ⟨z, hz, n, hn, he⟩ := Dynamic.exists_centralizer_mul_unipotent _ hp
  have hm : z ∈ (rationalPoints.map Y.i).range := by
    change z ∈ (SubgroupFunctor.range Y.i).rationalPoints
    rw [← Y.centralizer_chamberCocharacter a]
    exact hz
  obtain ⟨m, rfl⟩ := hm
  exact ⟨m, n, hn, k, hk, congrArg (· * k) he.symm⟩

/-- Left multiplication by the radical does not change the height of the parabolic. -/
theorem height_radical_mul {n : rationalPoints Y.C.G} (hn : n ∈ Y.radical a)
    (g : rationalPoints Y.C.G) :
    (Y.parabolics.chart a).height (n * g) = (Y.parabolics.chart a).height g := by
  obtain ⟨τ, hτ⟩ := Y.exists_factor a a
  refine (Y.parabolics.chart a).height_unipotent_mul τ (hτ.symm ▸ hn) ?_ g
  change n ∈ (SubgroupFunctor.range (Y.parabolics.chart a).p).rationalPoints
  rw [(Y.parabolic_chamberCocharacter a).2]
  exact Dynamic.unipotent_le_parabolic _ _ hn

theorem height_radical {n : rationalPoints Y.C.G} (hn : n ∈ Y.radical a) :
    (Y.parabolics.chart a).height n = 0 := by
  simpa only [mul_one, LocalParabolic.height_one] using Y.height_radical_mul a hn 1

/-- The common Levi part cancels in the difference of two chamber heights. -/
theorem exists_height_sub (b : Fin (Y.parabolics.n + 1)) (g : rationalPoints Y.C.G) :
    ∃ n ∈ Y.radical b, (Y.parabolics.chart a).height g - (Y.parabolics.chart b).height g =
      (Y.parabolics.chart a).height n := by
  obtain ⟨m, n, hn, k, hk, rfl⟩ := Y.chart_factor b g
  refine ⟨n, hn, ?_⟩
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk,
    LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, LocalParabolic.height_mul,
    LocalParabolic.height_mul, Y.height_radical b hn, add_zero, add_sub_cancel_left]

/-- A representative of the unipotent radical of the `a`-th rational parabolic. -/
structure RadicalModel where
  U : GroupScheme (Spec (CommRingCat.of F))
  iU : U ⟶ Y.C.G
  [aff : IsAffineHom U.X.hom]
  [ft : LocallyOfFiniteType U.X.hom]
  rep : (Dynamic.unipotent (Y.chamberCocharacter a)).IsRepresentedBy iU

attribute [instance] RadicalModel.aff RadicalModel.ft

theorem nonempty_radicalModel : Nonempty (Y.RadicalModel a) := by
  obtain ⟨U, iU, hc, hf, hr⟩ := (dynamicBaseRepresentability _ Y.C.G
    (Y.chamberCocharacter a)).2.1
  have ha : IsAffineHom U.X.hom := by
    rw [← Over.w iU.hom.hom]
    infer_instance
  exact ⟨⟨U, iU, hr⟩⟩

namespace RadicalModel

variable {Y a} (Z : Y.RadicalModel a)

/-- The character of `M` on the top exterior power of the Lie algebra of the radical. -/
def det : rationalCharacters Y.M.G :=
  (Dynamic.centralizerAdjointAction (Y.isRepresentedBy_centralizer a) Z.rep).determinantCharacter
    (Lie.finiteCoordinates Z.U)

/-- **Sign of the radical determinant.** On the radical of every other chamber parabolic, the
height of the `a`-th parabolic evaluated at its radical determinant is nonpositive. -/
theorem height_nonpos (b : Fin (Y.parabolics.n + 1)) {n : rationalPoints Y.C.G}
    (hn : n ∈ Y.radical b) : (Y.parabolics.chart a).height n Z.det ≤ 0 := by
  let Q := Y.parabolics.chart a
  have hp := Y.parabolic_chamberCocharacter a
  let : IsAffineHom Q.P.X.hom := Q.parabolic.isClosedSubgroup.isAffineHom
  let : IsAffine Q.P.X.left := isAffine_of_isAffineHom Q.P.X.hom
  obtain ⟨τ, hτ⟩ := Y.exists_factor a b
  obtain ⟨m, u, hu, k, hk, rfl⟩ := Y.chart_factor a n
  let z := rationalPoints.map Y.i m
  have hz : z ∈ (Dynamic.parabolic (Y.chamberCocharacter a)).rationalPoints := by
    apply Dynamic.centralizer_le_parabolic
    rw [Y.centralizer_chamberCocharacter a]
    exact ⟨m, rfl⟩
  have hu' : z * u * z⁻¹ ∈ Y.radical a := Dynamic.conj_mem_unipotent _ hz hu
  have hpos := Y.adjointIntegralPosition (ν := Y.chamberCocharacter b)
    (Y.centralizer_chamberCocharacter b).symm
  have ha : LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval Z.det m : F) ≤ 1 :=
    Dynamic.iwasawaDeterminantSign hp (Y.isRepresentedBy_centralizer a) Z.rep
      (Lie.finiteCoordinates Z.U) τ hτ Y.base.model.integralPoints hpos _ hn
      _ hu' m k hk (by change z * u * k = z * u * z⁻¹ * z * k; rw [inv_mul_cancel_right])
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, LocalParabolic.height_mul,
    Y.height_radical a hu, add_zero]
  have hl : 0 < Real.log (LocalField.residueCardinality F : ℝ) :=
    Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  apply nonpos_of_mul_nonpos_right _ hl
  rw [← ((localHeightWeight.{0,0,0,u} Y.M.G).1 m Z.det).2, ← Real.exp_le_one_iff,
    exp_localHeight]
  exact ha

/-- Evaluation of the central flat of `S` at the radical determinant, through the restriction
of rational characters of `M` to the chart torus. -/
def form : t.inside e S →ₗ[ℝ] ℝ where
  toFun x := e x.val.val (ratMap D.X (LeviHeight.restrict Y.M.p Y.M.L Z.det))
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- The form at the coordinates of a height is the height at the determinant. -/
theorem form_coord (H : rationalCharacters Y.M.G →+ ℝ) : Z.form (Y.coord H) = H Z.det := by
  have h := DFunLike.congr_fun
    ((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).apply_symm_apply H) Z.det
  exact h

/-- **Sign of the chamber heights at the radical determinant.** For every point `g`, the form
of the `a`-th radical determinant is nonpositive at the difference of the coordinates of the
heights of the `a`-th and the `b`-th rational parabolics. -/
theorem form_height_sub_nonpos (b : Fin (Y.parabolics.n + 1)) (g : rationalPoints Y.C.G) :
    Z.form (Y.coord ((Y.parabolics.chart a).height g) -
      Y.coord ((Y.parabolics.chart b).height g)) ≤ 0 := by
  obtain ⟨n, hn, hd⟩ := Y.exists_height_sub a b g
  rw [← map_sub, hd, Z.form_coord]
  exact Z.height_nonpos b hn

end RadicalModel

end Inherited

end Langlands.Endoscopy.Weighted.Facet
