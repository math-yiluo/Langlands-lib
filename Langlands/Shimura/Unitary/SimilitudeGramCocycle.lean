import Langlands.GroupScheme.CocycleBaseChangeTriviality
import Langlands.GroupScheme.CocycleCohomology
import Langlands.Shimura.Unitary.SimilitudeGramAction

/-! # Cocycles of split Gram forms -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {k A : Type} [Field k] [Ring A] [Algebra k A] {d : ℕ}
  {b : Module.Basis (Fin d) k A} {σ : AlgebraInvolution k A}

local notation "S" => Spec (CommRingCat.of k)
local notation "B" => 𝟙_ (Over S)
local notation "V" => (FiniteAlgebraUnits.groupScheme b).X
local notation "G" => groupScheme b σ
local notation "H" => (gramActingGroup b).X
local notation "j" => (show (G).X ⟶ H from (gramStabilizer b σ).hom.hom)
local notation "act" => (gramAction b σ).act

private instance stabilizer_isMonHom : IsMonHom (j) :=
  (gramStabilizer b σ).hom.isMonHom_hom

private theorem inv_act {T : Over S} {g : T ⟶ H} {m n : T ⟶ V}
    (h : act g m = n) : act g⁻¹ n = m := by
  rw [← h, ← PointwiseSchemeAction.act_mul_left, inv_mul_cancel,
    PointwiseSchemeAction.act_one_left]

/-- A point of the acting group carrying a Gram unit to the identity
after restriction to a given cover. -/
structure GramSplitting (basis : Module.Basis (Fin d) k A) (τ : AlgebraInvolution k A)
    (m : B ⟶ (FiniteAlgebraUnits.groupScheme basis).X) (U : Over S) where
  point : U ⟶ (gramActingGroup basis).X
  trivializes : (gramAction basis τ).act point (toUnit U ≫ m) = 1

namespace GramSplitting

variable {U T : Over (Spec (CommRingCat.of k))}
  {m n : (𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ (FiniteAlgebraUnits.groupScheme b).X}

theorem restrict_act (x : GramSplitting b σ m U) (t : T ⟶ U) :
    act (t ≫ x.point) (toUnit T ≫ m) = 1 := by
  simpa only [PointwiseSchemeAction.naturality, comp_toUnit_assoc, MonObj.comp_one] using
    congrArg (fun y => t ≫ y) x.trivializes

private theorem coboundary_factors (x : GramSplitting b σ m U) (a c : T ⟶ U) :
    ∃ f : T ⟶ (G).X, f ≫ j = (a ≫ x.point) * (c ≫ x.point)⁻¹ := by
  apply (gramStabilizer_exists_iff b σ _).mpr
  rw [PointwiseSchemeAction.act_mul_left, inv_act (x.restrict_act c), x.restrict_act a]

/-- The change between two splittings over a pair of cover points is a
similitude. These differences define the Čech cocycle of the splitting. -/
def cocycle (x : GramSplitting b σ m U) : Cocycle G U :=
  (Cocycle.coboundary x.point).lift (gramStabilizer b σ) x.coboundary_factors

theorem cocycle_points (x : GramSplitting b σ m U) (a c : T ⟶ U) :
    x.cocycle.toFun a c ≫ j = (a ≫ x.point) * (c ≫ x.point)⁻¹ :=
  Cocycle.lift_toFun (Cocycle.coboundary x.point) (gramStabilizer b σ)
    x.coboundary_factors a c

/-- A Gram splitting restricts to any refinement. -/
def refine (x : GramSplitting b σ m U) (r : T ⟶ U) : GramSplitting b σ m T :=
  ⟨r ≫ x.point, x.restrict_act r⟩

theorem cocycle_refine (x : GramSplitting b σ m U) (r : T ⟶ U) :
    (x.cocycle.refine r).Cohomologous (x.refine r).cocycle := by
  refine ⟨1, fun a c => ?_⟩
  simp only [Cocycle.twist, MonObj.comp_one, inv_one, one_mul, mul_one]
  apply (cancel_mono j).mp
  rw [Cocycle.refine_toFun, cocycle_points, cocycle_points]
  simp only [refine, Category.assoc]

private theorem rational_act_restrict (g : B ⟶ H) (h : act g m = n) (T : Over S) :
    act (toUnit T ≫ g) (toUnit T ≫ m) = toUnit T ≫ n := by
  rw [← PointwiseSchemeAction.naturality, h]

/-- Rational Gram congruence up to a scalar gives a cochain comparing the
two cocycles on the chosen common splitting cover. -/
theorem cohomologous_of_rational_transform (x : GramSplitting b σ m U)
    (y : GramSplitting b σ n U) (q : B ⟶ H) (hq : act q m = n) :
    x.cocycle.Cohomologous y.cocycle := by
  let g := x.point * (toUnit U ≫ q)⁻¹ * y.point⁻¹
  have hg : act g 1 = 1 := by
    dsimp only [g]
    rw [PointwiseSchemeAction.act_mul_left,
      inv_act y.trivializes, PointwiseSchemeAction.act_mul_left,
      inv_act (rational_act_restrict q hq U), x.trivializes]
  obtain ⟨f, hf⟩ := (gramStabilizer_exists_iff b σ g).mpr hg
  have hf' {Z : Over S} (a : Z ⟶ U) :
      (a ≫ f) ≫ j = (a ≫ x.point) * (toUnit Z ≫ q)⁻¹ * (a ≫ y.point)⁻¹ := by
    rw [Category.assoc, hf]
    simp only [g, MonObj.comp_mul, GrpObj.comp_inv, comp_toUnit_assoc]
  refine ⟨f, fun a c => (cancel_mono j).mp ?_⟩
  rw [y.cocycle_points]
  change _ = ((a ≫ f)⁻¹ * x.cocycle.toFun a c * (c ≫ f)) ≫ j
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, x.cocycle_points, hf', hf']
  group

/-- Over an effective epimorphic cover, cohomology of the cocycles
implies rational Gram congruence up to a scalar. -/
theorem exists_rational_transform_of_cohomologous [EffectiveEpi U.hom]
    (x : GramSplitting b σ m U) (y : GramSplitting b σ n U)
    (h : x.cocycle.Cohomologous y.cocycle) :
    ∃ q : B ⟶ H, act q m = n := by
  obtain ⟨f, hf⟩ := h
  let F : U ⟶ H := f ≫ j
  let q := (F * y.point)⁻¹ * x.point
  have hq : ∀ {Z : Over S} (a c : Z ⟶ U), a ≫ q = c ≫ q := by
    intro Z a c
    have e := congrArg (fun r => r ≫ j) (hf a c)
    change (y.cocycle.toFun a c ≫ j) =
      ((a ≫ f)⁻¹ * x.cocycle.toFun a c * (c ≫ f)) ≫ j at e
    rw [y.cocycle_points, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      x.cocycle_points, Category.assoc, Category.assoc] at e
    change (a ≫ y.point) * (c ≫ y.point)⁻¹ =
      (a ≫ F)⁻¹ * ((a ≫ x.point) * (c ≫ x.point)⁻¹) * (c ≫ F) at e
    simp only [q, MonObj.comp_mul, GrpObj.comp_inv]
    calc
      ((a ≫ F) * (a ≫ y.point))⁻¹ * (a ≫ x.point) =
          (a ≫ y.point)⁻¹ * ((a ≫ F)⁻¹ *
            ((a ≫ x.point) * (c ≫ x.point)⁻¹) * (c ≫ F)) *
              (c ≫ F)⁻¹ * (c ≫ x.point) := by group
      _ = ((c ≫ F) * (c ≫ y.point))⁻¹ * (c ≫ x.point) := by rw [← e]; group
  obtain ⟨q₀, hq₀, hbase⟩ := exists_section_of_forall_eq q hq
  let qB : B ⟶ H := Over.homMk q₀ hbase
  have hqB : toUnit U ≫ qB = q := Over.OverMorphism.ext hq₀
  have he : toUnit U ≫ act qB m = toUnit U ≫ n := by
    rw [PointwiseSchemeAction.naturality, hqB]
    have hF : act F 1 = 1 := (gramStabilizer_exists_iff b σ F).mp ⟨f, rfl⟩
    dsimp only [q]
    rw [PointwiseSchemeAction.act_mul_left, x.trivializes,
      mul_inv_rev, PointwiseSchemeAction.act_mul_left, inv_act hF, inv_act y.trivializes]
  refine ⟨qB, Over.OverMorphism.ext ((cancel_epi U.hom).mp ?_)⟩
  exact congrArg (fun r => r.left) he

/-- A splitting over a new base trivializes the cocycle on the full
pullback of the original cover to that base. -/
theorem isTrivial_baseChangePullback (x : GramSplitting b σ m U) {S' : Scheme}
    (c : S' ⟶ S) (y : GramSplitting b σ m (Over.mk c)) :
    (x.cocycle.baseChangePullback c).IsTrivial := by
  let U' := (Over.pullback c).obj U
  let r : (Over.map c).obj U' ⟶ U := (Over.mapPullbackAdj c).counit.app U
  let t : (Over.map c).obj U' ⟶ Over.mk c := Over.homMk U'.hom
  let g := (r ≫ x.point) * (t ≫ y.point)⁻¹
  have hg : act g 1 = 1 := by
    dsimp only [g]
    rw [PointwiseSchemeAction.act_mul_left,
      inv_act (y.restrict_act t), x.restrict_act r]
  obtain ⟨f, hf⟩ := (gramStabilizer_exists_iff b σ g).mpr hg
  refine ⟨(baseChangePointsEquiv c G U').symm f, fun {Z} a z => ?_⟩
  apply (baseChangePointsEquiv c G Z).injective
  simp only [Cocycle.baseChangePullback, Cocycle.baseChange_toFun, _root_.map_mul, map_inv,
    baseChangePointsEquiv_naturality]
  have he : baseChangePointsEquiv c G ((Over.pullback c).obj U)
      ((baseChangePointsEquiv c G U').symm f) = f := MulEquiv.apply_symm_apply _ _
  rw [he]
  apply (cancel_mono j).mp
  simp only [x.cocycle_points, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hf]
  have ht : (Over.map c).map a ≫ t = (Over.map c).map z ≫ t :=
    Over.OverMorphism.ext ((Over.w a).trans (Over.w z).symm)
  simp only [g, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, ht]
  group
  rfl

end GramSplitting

end Langlands.Shimura.AlgebraInvolution.SchemeModel
