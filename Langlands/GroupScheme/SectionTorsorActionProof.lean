import Langlands.GroupScheme.SectionTorsorAction
import Langlands.GroupScheme.SectionExtensionEquivarianceProof
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # Evaluating the comparison at the equivariant map of a torsor -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
  (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
  (c : T ⟶ C) {V W : Over T.left}
  (x : (Over.map T.hom).obj V ⟶ Z) (hx : x ≫ χ = basePoint V ≫ c)

private def inputMap (hx : x ≫ χ = basePoint V ≫ c) :
    (Over.map χ.left).obj (Over.mk x.left) ⟶ (Over.map c.left).obj V :=
  Over.homMk (𝟙 V.left) ((Category.id_comp _).trans (congrArg (fun a => a.left) hx.symm))

private def outputMap : (Over.map T.hom).obj V ⟶ (Over.map Z.hom).obj (Over.mk x.left) :=
  Over.homMk (𝟙 V.left) ((Category.id_comp _).trans x.w)

private def inputPoint (hx : x ≫ χ = basePoint V ≫ c)
    (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    Over.mk x.left ⟶ ((baseChange χ.left).obj (fibreGroup b ε)).X :=
  (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).symm
    (inputMap χ c x hx ≫ baseChangePointsEquiv c.left (fibreGroup b ε) V h)

private theorem operator_formula (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    sectionOperator b χ ε f c x hx h =
      (baseChangePointsEquiv T.hom G V).symm (outputMap x ≫
        baseChangePointsEquiv Z.hom G (Over.mk x.left)
          (inputPoint b χ ε c x hx h ≫ (f ≫ stabilizerHom b).hom.hom)) := by
  unfold sectionOperator
  congr 1
  apply Over.OverMorphism.ext
  have hp := (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).apply_symm_apply
    (inputMap χ c x hx ≫ baseChangePointsEquiv c.left (fibreGroup b ε) V h)
  have h₁ : (inputPoint b χ ε c x hx h).left ≫ pullback.fst (fibreGroup b ε).X.hom χ.left =
      (baseChangePointsEquiv c.left (fibreGroup b ε) V h).left := by
    exact (congrArg (fun a => a.left) hp).trans (Category.id_comp _)
  have h₂ : (inputPoint b χ ε c x hx h).left ≫ pullback.snd (fibreGroup b ε).X.hom χ.left =
      x.left := Over.w _
  rw [Grp.comp_hom_hom, Over.comp_left, baseChangePointsEquiv_left Z.hom, stabilizerHom_hom]
  simp only [outputMap, Over.homMk_left, Over.comp_left, Category.assoc,
    stabIncl_left_fst, sectionValue, stabilizerValue]
  erw [Category.id_comp]
  apply congrArg (· ≫ f.hom.hom.left ≫ (stabGroup b).left)
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans h₁.symm
  · exact (pullback.lift_snd _ _ _).trans h₂.symm

theorem sectionOperator_one : sectionOperator b χ ε f c x hx 1 = 1 := by
  simp only [operator_formula, inputPoint, map_one, MonObj.comp_one, MonObj.one_comp]

theorem sectionOperator_mul (h k : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    sectionOperator b χ ε f c x hx (h * k) =
      sectionOperator b χ ε f c x hx h * sectionOperator b χ ε f c x hx k := by
  simp only [operator_formula, inputPoint, map_mul, MonObj.comp_mul, MonObj.mul_comp]

theorem sectionOperator_fixed (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    b.act (baseChangePointsEquiv T.hom G V (sectionOperator b χ ε f c x hx h)) x = x := by
  let y := inputPoint b χ ε c x hx h ≫ f.hom.hom
  have he : b.act (baseChangePointsEquiv Z.hom G (Over.mk x.left) (y ≫ (stabIncl b)))
      (basePoint (Over.mk x.left)) = basePoint (Over.mk x.left) :=
    (mem_stabilizerFunctor_iff b _ _).mpr ⟨y, rfl⟩
  have ho : outputMap x ≫ basePoint (Over.mk x.left) = x :=
    Over.OverMorphism.ext (Category.id_comp _)
  rw [operator_formula, MulEquiv.apply_symm_apply, Grp.comp_hom_hom, ← Category.assoc,
    stabilizerHom_hom]
  simpa only [b.naturality, ho] using congrArg (outputMap x ≫ ·) he

theorem sectionOperator_naturality (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
    (a : W ⟶ V) (x' : (Over.map T.hom).obj W ⟶ Z)
    (hx' : x' ≫ χ = basePoint W ≫ c) (he : (Over.map T.hom).map a ≫ x = x') :
    a ≫ sectionOperator b χ ε f c x hx h = sectionOperator b χ ε f c x' hx' (a ≫ h) := by
  apply (baseChangePointsEquiv T.hom G W).injective
  rw [baseChangePointsEquiv_naturality, sectionOperator, sectionOperator,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  apply sectionValue_naturality _ _ _ _ _ _ _ he
  rw [baseChangePointsEquiv_naturality]
  rfl

theorem sectionOperator_conjugation (hf : IsEquivariantExtension b χ ε f)
    (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
    (g : V ⟶ ((baseChange T.hom).obj G).X)
    (x' : (Over.map T.hom).obj V ⟶ Z) (hx' : x' ≫ χ = basePoint V ≫ c)
    (he : x' = b.act (baseChangePointsEquiv T.hom G V g) x) :
    sectionOperator b χ ε f c x' hx' h = g * sectionOperator b χ ε f c x hx h * g⁻¹ := by
  subst x'
  apply (baseChangePointsEquiv T.hom G V).injective
  rw [sectionOperator, sectionOperator, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact hf _ _ _ _ _

namespace TorsorOperator

variable {b χ ε c} {P : FppfTorsor ((baseChange T.hom).obj G)}
  {φ : (Over.map T.hom).obj P.X ⟶ Z} (hφ : IsOrbitObject b χ (𝟙 Z) c P φ)

private abbrev value (φ : (Over.map T.hom).obj P.X ⟶ Z) (t : V ⟶ P.X) :=
  (Over.map T.hom).map t ≫ φ

include hφ in
private theorem parameter (t : V ⟶ P.X) : value φ t ≫ χ = basePoint V ≫ c := by
  have h := hφ.1
  rw [Category.id_comp] at h
  rw [value, Category.assoc, h, ← Category.assoc, map_basePoint]

include hφ in
private theorem value_smul (g : V ⟶ ((baseChange T.hom).obj G).X) (t : V ⟶ P.X) :
    value φ (g • t) = b.act (baseChangePointsEquiv T.hom G V g) (value φ t) := by
  simpa only [Category.comp_id] using hφ.2 g t

variable (ε : C ⟶ Z) (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)

private def operate (hφ : IsOrbitObject b χ (𝟙 Z) c P φ)
    (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) (t : V ⟶ P.X) : V ⟶ P.X :=
  sectionOperator b χ ε f c (value φ t) (parameter hφ t) h • t

private theorem fixed (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) (t : V ⟶ P.X) :
    value φ (operate ε f hφ h t) = value φ t := by
  rw [operate, value_smul hφ, sectionOperator_fixed]

private theorem commute (hf : IsEquivariantExtension b χ ε f)
    (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
    (g : V ⟶ ((baseChange T.hom).obj G).X) (t : V ⟶ P.X) :
    operate ε f hφ h (g • t) = g • operate ε f hφ h t := by
  unfold operate
  rw [sectionOperator_conjugation b χ ε f c _ (parameter hφ t) hf h g _ _ (value_smul hφ g t),
    mul_smul, mul_smul, inv_smul_smul]

private theorem natural (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) (t : V ⟶ P.X)
    (a : W ⟶ V) :
    a ≫ operate ε f hφ h t = operate ε f hφ (a ≫ h) (a ≫ t) := by
  rw [operate, operate, ModObj.comp_smul]
  exact congrArg (· • (a ≫ t)) (sectionOperator_naturality b χ ε f c _ _ h a _ _
    (by rw [value, value, Functor.map_comp, Category.assoc]))

private theorem multiply (h k : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) (t : V ⟶ P.X) :
    operate ε f hφ (h * k) t = operate ε f hφ h (operate ε f hφ k t) := by
  have hop : sectionOperator b χ ε f c (value φ (operate ε f hφ k t))
      (parameter hφ _) h = sectionOperator b χ ε f c (value φ t) (parameter hφ _) h := by
    congr 1
    exact fixed hφ ε f k t
  unfold operate at hop ⊢
  rw [hop, sectionOperator_mul, mul_smul]

private def actionMap (hφ : IsOrbitObject b χ (𝟙 Z) c P φ) :
    ((baseChange c.left).obj (fibreGroup b ε)).X ⊗ P.X ⟶ P.X :=
  operate ε f hφ (fst _ _) (snd _ _)

private theorem lift_actionMap (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
    (t : V ⟶ P.X) : lift h t ≫ actionMap ε f hφ = operate ε f hφ h t := by
  rw [actionMap, natural, lift_fst, lift_snd]

@[instance_reducible] private def action (hφ : IsOrbitObject b χ (𝟙 Z) c P φ) :
    SchemeAction ((baseChange c.left).obj (fibreGroup b ε)) P.X :=
  schemeActionOfPointLaws (actionMap ε f hφ)
    (by
      intro V t
      rw [lift_actionMap, operate, sectionOperator_one, one_smul])
    (by
      intro V h k t
      rw [lift_actionMap, lift_actionMap, lift_actionMap, multiply])

end TorsorOperator

open TorsorOperator in
theorem sectionTorsorAction : SectionTorsorActionStatement.{u} := by
  intro S G Z C T b χ ε f hf c P φ hφ
  refine ⟨action ε f hφ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro V h t _
    exact lift_actionMap hφ ε f h t
  · intro V h g t
    change lift h (g • t) ≫ actionMap ε f hφ = g • (lift h t ≫ actionMap ε f hφ)
    rw [lift_actionMap, lift_actionMap, commute hφ ε f hf]
  · intro V h t
    change value φ (lift h t ≫ actionMap ε f hφ) = value φ t
    rw [lift_actionMap, fixed]
  · intro d hd
    apply ModObj.ext
    have h := hd.1 (fst _ _) (snd _ _) (parameter hφ _)
    rw [SchemeAction.act, lift_fst_snd, Category.id_comp] at h
    exact h

end Langlands.GroupScheme.ActionStabilizer
