import Langlands.AlgebraicGeometry.Modules.PullbackFrameEvaluation
import Langlands.GroupScheme.Torus.DiagonalizableBaseChange
import Langlands.GroupScheme.Torus.DiagonalizableCharacterProof
import Langlands.GroupScheme.Torus.GeometricallyIntegral
import Langlands.Algebra.IntLatticeAlgebra
import Langlands.AlgebraicGeometry.Picard.AffineLineBundlePicard
import Langlands.AlgebraicGeometry.Picard.VerticalLineBundleClasses
import Langlands.AlgebraicGeometry.SmoothAlgClosedFactorialStalksProof

/-! # Units and line bundles on affine charts of a torus product -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.AlgebraicGeometry.Picard

namespace Langlands.GroupScheme.ToricLineBundleChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] (I : Type u) [Finite I] {R : CommRingCat.{u}}

private abbrev torus (k : Type u) [Field k] (I : Type u) :
    GroupScheme (Spec (CommRingCat.of k)) :=
  (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp

/-- The diagonalizable torus product over an affine parameter scheme. -/
abbrev chart (I : Type u) (p : Spec R ⟶ Spec (CommRingCat.of k)) : Scheme.{u} :=
  pullback (torus k I).X.hom p

variable (p : Spec R ⟶ Spec (CommRingCat.of k))

/-- The coordinate spectrum of the torus product over the parameter ring. -/
def chartIso : chart I p ≅ Spec (CommRingCat.of (AddMonoidAlgebra R (I → ℤ))) :=
  (Over.forget _).mapIso ((Grp.forget _).mapIso (Diagonalizable.baseChangeIso p (I → ℤ)))

variable {V : Scheme.{u}} (v : V ⟶ Spec (CommRingCat.of k))

/-- The point with given torus and parameter coordinates. -/
abbrev pair (a : Over.mk v ⟶ (torus k I).X) (b : V ⟶ Spec R) (hb : b ≫ p = v) : V ⟶ chart I p :=
  pullback.lift a.left b (a.w.trans hb.symm)

private lemma eval_unit (c : (Γ(chart I p, ⊤))ˣ) [IsDomain R] :
    ∃ (m : I → ℤ) (d : Rˣ),
      ∀ (a : Over.mk v ⟶ (torus k I).X) (b : V ⟶ Spec R) (hb : b ≫ p = v),
        Units.map (pair I p v a b hb).appTop.hom.toMonoidHom c =
          Units.map (b.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom).toMonoidHom d *
            (show (Γ(V, ⊤))ˣ from Diagonalizable.characterPointsEquiv
              (CommRingCat.of k) (I → ℤ) (Over.mk v) a (.ofAdd m)) := by
  let E := chartIso I p
  let C := (DiagonalizableCharacter.sectionsIso R (I → ℤ)).hom.hom
  let dunit := Units.map C.toRingHom.toMonoidHom
    (Units.map E.inv.appTop.hom.toMonoidHom c)
  obtain ⟨m, d, hd⟩ := IntLatticeAlgebra.exists_eq_single_of_isUnit (R := R) I dunit.isUnit
  refine ⟨m, d, fun a b hb => ?_⟩
  let U := Over.mk b
  let pt : U ⟶ ((baseChange p).obj (torus k I)).X :=
    Over.homMk (pair I p v a b hb) (pullback.lift_snd _ _ _)
  let e := Diagonalizable.baseChangeIso p (I → ℤ)
  let pt' := pt ≫ e.hom.hom.hom
  let χ := Diagonalizable.characterPointsEquiv R (I → ℤ) U pt'
  have hχ : χ = Diagonalizable.characterPointsEquiv (CommRingCat.of k) (I → ℤ)
      (Over.mk v) a := by
    change Diagonalizable.characterPointsEquiv R (I → ℤ) U (pt ≫ e.hom.hom.hom) = _
    rw [Diagonalizable.characterPointsEquiv_baseChangeIso_hom]
    change Diagonalizable.characterPointsEquiv _ _ ((Over.map p).obj U)
      (GroupScheme.baseChangePointsEquiv p (torus k I) U pt) = _
    subst v
    congr 1
    apply Over.OverMorphism.ext
    rw [GroupScheme.baseChangePointsEquiv_left]
    exact pullback.lift_fst _ _ _
  rw [← hχ]
  apply Units.ext
  change (pair I p v a b hb).appTop.hom (c : Γ(chart I p, ⊤)) =
    b.appTop.hom ((Scheme.ΓSpecIso R).inv.hom (d : R)) * (show Γ(V, ⊤) from (χ (.ofAdd m)).val)
  have hL : (Diagonalizable.lift R (I → ℤ) (B := ((algΓ R).obj U).unop) χ).hom
      (dunit : AddMonoidAlgebra R (I → ℤ)) =
      (pair I p v a b hb).appTop.hom (c : Γ(chart I p, ⊤)) := by
    rw [DiagonalizableCharacter.lift_characterPointsEquiv]
    have hc := ConcreteCategory.congr_hom
      (DiagonalizableCharacter.sectionsIso R (I → ℤ)).hom_inv_id
      (E.inv.appTop.hom (c : Γ(chart I p, ⊤)))
    change pt'.left.appTop.hom ((DiagonalizableCharacter.sectionsIso R (I → ℤ)).inv.hom
      (C (E.inv.appTop.hom (c : Γ(chart I p, ⊤))))) = _
    erw [hc]
    change (pair I p v a b hb ≫ E.hom).appTop.hom (E.inv.appTop.hom c.val) = _
    have ha : (pair I p v a b hb ≫ E.hom) ≫ E.inv = pair I p v a b hb := by simp
    have hc := Scheme.Hom.comp_appTop (pair I p v a b hb ≫ E.hom) E.inv
    rw [ha] at hc
    exact (ConcreteCategory.congr_hom hc c.val).symm
  rw [← hL, hd, Diagonalizable.lift_single, Algebra.smul_def]
  rfl

/-- The ratio of a unit at two torus coordinates is independent of the parameter point. -/
theorem unit_ratio_independent [IsDomain R] (c : (Γ(chart I p, ⊤))ˣ)
    (a₀ a₁ : Over.mk v ⟶ (torus k I).X) (b₀ b₁ : V ⟶ Spec R) (h₀ : b₀ ≫ p = v) (h₁ : b₁ ≫ p = v) :
    (Units.map (pair I p v a₀ b₀ h₀).appTop.hom.toMonoidHom c)⁻¹ *
      Units.map (pair I p v a₁ b₀ h₀).appTop.hom.toMonoidHom c =
    (Units.map (pair I p v a₀ b₁ h₁).appTop.hom.toMonoidHom c)⁻¹ *
      Units.map (pair I p v a₁ b₁ h₁).appTop.hom.toMonoidHom c := by
  obtain ⟨m, d, h⟩ := eval_unit I p v c
  rw [h a₀ b₀ h₀, h a₁ b₀ h₀, h a₀ b₁ h₁, h a₁ b₁ h₁]
  group

local notation "pull" => LineBundle.pullbackHom pullbackTensorComparisonIsIso
local notation "cls" => LineBundle.isoClass pullbackTensorComparisonIsIso

/-- The unit of the torus defines a section of the chart over its parameter. -/
abbrev unitSection : Spec R ⟶ chart I p :=
  pair I p p (1 : Over.mk p ⟶ (torus k I).X) (𝟙 _) (Category.id_comp _)

/-- A line bundle on the affine chart is trivial if it is trivial on the unit section. -/
theorem nonempty_frame_of_unitSection [IsAlgClosed k] [IsDomain R] [Smooth p]
    (B : LineBundle (chart I p))
    (hB : Nonempty (((Scheme.Modules.pullback (unitSection I p)).obj B.obj) ≅
      structureModule (Spec R))) : Nonempty (B.obj ≅ structureModule (chart I p)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let K := FractionRing R
  let q := pullback.snd (torus k I).X.hom p
  let s := unitSection I p
  have hs : s ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  let tSplit := Diagonalizable.isSplitTorus (CommRingCat.of k) (AddEquiv.refl (I → ℤ))
  have : Smooth (torus k I).X.hom := tSplit.smooth
  have : GeometricallyIntegral (torus k I).X.hom := tSplit.isTorus.geometricallyIntegral
  have : Smooth q := inferInstanceAs (Smooth (pullback.snd (torus k I).X.hom p))
  have : Smooth (q ≫ p) := inferInstance
  have : IsLocallyNoetherian (Spec R) := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian (chart I p) := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsIntegral (chart I p) := inferInstanceAs (IsIntegral (pullback (torus k I).X.hom p))
  have : IsAffine (chart I p) := IsAffine.of_isIso (chartIso I p).hom
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.snd (torus k I).X.hom p))
  have : QuasiCompact (q ≫ 𝟙 (Spec R)) := inferInstance
  have : QuasiSeparated (q ≫ 𝟙 (Spec R)) := inferInstance
  let g := Spec.algebraMap R K
  let j := pullback.fst q g
  let a := (IsPullback.of_hasPullback q g).paste_horiz (IsPullback.of_hasPullback (torus k I).X.hom p)
  let E := a.isoPullback ≪≫ chartIso I (g ≫ p)
  have hj : pull j (cls B) = 1 := by
    let L := (LineBundle.pullback j).obj B
    have : Subsingleton (CommRing.Pic (AddMonoidAlgebra K (I → ℤ))) :=
      IntLatticeAlgebra.subsingleton_pic K I
    obtain ⟨f⟩ := nonempty_lineBundle_iso_structureSheaf_of_pic_trivial
      ((LineBundle.pullback E.inv).obj L)
    let hL := evaluateFrame E.hom (show E.hom ≫ E.inv = 𝟙 _ from E.hom_inv_id) f
    let fL := ((Scheme.Modules.pullbackId _).app L.obj).symm ≪≫ hL
    rw [LineBundle.pullbackHom_isoClass, ← LineBundle.isoClass_trivial]
    exact LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _ fL)
  have hvert : cls B = pull (q ≫ s) (cls B) := by
    apply VerticalLineBundle.eq_pullback_section_of_fractionField (K := K) q s hs
      (Langlands.AlgebraicGeometry.smoothAlgClosedFactorialStalks k _ p inferInstance)
      (Langlands.AlgebraicGeometry.smoothAlgClosedFactorialStalks k _ (q ≫ p) inferInstance)
      (𝟙 (Spec R)) rfl
    rw [Category.comp_id]
    exact hj
  have hu : pull s (cls B) = 1 := by
    rw [LineBundle.pullbackHom_isoClass, ← LineBundle.isoClass_trivial]
    exact LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _ hB.some)
  rw [← LineBundle.pullbackHom_comp, hu, map_one, ← LineBundle.isoClass_trivial] at hvert
  obtain ⟨f⟩ := LineBundle.isoClass_eq_iff.mp hvert
  exact ⟨(LineBundle.forget _).mapIso f⟩

end Langlands.GroupScheme.ToricLineBundleChart
