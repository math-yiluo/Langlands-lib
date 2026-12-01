import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareReducedMarking
import Langlands.AbelianScheme.ArtinianPoincareTangentChern
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarTangentRefinement
import Langlands.AlgebraicGeometry.LinearSystem.DualNumberPoints

/-! # Tangent vectors of the residue dual as dual-number points of the Poincaré product -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.Scheme Langlands.SchemeModule

attribute [local instance] Ideal.Quotient.field

variable (P : Prerequisites.{u}) {R : Type u} [CommRing R] (I : Ideal R) [I.IsMaximal]
  (A : AbelianScheme (Spec (CommRingCat.of R))) (Wt : DualWitness A)
  (W' : DualWitness (quotientBaseChange I A))

/-- The map from the dual of the reduction to the dual of `A`, through the
base-change comparison of duals. -/
def residueDualMap :
    (dualScheme (quotientBaseChange I A) W'.hasDual).left ⟶ (Wt.dual P).X.left :=
  (dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A Wt.hasDual W'.hasDual).inv.left ≫
    quotientReductionMap (Wt.dual P).X.hom I

omit [I.IsMaximal] in
lemma residueDualMap_hom :
    residueDualMap P I A Wt W' ≫ (Wt.dual P).X.hom =
      (dualScheme (quotientBaseChange I A) W'.hasDual).hom ≫ quotientBaseMap I := by
  have h := Over.w (dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A Wt.hasDual
    W'.hasDual).inv
  change (dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A Wt.hasDual
      W'.hasDual).inv.left ≫ pullback.fst (dualScheme A Wt.hasDual).hom (quotientBaseMap I) ≫
      (dualScheme A Wt.hasDual).hom = _
  rw [pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ quotientBaseMap I) h

variable (τ : tangentSpaceAtPoint (dualScheme (quotientBaseChange I A) W'.hasDual)
  (dualOrigin (quotientBaseChange I A) W'.hasDual))

/-- The dual-number point of the dual of `A` given by a tangent vector of the
dual of the reduction. -/
def residueTangentPoint : Spec (CommRingCat.of (DualNumber (R ⧸ I))) ⟶ (Wt.dual P).X.left :=
  (dualTangentNumberPoint (quotientBaseChange I A) W'.hasDual τ).left ≫ residueDualMap P I A Wt W'

lemma residueTangentPoint_hom :
    residueTangentPoint P I A Wt W' τ ≫ (Wt.dual P).X.hom =
      dualNumberProjection (R ⧸ I) ≫ scalarBaseMap (R := R) (R ⧸ I) := by
  rw [residueTangentPoint, Category.assoc, residueDualMap_hom, ← Category.assoc,
    Over.w (dualTangentNumberPoint (quotientBaseChange I A) W'.hasDual τ)]
  rfl

omit [I.IsMaximal] in
lemma thickening_structure_projection {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) :
    structureMap f ≫ dualNumberProjection k = projection f ≫ f :=
  pullback.condition.symm

/-- The map from the thickening of the reduction to `A ×_R A^∨` given by the
reduction map in the first factor and the dual-number point in the second. -/
def residueTangentProductMap :
    thickening (quotientBaseChange I A).X.hom ⟶ (A.X ⊗ (Wt.dual P).X).left :=
  pullback.lift (projection _ ≫ quotientReductionMap A.X.hom I)
    (structureMap _ ≫ residueTangentPoint P I A Wt W' τ) (by
      calc (projection _ ≫ quotientReductionMap A.X.hom I) ≫ A.X.hom
          = projection _ ≫ (pullback.fst A.X.hom (quotientBaseMap I) ≫ A.X.hom) :=
            Category.assoc _ _ _
        _ = projection _ ≫ ((quotientBaseChange I A).X.hom ≫ quotientBaseMap I) :=
            congrArg _ pullback.condition
        _ = (projection _ ≫ (quotientBaseChange I A).X.hom) ≫ quotientBaseMap I :=
            (Category.assoc _ _ _).symm
        _ = (structureMap _ ≫ dualNumberProjection (R ⧸ I)) ≫ quotientBaseMap I :=
            congrArg (· ≫ quotientBaseMap I) (thickening_structure_projection _).symm
        _ = structureMap _ ≫ (dualNumberProjection (R ⧸ I) ≫ scalarBaseMap (R := R) (R ⧸ I)) :=
            Category.assoc _ _ _
        _ = structureMap _ ≫ (residueTangentPoint P I A Wt W' τ ≫ (Wt.dual P).X.hom) :=
            congrArg _ (residueTangentPoint_hom P I A Wt W' τ).symm
        _ = _ := (Category.assoc _ _ _).symm)

@[reassoc]
lemma residueTangentProductMap_fst :
    residueTangentProductMap P I A Wt W' τ ≫ pullback.fst A.X.hom (Wt.dual P).X.hom =
      projection (quotientBaseChange I A).X.hom ≫ scalarProjection A.X.hom (R ⧸ I) :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma residueTangentProductMap_snd :
    residueTangentProductMap P I A Wt W' τ ≫ pullback.snd A.X.hom (Wt.dual P).X.hom =
      structureMap (quotientBaseChange I A).X.hom ≫ residueTangentPoint P I A Wt W' τ :=
  pullback.lift_snd _ _ _

lemma residueTangentProductMap_over :
    residueTangentProductMap P I A Wt W' τ ≫ (A.X ⊗ (Wt.dual P).X).hom =
      projection (quotientBaseChange I A).X.hom ≫ (quotientBaseChange I A).X.hom ≫
        scalarBaseMap (R := R) (R ⧸ I) := by
  change residueTangentProductMap P I A Wt W' τ ≫ pullback.fst A.X.hom (Wt.dual P).X.hom ≫
    A.X.hom = _
  rw [← Category.assoc, residueTangentProductMap_fst, Category.assoc]
  change projection _ ≫ pullback.fst A.X.hom (quotientBaseMap I) ≫ A.X.hom = _
  rw [pullback.condition]
  rfl

/-- The Poincaré bundle pulled back along the residue tangent product map is
the tangent Poincaré bundle of the reduction. -/
def residueTangentPoincareIso :
    (LineBundle.pullback (residueTangentProductMap P I A Wt W' τ)).obj (Wt.poincare P) ≅
      dualTangentPoincareBundle (quotientBaseChange I A) W'.hasDual τ := by
  let Ak := quotientBaseChange I A
  let D := dualScheme Ak W'.hasDual
  let iso := dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A Wt.hasDual W'.hasDual
  let pt := (dualTangentNumberPoint Ak W'.hasDual τ).left
  let y := structureMap Ak.X.hom ≫ pt ≫ iso.inv.left
  have hx : residueTangentProductMap P I A Wt W' τ ≫ pullback.fst _ _ =
      projection Ak.X.hom ≫ quotientReductionMap A.X.hom I :=
    residueTangentProductMap_fst P I A Wt W' τ
  have hy : residueTangentProductMap P I A Wt W' τ ≫ pullback.snd _ _ =
      y ≫ quotientReductionMap (Wt.dual P).X.hom I := by
    rw [residueTangentProductMap_snd]
    rfl
  have hD : iso.inv.left ≫ pullback.snd (Wt.dual P).X.hom (quotientBaseMap I) = D.hom :=
    Over.w iso.inv
  have hxy : y ≫ pullback.snd (Wt.dual P).X.hom (quotientBaseMap I) =
      projection Ak.X.hom ≫ pullback.snd A.X.hom (quotientBaseMap I) :=
    calc y ≫ pullback.snd (Wt.dual P).X.hom (quotientBaseMap I)
        = structureMap Ak.X.hom ≫ pt ≫ (iso.inv.left ≫
            pullback.snd (Wt.dual P).X.hom (quotientBaseMap I)) := by
          simp only [y, Category.assoc]
      _ = structureMap Ak.X.hom ≫ pt ≫ D.hom := by rw [hD]
      _ = structureMap Ak.X.hom ≫ dualNumberProjection (R ⧸ I) :=
          congrArg _ (Over.w (dualTangentNumberPoint Ak W'.hasDual τ))
      _ = projection Ak.X.hom ≫ Ak.X.hom := thickening_structure_projection Ak.X.hom
  have hinv : y ≫ iso.hom.left = structureMap Ak.X.hom ≫ pt := by
    change structureMap Ak.X.hom ≫ pt ≫ iso.inv.left ≫ iso.hom.left = _
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  have hpt : (structureMap Ak.X.hom ≫ pt) ≫ D.hom = projection Ak.X.hom ≫ Ak.X.hom := by
    rw [Category.assoc, Over.w (dualTangentNumberPoint Ak W'.hasDual τ)]
    exact thickening_structure_projection Ak.X.hom
  have hlift : dualTangentPoincareMap Ak W'.hasDual τ ≫ (relativeSpaceProdIso Ak.X D).inv =
      pullback.lift (structureMap Ak.X.hom ≫ pt) (projection Ak.X.hom) hpt := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
      change _ ≫ _ ≫ (relativeProjection Ak.X.hom).app D = _
      rw [relativeSpaceProdIso_inv_projection, dualTangentPoincareMap_snd]
    · rw [pullback.lift_snd, Category.assoc, relativeSpaceProdIso_inv_snd,
        dualTangentPoincareMap_fst]
  exact (nonempty_poincare_reductionMap P I Wt W' (residueTangentProductMap P I A Wt W' τ)
      (projection Ak.X.hom) y hx hy hxy).some ≪≫
    poincarePointCongr Ak W'.hasDual _ hpt rfl hinv ≪≫
    (LineBundle.pullbackCompEqIso _ _ hlift _).symm ≪≫
    dualTangentPoincarePullbackIso Ak W'.hasDual τ

set_option maxHeartbeats 1600000 in
/-- The reduction of the pulled-back Poincaré bundle along the zero section of
the thickening is trivial. -/
def residueTangentReductionIso :
    (Scheme.Modules.pullback (closedPoint (quotientBaseChange I A).X.hom)).obj
      ((LineBundle.pullback (residueTangentProductMap P I A Wt W' τ)).obj (Wt.poincare P)).obj ≅
    structureModule (quotientBaseChange I A).X.left :=
  (Scheme.Modules.pullback (closedPoint (quotientBaseChange I A).X.hom)).mapIso
      ((LineBundle.forget _).mapIso (residueTangentPoincareIso P I A Wt W' τ ≪≫
        (dualTangentPoincarePullbackIso (quotientBaseChange I A) W'.hasDual τ).symm)) ≪≫
    dualTangentPoincareReductionIso (quotientBaseChange I A) W'.hasDual P.preservation τ

set_option maxHeartbeats 1600000 in
/-- For a cover of the reduction mapping into a trivializing cover of the
Poincaré bundle, the normalized transitions of its pullback along the residue
tangent product map represent the image of the tangent vector in function
cohomology. -/
theorem residueTangentFrameCocycle_class
    (U' : Scheme.AffineOpenCover.{u} (quotientBaseChange I A).X.left) [Finite U'.I₀]
    (V₁ : Scheme.AffineOpenCover.{u} (A.X ⊗ (Wt.dual P).X).left) (α₁ : U'.I₀ → V₁.I₀)
    (hα₁ : ∀ i, projection (quotientBaseChange I A).X.hom ⁻¹ᵁ coverOpens U' i ≤
      residueTangentProductMap P I A Wt W' τ ⁻¹ᵁ coverOpens V₁ (α₁ i))
    (e : CoverTrivialization V₁ (Wt.poincare P)) :
    (structureBoundaries (quotientBaseChange I A).X.hom U').mkQ
        (structureCocycleOfAllPairs (quotientBaseChange I A).X.hom U'
          (tangentFrameCocycle (residueTangentProductMap P I A Wt W' τ) U' V₁ α₁ hα₁ e
            (residueTangentReductionIso P I A Wt W' τ))) =
      dualTangentStructureH1Equiv (quotientBaseChange I A) W'.hasDual P.preservation U' τ := by
  let a := residueTangentProductMap P I A Wt W' τ
  let e₀ := residueTangentReductionIso P I A Wt W' τ
  let s := tangentNormalizedFrames a U' V₁ α₁ hα₁ e e₀
  let z := tangentFrameCocycle a U' V₁ α₁ hα₁ e e₀
  have hnorm := normalizedFrameIso (quotientBaseChange I A).X.hom (coverOpens U') _ e₀
    (fun i => (s i).frame) (fun i => (s i).isFrameOn)
    (reducedCoefficient_tangentNormalizedFrames a U' V₁ α₁ hα₁ e e₀)
    U'.openCover.iSup_opensRange
  have hiso := hnorm.symm ≪≫ (LineBundle.forget _).mapIso (residueTangentPoincareIso P I A Wt W' τ)
  exact (dualTangentStructureH1Equiv_of_cocycle (quotientBaseChange I A) W'.hasDual
    P.preservation U' τ z hiso).symm

section Base

omit [I.IsMaximal] in
lemma residueOrigin_hom :
    ((dualOrigin (quotientBaseChange I A) W'.hasDual).left ≫ residueDualMap P I A Wt W') ≫
      (Wt.dual P).X.hom = 𝟙 _ ≫ quotientBaseMap I := by
  rw [Category.assoc, residueDualMap_hom, ← Category.assoc,
    Over.w (dualOrigin (quotientBaseChange I A) W'.hasDual)]
  rfl

/-- The reduced map from the reduction to `A ×_R A^∨`: the reduction map in the
first factor and the origin of the dual of the reduction in the second. -/
def residueBaseMap : (quotientBaseChange I A).X.left ⟶ (A.X ⊗ (Wt.dual P).X).left :=
  pullback.lift (quotientReductionMap A.X.hom I)
    ((quotientBaseChange I A).X.hom ≫ (dualOrigin (quotientBaseChange I A) W'.hasDual).left ≫
      residueDualMap P I A Wt W') (by
      calc quotientReductionMap A.X.hom I ≫ A.X.hom
          = (quotientBaseChange I A).X.hom ≫ quotientBaseMap I := pullback.condition
        _ = (quotientBaseChange I A).X.hom ≫ (𝟙 _ ≫ quotientBaseMap I) := by
          rw [Category.id_comp]
        _ = _ := by
          rw [← residueOrigin_hom P I A Wt W']
          simp only [Category.assoc])

end Base

/-- The zero section of the thickening followed by the residue tangent product
map does not depend on the tangent vector. -/
lemma closedPoint_residueTangentProductMap :
    closedPoint (quotientBaseChange I A).X.hom ≫ residueTangentProductMap P I A Wt W' τ =
      residueBaseMap P I A Wt W' := by
  apply pullback.hom_ext
  · rw [Category.assoc, residueTangentProductMap_fst, residueBaseMap, pullback.lift_fst,
      closedPoint_projection_assoc]
    rfl
  · rw [Category.assoc, residueTangentProductMap_snd, residueBaseMap, pullback.lift_snd,
      closedPoint_structure_assoc]
    change _ ≫ dualNumberAugmentation (R ⧸ I) ≫
      (dualTangentNumberPoint (quotientBaseChange I A) W'.hasDual τ).left ≫ _ = _
    rw [← Category.assoc (dualNumberAugmentation (R ⧸ I))]
    congr 2
    exact congrArg (fun e => e.left)
      (rationalStalkDerivationPoint_closedPoint _ (dualOrigin (quotientBaseChange I A) W'.hasDual)
        _)

lemma residueTangentProductMap_base_apply (y : thickening (quotientBaseChange I A).X.hom) :
    (residueTangentProductMap P I A Wt W' τ).base y =
      (residueBaseMap P I A Wt W').base ((projection (quotientBaseChange I A).X.hom).base y) := by
  conv_lhs => rw [← closedPoint_projection_apply (quotientBaseChange I A).X.hom y]
  rw [← closedPoint_residueTangentProductMap P I A Wt W' τ]
  rfl

/-- The residue tangent point lies in every open containing the image of the origin. -/
lemma residueTangentPoint_mem {O : (Wt.dual P).X.left.Opens}
    (hO : ((dualOrigin (quotientBaseChange I A) W'.hasDual).left ≫
      residueDualMap P I A Wt W').base (IsLocalRing.closedPoint (R ⧸ I)) ∈ O) :
    ⊤ ≤ residueTangentPoint P I A Wt W' τ ⁻¹ᵁ O := by
  intro s _
  refine Langlands.AlgebraicGeometry.LinearSystem.forall_mem_of_augmentation_comp ?_ hO s
  change dualNumberAugmentation (R ⧸ I) ≫
    (dualTangentNumberPoint (quotientBaseChange I A) W'.hasDual τ).left ≫ _ = _
  rw [← Category.assoc]
  congr 1
  exact congrArg (fun e => e.left)
    (rationalStalkDerivationPoint_closedPoint _ (dualOrigin (quotientBaseChange I A) W'.hasDual) _)

end Langlands.AbelianScheme.PolarizedFiniteLevel
