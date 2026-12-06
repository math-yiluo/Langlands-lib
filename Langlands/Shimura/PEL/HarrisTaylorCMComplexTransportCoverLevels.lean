import Langlands.Shimura.PEL.HarrisTaylorCMComplexCoefficientCoverLevels
import Langlands.Shimura.PEL.HarrisTaylorCMComplexPointBaseChange

/-! # The common transport covers on complex levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding
set_option hygiene false in
local notation "proj(" V ")" => cmHarrisComplexProjectionToGeometric
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor q u.embedding V
set_option hygiene false in
local notation "lvlSquare(" f ")" => cmHarrisComplexLevelMap_isPullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding f
set_option hygiene false in
local notation "geom(" f ")" => ((geometricOver).map f).left
set_option hygiene false in
local notation "cplx(" f ")" => ((complexOver).map f).left
variable {T V W U : SmallCMLevel D}

/-- The pullback of a geometric level map to the complex target, viewed over the complex point. -/
def cmHarrisComplexLevelPullback (f : T ⟶ V) : Over (Spec (.of ℂ)) :=
  Over.mk (pullback.snd geom(f) proj(V) ≫ ((complexOver).obj V).hom)

set_option hygiene false in
local notation "P(" f ")" => cmHarrisComplexLevelPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u f

/-- The pullback of a geometric level map is its original complex source level. -/
def cmHarrisComplexLevelPullbackIso (f : T ⟶ V) : (complexOver).obj T ≅ P(f) :=
  Over.isoMk (lvlSquare(f)).isoPullback (by
    change (lvlSquare(f)).isoPullback.hom ≫ pullback.snd _ _ ≫ ((complexOver).obj V).hom = _
    rw [(lvlSquare(f)).isoPullback_hom_snd_assoc, Over.w])

set_option hygiene false in
local notation "e(" f ")" => cmHarrisComplexLevelPullbackIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u f

/-- The two projections of the identification are the geometric projection and the level map. -/
@[reassoc]
theorem cmHarrisComplexLevelPullbackIso_fst (f : T ⟶ V) :
    (e(f)).hom.left ≫ pullback.fst geom(f) proj(V) = proj(T) :=
  (lvlSquare(f)).isoPullback_hom_fst

@[reassoc]
theorem cmHarrisComplexLevelPullbackIso_snd (f : T ⟶ V) :
    (e(f)).hom.left ≫ pullback.snd geom(f) proj(V) = cplx(f) :=
  (lvlSquare(f)).isoPullback_hom_snd

variable {f : T ⟶ V} {g : W ⟶ U} (a : T ⟶ W) (b : V ⟶ U) (s : a ≫ g = f ≫ b)

/-- A square of level maps induces the corresponding map of the complex pullback covers. -/
def cmHarrisComplexLevelPullbackMap : P(f) ⟶ P(g) :=
  Over.homMk (pullback.lift (pullback.fst geom(f) proj(V) ≫ geom(a))
    (pullback.snd geom(f) proj(V) ≫ cplx(b)) (by
      rw [Category.assoc, ← Over.comp_left, ← Functor.map_comp, s, Functor.map_comp, Over.comp_left,
        ← Category.assoc, pullback.condition, Category.assoc, Category.assoc]
      rw [cmHarrisComplexProjection_map D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q u.embedding b])) (by
    change (_ ≫ pullback.snd geom(g) proj(U)) ≫ ((complexOver).obj U).hom =
      pullback.snd geom(f) proj(V) ≫ ((complexOver).obj V).hom
    rw [pullback.lift_snd, Category.assoc, Over.w])

set_option hygiene false in
local notation "pbMap" => cmHarrisComplexLevelPullbackMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u a b s

/-- The geometric cover comparison respects every square of level maps. -/
@[reassoc]
theorem cmHarrisComplexLevelPullbackIso_naturality :
    (complexOver).map a ≫ (e(g)).hom = (e(f)).hom ≫ pbMap := by
  apply Over.OverMorphism.ext
  change cplx(a) ≫ (lvlSquare(g)).isoPullback.hom =
    (lvlSquare(f)).isoPullback.hom ≫ (pbMap).left
  apply pullback.hom_ext
  · change cplx(a) ≫ (lvlSquare(g)).isoPullback.hom ≫ pullback.fst geom(g) proj(U) =
      (lvlSquare(f)).isoPullback.hom ≫ (pbMap).left ≫ pullback.fst geom(g) proj(U)
    rw [(lvlSquare(g)).isoPullback_hom_fst, show (pbMap).left ≫ pullback.fst geom(g) proj(U) =
      pullback.fst geom(f) proj(V) ≫ geom(a) from pullback.lift_fst _ _ _,
      (lvlSquare(f)).isoPullback_hom_fst_assoc]
    exact cmHarrisComplexProjection_map D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q u.embedding a
  · change cplx(a) ≫ (lvlSquare(g)).isoPullback.hom ≫ pullback.snd geom(g) proj(U) =
      (lvlSquare(f)).isoPullback.hom ≫ (pbMap).left ≫ pullback.snd geom(g) proj(U)
    rw [(lvlSquare(g)).isoPullback_hom_snd, show (pbMap).left ≫ pullback.snd geom(g) proj(U) =
      pullback.snd geom(f) proj(V) ≫ cplx(b) from pullback.lift_snd _ _ _,
      (lvlSquare(f)).isoPullback_hom_snd_assoc,
      ← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, s]

set_option hygiene false in
local notation "Sh(" V ")" => cmHarrisComplexPoints D C V
set_option hygiene false in
local notation "homeo(" V ")" => CMHarrisComplexUniformization.baseChangedHomeomorph
  D C preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u V

local instance instComplexTransportCoverIndexTopology : TopologicalSpace u.index := ⊥

/-- The pullback cover carries the uniformization at its fine source level. -/
def cmHarrisComplexLevelPullbackHomeomorph (k : T ⟶ V) :
    ArtinComparison.complexPoints (P(k)) ≃ₜ u.index × Sh(T) :=
  (TopCat.homeoOfIso ((schemePointTopCatFunctor ℂ ℂ).mapIso (e(k)))).symm.trans (homeo(T))

set_option hygiene false in
local notation "coverHomeo(" k ")" => cmHarrisComplexLevelPullbackHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u k

/-- The map of pullback covers preserves labels and acts by the fine-level transporter. -/
theorem cmHarrisComplexLevelPullbackHomeomorph_map (x : RingPoint ℂ P(f) ℂ) :
    coverHomeo(g) (x ≫ pbMap) =
      Prod.map id (C.tower.map ((cmHarrisInverseOppositeLevel D).map a)) (coverHomeo(f) x) := by
  have hmap := cmHarrisComplexLevelPullbackIso_naturality D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q u a b s
  have h' : pbMap ≫ (e(g)).inv = (e(f)).inv ≫ (complexOver).map a := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hmap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change homeo(W) ((x ≫ pbMap) ≫ (e(g)).inv) =
    Prod.map id (C.tower.map ((cmHarrisInverseOppositeLevel D).map a)) (homeo(T) (x ≫ (e(f)).inv))
  rw [Category.assoc, h', ← Category.assoc]
  exact CMHarrisComplexUniformization.baseChangedHomeomorph_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q u a (x ≫ (e(f)).inv)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
