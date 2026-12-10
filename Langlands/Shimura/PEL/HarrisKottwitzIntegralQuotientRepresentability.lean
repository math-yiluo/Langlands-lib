import Langlands.Shimura.PEL.HarrisKottwitzIntegralQuotientPoints
import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentedRefinements
import Langlands.Shimura.PEL.HarrisKottwitzTameIsoDescent
import Langlands.Shimura.CompactOpenNormalRefinement
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionTensorBaseChange

/-! # Representability from the descended integral Harris class -/

noncomputable section

open NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.Shimura.PEL

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    (r : IntegralRepresentation Dat P hAway compatibility U)
    (hle : U.subgroup ≤ W.subgroup) [(U.subgroup.subgroupOf W.subgroup).Normal]
    (hW : TameLevelSufficientlySmall D p W)
    (Q : (r.residualDeckAction hle hW).EffectiveQuotient)
    [IsLocallyNoetherian Q.scheme]

local notation "Tests" => PrimeLocalBases K p
local notation "F" => integralLevelFunctor Dat P hAway compatibility W
local notation "B" => r.quotientBase hle hW Q
local notation "π" => r.quotientProjection hle hW Q

private theorem levelFunctor_map_comp {T Y X : Tests}
    (b : T ⟶ Y) (a : Y ⟶ X) (v : (F).obj (op X)) :
    (F).map (b ≫ a).op v = (F).map b.op ((F).map a.op v) := by
  change (F).map (a.op ≫ b.op) v = _
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

private theorem pullback_quotientProjection
    (z : (F).obj (op (B)))
    (hz : (F).map (Quiver.Hom.op (π)) z = r.coarsePointClass hle (𝟙 r.scheme))
    {T : Tests} (a : T ⟶ r.scheme) :
    (F).map (a ≫ (π)).op z = r.coarsePointClass hle a := by
  rw [levelFunctor_map_comp, hz]
  have he := r.coarsePointClass_comp hle a (𝟙 r.scheme)
  rw [Category.comp_id] at he
  exact he.symm

private theorem pullback_quotientPoint
    (z : (F).obj (op (B)))
    (hz : (F).map (Quiver.Hom.op (π)) z = r.coarsePointClass hle (𝟙 r.scheme))
    {T : Tests} (v : (F).obj (op T)) :
    (F).map (r.quotientPoint hle hW Q v).op z = v := by
  let ℓ := integralTameLift (CompactOpenLevel.inclusion hle) hW v
  let a : ℓ.test ⟶ r.scheme := ((r.represents.app (op ℓ.test)).toEquiv.symm ℓ.cls).down
  have hₐ : r.represents.hom.app (op ℓ.test) (ULift.up a) = ℓ.cls :=
    (r.represents.app (op ℓ.test)).toEquiv.apply_symm_apply ℓ.cls
  have hcls : r.coarsePointClass hle a = (F).map ℓ.π.op v := by
    unfold coarsePointClass
    rw [hₐ]
    exact ℓ.forget_cls
  apply WithAwayLevel.classTowerPullback_app_injective_of_finiteEtale ℓ.π hW
  change (F).map ℓ.π.op ((F).map (r.quotientPoint hle hW Q v).op z) = (F).map ℓ.π.op v
  rw [← levelFunctor_map_comp, r.quotientPoint_spec hle hW Q v ℓ.π a hcls,
    r.pullback_quotientProjection hle hW Q z hz a, hcls]

private theorem quotientPoint_pullback
    (z : (F).obj (op (B)))
    (hz : (F).map (Quiver.Hom.op (π)) z = r.coarsePointClass hle (𝟙 r.scheme))
    {T : Tests} (f : T ⟶ B) :
    r.quotientPoint hle hW Q ((F).map f.op z) = f := by
  let b₀ := pullback.snd Q.map f.hom.left
  let a₀ := pullback.fst Q.map f.hom.left
  have : LocallyOfFiniteType b₀ := inferInstanceAs (LocallyOfFiniteType (pullback.snd Q.map f.hom.left))
  let V : Tests := ⟨Over.mk (b₀ ≫ T.obj.hom), LocallyOfFiniteType.isLocallyNoetherian b₀⟩
  let b : V ⟶ T := ObjectProperty.homMk (Over.homMk b₀ rfl)
  let a : V ⟶ r.scheme := ObjectProperty.homMk (Over.homMk a₀ (by
    change a₀ ≫ r.scheme.obj.hom = b₀ ≫ T.obj.hom
    rw [← Over.w (π).hom, ← Over.w f.hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (B).obj.hom) pullback.condition))
  have he : a ≫ (π) = b ≫ f := by
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext pullback.condition
  have hc : r.coarsePointClass hle a = (F).map b.op ((F).map f.op z) := by
    rw [← levelFunctor_map_comp, ← he, r.pullback_quotientProjection hle hW Q z hz]
  have hh := (r.quotientPoint_spec hle hW Q ((F).map f.op z) b a hc).trans he
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact (cancel_epi b₀).mp (congrArg (fun k : V ⟶ B => k.hom.left) hh)

/-- Once the coarse universal class has descended, it classifies all points of the
finite free quotient. -/
def quotientRepresentation
    (z : (F).obj (op (B)))
    (hz : (F).map (Quiver.Hom.op (π)) z = r.coarsePointClass hle (𝟙 r.scheme)) :
    IntegralRepresentation Dat P hAway compatibility W := by
  let α : uliftYoneda.{1}.obj (B) ⟶ F := uliftYonedaEquiv.{1}.symm z
  have : ∀ T, IsIso (α.app T) := by
    intro T
    refine (isIso_iff_bijective _).mpr ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ hab
      have he : (F).map a.op z = (F).map b.op z := hab
      exact congrArg ULift.up
        ((r.quotientPoint_pullback hle hW Q z hz a).symm.trans
          ((congrArg (r.quotientPoint hle hW Q) he).trans
            (r.quotientPoint_pullback hle hW Q z hz b)))
    · intro v
      exact ⟨ULift.up (r.quotientPoint hle hW Q v), r.pullback_quotientPoint hle hW Q z hz v⟩
  have := NatIso.isIso_of_isIso_app α
  exact ⟨B, asIso α⟩

/-- The finite free normal-level quotient exists and has separated finite type
structure map if the fine representative has the finite affine neighborhood property. -/
theorem exists_normalQuotient
    (hs : IsSeparated r.structureMap) (hf : LocallyOfFiniteType r.structureMap)
    (hc : QuasiCompact r.structureMap)
    (ha : PointTopology.HasFiniteAffineNeighborhoods r.scheme.obj.left) :
    ∃ Q : (r.residualDeckAction hle hW).EffectiveQuotient,
      let t := Q.desc r.structureMap (r.residualDeckAction_over hle hW)
      IsSeparated t ∧ LocallyOfFiniteType t ∧ QuasiCompact t := by
  have : r.scheme.obj.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from r.structureMap]
    infer_instance
  let Q := (r.residualDeckAction hle hW).effectiveQuotientOfHasFiniteAffineNeighborhoods ha
  exact ⟨Q, Q.desc_properties r.structureMap (r.residualDeckAction_over hle hW)⟩

#print axioms levelFunctor_map_comp
#print axioms pullback_quotientProjection
#print axioms pullback_quotientPoint
#print axioms quotientPoint_pullback
#print axioms quotientRepresentation
#print axioms exists_normalQuotient

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
