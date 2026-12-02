import Langlands.Geometry.Building.KPCoverImageReduction
import Langlands.Geometry.Building.TameDescent.WeilRestrictionNormCharacter
import Langlands.Geometry.Building.TameDescent.WeilRestrictionSplitTorus
import Langlands.Geometry.Building.KPApartmentCoefficientChart
import Langlands.Geometry.Building.KPCentralizerCompatibility
import Langlands.Geometry.Building.SplitTorusTranslationBaseChange
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.ClassFieldTheory.Local.GaloisNormOrder
import Langlands.LocalField.ValuativeInfinite
import Langlands.BruhatTits.Cartan.RelativeWeylChamber

/-! # Centralizer translations under Weil evaluation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Order

variable (k l : Type u)
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra k l] [FiniteDimensional k l] [IsGalois k l]

private theorem localFieldOrder_eq_normalizedUnitOrder
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (x : Fˣ) :
    localFieldOrder F x = (ClassFieldTheory.Local.normalizedUnitOrder F (.ofMul x) : ℝ) := by
  rw [localFieldOrder, Plancherel.fieldOrderUnits_toAdd]
  rfl

/-- The two normalized orders of a unit and its norm, with the supplied ramification index. -/
theorem weilNorm_localFieldOrder (hv : IsValuationExtension k l)
    {e : ℕ} (he : IsRamificationIndex k l e) (x : lˣ) :
    (e : ℝ) * localFieldOrder k (Units.map (Algebra.norm k : l →* k) x) =
      (Module.finrank k l : ℝ) * localFieldOrder l x := by
  let : ValuativeExtension k l := ⟨hv⟩
  rw [← he, localFieldOrder_eq_normalizedUnitOrder, localFieldOrder_eq_normalizedUnitOrder]
  have h := ClassFieldTheory.Local.normalizedUnitOrder_algebraMap_norm (K := k) x
  exact_mod_cast h

theorem weilRamificationIndex_pos (hv : IsValuationExtension k l)
    {e : ℕ} (he : IsRamificationIndex k l e) : 0 < (e : ℝ) := by
  by_contra! h
  have hzero : (e : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg e)
  have hdegree : (0 : ℝ) < Module.finrank k l := by exact_mod_cast Module.finrank_pos
  have hn := weilNorm_localFieldOrder k l hv he (ClassFieldTheory.Local.localUniformizer l)
  rw [hzero, zero_mul, localFieldOrder_eq_normalizedUnitOrder,
    ClassFieldTheory.Local.normalizedUnitOrder_localUniformizer, Int.cast_one, mul_one] at hn
  exact hdegree.ne' hn.symm

end Order

section Centralizers

variable (k l : Type u)
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "ev" => weilEvaluation k l G
local notation "B" => GroupScheme.baseChange b

variable {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ weilRestriction k l G}
  (C : CentralizerDatum i) (D : CentralizerDatum (weilEvaluatedTorus k l G i))

local notation "Sₗ" => Functor.obj (CommGroupScheme.baseChange b) S
local notation "iₗ" => weilEvaluatedTorus k l G i

section SchemeMaps

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]

private theorem weilCentralizer_range_le :
    SubgroupFunctor.range ((B).map C.j ≫ ev) ≤ torusCentralizer iₗ := by
  have hc : (torusCentralizer (T := Sₗ) ((B).map i)).IsRepresentedBy ((B).map C.j) := by
    rw [torusCentralizer_baseChange]
    exact C.isRepresentedBy.baseChange b
  rintro U _ ⟨z, rfl⟩
  change (z ≫ ((B).map C.j ≫ ev).hom.hom) ∈ (torusCentralizer iₗ).carrier U
  apply (mem_torusCentralizer iₗ).mpr
  intro V a t
  have hz : z ≫ ((B).map C.j).hom.hom ∈
      (torusCentralizer (T := Sₗ) ((B).map i)).carrier U := by
    rw [← hc.2]
    exact ⟨z, rfl⟩
  have hcomm := (mem_torusCentralizer (T := Sₗ) ((B).map i)).mp hz V a t
  have h := hcomm.map ((pointsMap ev).app (Opposite.op V)).hom
  change Commute ((a ≫ z ≫ ((B).map C.j).hom.hom) ≫ (ev).hom.hom)
    ((t ≫ ((B).map i).hom.hom) ≫ (ev).hom.hom) at h
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

/-- Weil evaluation on the base-changed centralizer factors through the centralizer over `l`. -/
def weilCentralizerMap : (B).obj C.Z ⟶ D.Z :=
  D.isRepresentedBy.factorHom ((B).map C.j ≫ ev) (weilCentralizer_range_le k l G C)

theorem weilCentralizerMap_comp :
    weilCentralizerMap k l G C D ≫ D.j = (B).map C.j ≫ ev :=
  D.isRepresentedBy.factorHom_comp _ _

theorem weilCentralizerMap_torus :
    (B).map C.s ≫ weilCentralizerMap k l G C D = D.s := by
  apply D.isRepresentedBy.hom_ext
  rw [Category.assoc, weilCentralizerMap_comp, ← Category.assoc, ← (B).map_comp,
    C.comp_eq, D.comp_eq]

/-- On rational points the centralizer map induces the ambient Weil point correspondence. -/
theorem weilCentralizerMap_rational (z : rationalPoints C.Z) :
    rationalPoints.map D.j (rationalPoints.map (weilCentralizerMap k l G C D)
      (rationalExtend k l C.Z z)) = weilRationalPointsEquiv k l G (rationalPoints.map C.j z) := by
  rw [← weilEvaluation_rationalExtend, rationalExtend_map]
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
    congrArg (fun f : (B).obj C.Z ⟶ G => rationalPoints.map f (rationalExtend k l C.Z z))
      (weilCentralizerMap_comp k l G C D)

end SchemeMaps

local instance : IsAffineHom D.Z.X.hom := D.isClosedSubgroup.isAffineHom
local instance : LocallyOfFiniteType D.Z.X.hom := D.isClosedSubgroup.locallyOfFiniteType

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l] in
private theorem weilNorm_units_algebraMap (x : kˣ) :
    Units.map (Algebra.norm k : l →* k) (Units.map (algebraMap k l).toMonoidHom x) =
      x ^ Module.finrank k l := by
  apply Units.ext
  change Algebra.norm k (algebraMap k l (x : k)) = (x : k) ^ Module.finrank k l
  exact Algebra.norm_algebraMap (R := k) (S := l) _

variable (hS : IsSplitTorus S.toGrp)

local notation "β" => characterLattice.baseChangeEquiv b S hS

omit [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l] in
/-- On the split torus the norm pullback of a centralizer character is the extension
degree times the descended restriction of that character. -/
theorem characterRestriction_weilNormPullback (ψ : rationalCharacters D.Z) :
    Cartan.characterRestriction C.s (weilNormPullback k l D.Z
        (weilCentralizerMap k l G C D) ψ) =
      Module.finrank k l • (β).symm (Cartan.characterRestriction D.s ψ) := by
  let : Infinite k := LocalField.infinite_of_isNonarchimedeanLocalField k
  let a := (β).symm (Cartan.characterRestriction D.s ψ)
  let χ := weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ
  let α := (rationalCharacters.equivCharacterLattice S).symm a
  have ha : rationalCharacters.baseChange b α = characterRestrict D.s ψ := by
    apply (rationalCharacters.equivCharacterLattice Sₗ).injective
    change (β) a = Cartan.characterRestriction D.s ψ
    exact (β).apply_symm_apply _
  apply torusCharacterValue_injective hS
  intro t
  unfold torusCharacterValue
  change rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
    (Cartan.characterRestriction C.s χ)) t =
      rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
        (Module.finrank k l • a)) t
  have hn : (rationalCharacters.equivCharacterLattice S).symm
      (Module.finrank k l • a) = Module.finrank k l • α :=
    map_nsmul (rationalCharacters.equivCharacterLattice S).symm.toAddMonoidHom
      (Module.finrank k l) a
  rw [show Cartan.characterRestriction C.s χ = (rationalCharacters.equivCharacterLattice S)
    (characterRestrict C.s χ) from rfl, AddEquiv.symm_apply_apply, hn,
    rationalCharacterEval_nsmul, rationalCharacterEval_characterRestrict]
  have ht : rationalPoints.map (weilCentralizerMap k l G C D)
      (rationalExtend k l C.Z (rationalPoints.map C.s t)) =
      rationalPoints.map D.s (rationalExtend k l S.toGrp t) := by
    rw [rationalExtend_map]
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun f : (B).obj S.toGrp ⟶ D.Z =>
        rationalPoints.map f (rationalExtend k l S.toGrp t)) (weilCentralizerMap_torus k l G C D)
  rw [show χ = weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ from rfl,
    rationalCharacterEval_weilNormPullback, ht, ← rationalCharacterEval_characterRestrict,
    ← ha]
  exact (congrArg (Units.map (Algebra.norm k : l →* k))
    (rationalCharacterEval_extend k l S.toGrp α t)).trans
      (weilNorm_units_algebraMap k l (rationalCharacterEval α t))

variable [IsGalois k l]

/-- Centralizer translations correspond after multiplying the base change on
real cocharacters by the ramification index. -/
theorem weilCentralizerMap_translation (hv : IsValuationExtension k l)
    {e : ℕ} (he : IsRamificationIndex k l e) (z : rationalPoints C.Z) :
    (e : ℝ) • splitCocharacterBaseChange (K := l) S hS (C.translation z).toAdd =
      (D.translation (rationalPoints.map (weilCentralizerMap k l G C D)
        (rationalExtend k l C.Z z))).toAdd := by
  let z' := rationalPoints.map (weilCentralizerMap k l G C D) (rationalExtend k l C.Z z)
  apply D.bijective.injective
  apply AddMonoidHom.ext
  intro ψ
  change eval Sₗ (Cartan.characterRestriction D.s ψ)
      ((e : ℝ) • splitCocharacterBaseChange (K := l) S hS (C.translation z).toAdd) =
    eval Sₗ (Cartan.characterRestriction D.s ψ) (D.translation z').toAdd
  let a := (β).symm (Cartan.characterRestriction D.s ψ)
  let χ := weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ
  have ha : characterLattice.baseChange b S a = Cartan.characterRestriction D.s ψ :=
    (β).apply_symm_apply _
  rw [map_smul, ← ha, eval_splitCocharacterBaseChange, ha, eval_centralizerTranslation]
  change (e : ℝ) * eval S a (C.translation z).toAdd =
    -localFieldOrder l (rationalCharacterEval ψ z')
  have hχ := eval_centralizerTranslation C.s C.bijective z χ
  rw [show Cartan.characterRestriction C.s χ = Module.finrank k l • a from
    characterRestriction_weilNormPullback k l G C D hS ψ, Cartan.eval_nsmul_left] at hχ
  change (Module.finrank k l : ℝ) * eval S a (C.translation z).toAdd =
    -localFieldOrder k (rationalCharacterEval χ z) at hχ
  rw [show χ = weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ from rfl,
    rationalCharacterEval_weilNormPullback] at hχ
  have hd : (Module.finrank k l : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := k) (M := l)).ne'
  apply mul_left_cancel₀ hd
  rw [mul_left_comm (Module.finrank k l : ℝ) (e : ℝ), hχ, mul_neg,
    weilNorm_localFieldOrder k l hv he, mul_neg]

end Centralizers

end Langlands.Geometry.Building
