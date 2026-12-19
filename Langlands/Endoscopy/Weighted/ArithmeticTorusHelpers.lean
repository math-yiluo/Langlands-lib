import Langlands.Endoscopy.Weighted.ArithmeticTorusClass
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedFrobenius
import Langlands.Galois.Local.SeparableUnramifiedProof

/-! # Tower and residue comparisons for the arithmetic torus class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace ArithmeticComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Ngo.Counting Representation
open ClassFieldTheory.Local

universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section Arithmetic
open LocalGalois IsLocalRing
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "U" => UnramifiedClosure F

/-- Inertia fixes every finite unramified stage. -/
theorem unramified_le (W : IntermediateField F Ω) [FiniteDimensional F W]
    (hW : ArithmeticUnramified F W) : W ≤ inertiaFixedField F :=
  (finiteUnramifiedMaximality F W).mpr hW

/-- The arithmetic residue condition fixes the positive generator at every
finite unramified stage. -/
theorem restrict_frobenius (W : IntermediateField F Ω) [FiniteDimensional F W]
    [IsGalois F W] (hW : ArithmeticUnramified F W) (Fr : Gal(Ω/F))
    (hFr : SepClosed.absoluteResidueHom F Ω Fr = Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    Fr.restrictNormal W = finiteUnramifiedFrobenius F W hW := by
  let : NontriviallyNormedField F := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := localResidue_finite F
  apply finiteUnramified_residueHom_injective F W hW
  apply AlgEquiv.ext
  intro y
  apply (residueInclusion F Ω W).injective
  change residueInclusion F Ω W (residueHom F W (Fr.restrictNormal W) y) =
    residueInclusion F Ω W (residueHom F W (finiteUnramifiedFrobenius F W hW) y)
  rw [residueHom_restrict, finiteUnramifiedFrobenius_residue, map_pow]
  let e := SepClosed.residueClosureEquiv F Ω
  let x := residueInclusion F Ω W y
  apply e.injective
  rw [map_pow, show Nat.card (ResidueField (baseIntegers F)) = Nat.card 𝓀[F] from
    Nat.card_congr (localResidueEquiv F).toEquiv]
  have h := congrArg (fun g : Gal(AlgebraicClosure 𝓀[F]/𝓀[F]) => g (e x)) hFr
  change e (residueHom F Ω Fr (e.symm (e x))) =
    Galois.FiniteField.arithmetic 𝓀[F] (AlgebraicClosure 𝓀[F]) (e x) at h
  rw [e.symm_apply_apply] at h
  refine h.trans ?_
  simp only [Galois.FiniteField.arithmetic,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Fintype.card_eq_nat_card]
  rfl

end Arithmetic

open _root_.CategoryTheory.Limits GaloisPointComparison

private theorem tower_fst {S X Y : Scheme.{u}} (b : X ⟶ S) (j : Y ⟶ X)
    (T : CommGroupScheme S) (c : Y ⟶ S) (h : j ≫ b = c) :
    CommGroupScheme.hom (StarActionFiniteStage.towerIsoOf b j T c h).inv ≫
        pullback.fst T.X.hom c =
      pullback.fst (pullback.snd T.X.hom b) j ≫ pullback.fst T.X.hom b := by
  subst c
  rw [StarActionFiniteStage.towerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact GroupScheme.baseChangeCompIso_inv_fst b j T.toGrp

/-- The two coefficient extension maps on cocharacters use the same comparison
of iterated base change with direct base change. -/
theorem extend_eq_tower (k L E : Type u) [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (x : cocharacterLattice ((CommGroupScheme.baseChange (baseMap k L)).obj T)) :
    extendGeometricCocharacters k L E T x = cocharacterLattice.towerExtension k L E T x := by
  have h : CommGroupScheme.isoOfGroupIso (towerBaseChangeIso k L E T.toGrp) =
      (StarActionFiniteStage.towerIsoOf (algebraBaseMap k L) (algebraBaseMap L E) T
        (algebraBaseMap k E) Lie.algebraBaseMap_tower).symm := by
    apply Iso.ext
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (towerBaseChangeIso_hom_fst k L E T.toGrp).trans (tower_fst (algebraBaseMap k L) (algebraBaseMap L E) T
        (algebraBaseMap k E) Lie.algebraBaseMap_tower).symm
    · exact (Over.w _).trans (Over.w _).symm
  unfold extendGeometricCocharacters cocharacterLattice.towerExtension
  rw [h]

end ArithmeticComparison
end Langlands.Endoscopy.Weighted
