import Langlands.Correspondence.Laumon.FourierFiniteCycles
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import Langlands.Correspondence.Laumon.FourierBaseChangePoints
import Langlands.Correspondence.Laumon.EndPointCharts
import Langlands.Correspondence.Laumon.EndRingSimplePoints
import Langlands.Correspondence.Laumon.EndConstantsGalois
import Langlands.Correspondence.Laumon.StrictTargetTraitProof
import Langlands.Correspondence.Laumon.NearbyStalkInertia

/-!
# The geometric special point of a finite Fourier target

The composite from the geometric special point of the strict identity chart to the affine
target factors through the rational branch `a : κ`. For finite fields `k` and `κ`, the
resulting point computes the stalk dimension of each adic cohomology sheaf at the
corresponding closed point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonObj AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The structure map from the finite trait to the target restricts to the point with
coordinate `a` on its residue field. -/
abbrev FiniteFourierTargetTraitResidueStatement : Prop :=
  ∀ (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ),
    Spec.map (CommRingCat.ofHom (endResidue κ)) ≫ finiteFourierTargetTrait k κ a =
      rationalPointHom κ a ≫ fourierLineBaseChange k κ

set_option backward.isDefEq.respectTransparency false in
theorem finiteFourierTargetTrait_residue : FiniteFourierTargetTraitResidueStatement.{u} := by
  intro k hk κ hκ hAlg a
  have hconst (c : κ) : endResidue κ (endConstantHom κ c) = c := by
    rw [endResidue_apply, endPowerSeriesHom_endConstantHom, PowerSeries.constantCoeff_C]
  have heval :
      (endResidue κ).comp (Polynomial.eval₂RingHom
        ((endConstantHom κ).comp (algebraMap k κ))
        (endConstantHom κ a + endUniformizer κ .dualZero)) =
      Polynomial.eval₂RingHom (algebraMap k κ) a := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [hconst]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [(endResidue κ).map_add, hconst, endResidue_endUniformizer, add_zero]
  rw [finiteFourierTargetTrait, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    heval]
  have hC : (Polynomial.eval₂RingHom (algebraMap k κ) a).comp Polynomial.C = algebraMap k κ := by
    ext c
    simp
  have hv : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k κ) a)) ≫
        (affineLine.isoSpecPolynomial k).inv =
      AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
        (fun _ : PUnit.{u + 1} ↦ (Scheme.ΓSpecIso (.of κ)).inv a) := by
    simpa only [hC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using
      specMap_comp_isoSpecPolynomial_inv k (R := .of κ) (Polynomial.eval₂RingHom (algebraMap k κ) a)
  exact hv.trans (rationalPointHom_comp_fourierLineBaseChange k κ a).symm

section Geometry

variable (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ)

/-- The geometric special point of the finite identity chart, as a point of the affine
Fourier target line. -/
abbrev finiteFourierTargetSpecialPoint : Spec (.of (strictResidueRing κ)) ⟶ (fourierLine k).left :=
  ((finiteFourierTargetPoint κ ≫
    (traitNearbyModel (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))).i) ≫
    strictChartProjection (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))) ≫
    finiteFourierTargetTrait k κ a

/-- The geometric special point factors through the rational point with coordinate `a`. -/
theorem finiteFourierTargetSpecialPoint_eq :
    finiteFourierTargetSpecialPoint k a = Spec.map (CommRingCat.ofHom (strictResidueBaseHom κ)) ≫
      rationalPointHom κ a ≫ fourierLineBaseChange k κ := by
  change ((_ ≫ pullback.fst _ _) ≫ pullback.fst _ _) ≫ _ = _
  simp only [Category.assoc, finiteFourierTargetPoint, rationalStrictChartPoint,
    pullback.lift_fst_assoc, finiteFourierTargetTrait_residue]

/-- The image of the geometric special point in the Fourier target is
`fourierBaseChangePoint k κ a`. This point is closed when `a` is algebraic over `k`. -/
theorem finiteFourierTargetSpecialPoint_base (x : Spec (.of (strictResidueRing κ))) :
    (finiteFourierTargetSpecialPoint k a).base x = fourierBaseChangePoint k κ a := by
  let r := Spec.map (CommRingCat.ofHom (strictResidueBaseHom κ))
  let f := rationalPointHom κ a ≫ fourierLineBaseChange k κ
  have hr : r.base x = IsLocalRing.closedPoint κ := Subsingleton.elim _ _
  change _ = f.base (IsLocalRing.closedPoint κ)
  calc
    _ = f.base (r.base x) :=
      congrArg (fun g : Spec (.of (strictResidueRing κ)) ⟶ (fourierLine k).left =>
        g.base x) (finiteFourierTargetSpecialPoint_eq k a)
    _ = _ := congrArg f.base hr

end Geometry

section Stalk

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Fintype κ] [Algebra k κ] (a : κ)

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 600000 in
/-- The geometric special point gives the closed stalk dimension of the cohomology sheaf. -/
theorem geometricStalkDimension_finiteFourierTargetSpecialPoint
    (M : Dᵇc((fourierLine k).left)⟦Λℓ⟧) (n : ℤ)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierBaseChangePoint k κ a) :
    letI := (isField_strictResidueRing (k := κ)).toField
    geometricStalkDimension (ℓ := ℓ) (X := (fourierLine k).left) (Ω := strictResidueRing κ)
      (curveCohomologySheaf ℓ (fourierLine k).left M n)
      (finiteFourierTargetSpecialPoint k a) = stalkDimension k ℓ (fourierLine k) M n z := by
  let := (isField_strictResidueRing (k := κ)).toField
  let := endConstantsAlgebra κ
  have : IsAlgClosure κ (endConstants κ) :=
    ⟨isAlgClosed_endConstants κ, isAlgebraic_endConstants κ⟩
  let eκ := IsAlgClosure.equiv κ (endConstants κ) (AlgebraicClosure κ)
  let ek := algebraicClosureAlgEquiv k κ
  let τ := (strictConstantsResidueEquiv κ).symm.trans (eκ.toRingEquiv.trans ek.toRingEquiv)
  have hτ (c : k) : τ (strictResidueBaseHom κ (algebraMap k κ c)) =
      algebraMap k (AlgebraicClosure k) c := by
    dsimp only [τ, RingEquiv.trans_apply]
    rw [← strictConstantsResidue_endConstantsHom, ← strictConstantsResidueEquiv_apply,
      RingEquiv.symm_apply_apply]
    change ek (eκ (algebraMap κ (endConstants κ) (algebraMap k κ c))) = _
    rw [eκ.commutes, ← IsScalarTower.algebraMap_apply, ek.commutes]
  let φ : Spec (.of (AlgebraicClosure k)) ≅ Spec (.of (strictResidueRing κ)) :=
    Scheme.Spec.mapIso τ.toCommRingCatIso.op
  let t := finiteFourierTargetSpecialPoint k a
  have ht : (φ.hom ≫ t) ≫ (fourierLine k).hom = 𝟙 _ ≫ (Scheme.specAlgebraicClosure k).hom := by
    have hline : (rationalPointHom κ a ≫ fourierLineBaseChange k κ) ≫ (fourierLine k).hom =
        Spec.map (CommRingCat.ofHom (algebraMap k κ)) :=
      (congrArg (fun g : Spec (.of κ) ⟶ (fourierLine k).left => g ≫ (fourierLine k).hom)
        (rationalPointHom_comp_fourierLineBaseChange k κ a)).trans
          ((AffineSpace.fieldPointsEquiv k κ).symm a).2
    change (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ finiteFourierTargetSpecialPoint k a) ≫ _ = _
    rw [Category.assoc, finiteFourierTargetSpecialPoint_eq, Category.assoc, hline, Category.id_comp]
    simp only [Scheme.specAlgebraicClosure, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext c
    exact hτ c
  let s : Spec (.of (AlgebraicClosure k)) ⟶ (fourierLine k).hom.geometricFiber :=
    pullback.lift (φ.hom ≫ t) (𝟙 _) ht
  have hs : s ≫ (fourierLine k).hom.geometricFiberProj = φ.hom ≫ t :=
    pullback.lift_fst _ _ _
  have hsz : (s ≫ (fourierLine k).hom.geometricFiberProj).base
      (IsLocalRing.closedPoint (AlgebraicClosure k)) = z.1 := by
    rw [hs, hz]
    exact finiteFourierTargetSpecialPoint_base k a
      (φ.hom.base (IsLocalRing.closedPoint (AlgebraicClosure k)))
  rw [stalkDimension_eq_geometricStalkDimension k ℓ (fourierLine k) M n z s hsz, hs]
  exact (geometricStalkDimension_iso_comp _ φ t).symm

end Stalk

end Langlands.Henniart.Laumon
