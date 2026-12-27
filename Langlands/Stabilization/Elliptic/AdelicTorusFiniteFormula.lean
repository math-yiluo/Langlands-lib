import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.Endoscopy.TransferFactor.SplittingPoints
import Langlands.GroupScheme.Torus.CocharacterFieldValue

/-! Recover the norm-zero formula for a prescribed local fundamental cocycle. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Multiplicative Representation
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory TensorProduct

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open GroupScheme GroupScheme.TorusPointsTensorGalois Endoscopy Endoscopy.LocalDuality
open ClassFieldTheory.Local GaloisCohomology.Local Tate groupCohomology

universe u

variable (L P M : Type u) [Field L] [Field P] [Field M]
    [Algebra L P] [Algebra L M] [Algebra P M] [IsScalarTower L P M]
    (T : CommGroupScheme (Spec (CommRingCat.of L)))

private theorem tensor_point (x : cocharacterLattice (baseChanged L M T)) (u : Mˣ) :
    (coefficientEvaluation L M T (Additive.ofMul u ⊗ₜ[ULift.{u} ℤ] x)).toMul =
      WeilGm.cocharacterValue L M T (CommGroupScheme.groupHom x) M u := by
  rw [← TransferFactor.Splitting.eval_eq]
  apply Over.OverMorphism.ext
  rw [coefficientEvaluation_tmul_left, TransferFactor.Splitting.eval_left]

private theorem tensor_sum {I : Type u} [Fintype I] (u : I → Mˣ)
    (y : I → cocharacterLattice (baseChanged L M T)) :
    (coefficientEvaluation L M T (∑ i, Additive.ofMul (u i) ⊗ₜ[ULift.{u} ℤ] y i)).toMul =
      ∏ i, WeilGm.cocharacterValue L M T (CommGroupScheme.groupHom (y i)) M (u i) := by
  rw [map_sum, toMul_sum]
  exact Finset.prod_congr rfl fun i _ => tensor_point L M T (y i) (u i)

variable [IsSepClosure L M] [IsGalois L P] [FiniteDimensional L P] [Fintype Gal(P/L)]

local notation "A" => unitsRepresentation L P
local notation "D" => latticeRepresentation L P T
local notation "ρ" => cocharacterLattice.galoisRepresentation L P T
local notation "extC" => cocharacterLattice.towerExtension L P M T

/-- Evaluate a family of cocharacters and multiply after extension to the top field. -/
def intrinsicProduct {I : Type u} [Fintype I]
    (u : I → Additive Pˣ) (y : I → cocharacterLattice (baseChanged L P T)) :
    Lie.AffinePoints T.toGrp M :=
  ∏ i, WeilGm.cocharacterValue L M T (CommGroupScheme.groupHom (extC (y i))) M
    (Units.map (algebraMap P M).toMonoidHom (u i).toMul)

/-- The cocycle formula in the local closure, with the cocharacters extended from
the given finite Galois splitting field. -/
def intrinsicFormula (a : cocycles₂ A) (x : cocharacterLattice (baseChanged L P T))
    (s : Gal(M/L)) : Lie.AffinePoints T.toGrp M :=
  let k := s.restrictNormal P
  intrinsicProduct L P M T (fun l => a (k, l)) (fun l => ρ (k * l) x)

omit [IsSepClosure L M] [FiniteDimensional L P] [Fintype Gal(P/L)] [IsGalois L P] in
private theorem relative_sum {I : Type u} [Fintype I]
    (u : I → Additive Pˣ) (y : I → cocharacterLattice (baseChanged L P T)) :
    GaloisPoint.relativeExtend L P M T.toGrp
        (coefficientEvaluation L P T (∑ i, u i ⊗ₜ[ULift.{u} ℤ] y i)).toMul =
      intrinsicProduct L P M T u y := by
  unfold intrinsicProduct
  refine (congrArg (GaloisPoint.relativeExtend L P M T.toGrp)
    (tensor_sum L P T (fun i => (u i).toMul) y)).trans ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cocharacterLattice.cocharacterValue_towerExtension]
  exact (WeilGm.cocharacterValue_naturality L P T (CommGroupScheme.groupHom (y i))
    (Algebra.ofId P M) (u i).toMul).symm

omit [IsSepClosure L M] [FiniteDimensional L P] in
private theorem relative_norm (a : cocycles₂ A) (x : cocharacterLattice (baseChanged L P T))
    (s : Gal(M/L)) :
    GaloisPoint.relativeExtend L P M T.toGrp
      (coefficientEvaluation L P T (normZeroCochain A D a x (s.restrictNormal P))).toMul =
        intrinsicFormula L P M T a x s := by
  exact relative_sum L P M T (fun l => a (s.restrictNormal P, l))
    (fun l => ρ (s.restrictNormal P * l) x)

omit [FiniteDimensional L P] [Fintype Gal(P/L)] in
private theorem local_fixed (hs : IsSplitTorus (baseChanged L P T).toGrp)
    (κ : fixedDual (torusAction L M T)) :
    ∃ χ : fixedDual (integralAction D), ∀ x : D, χ.val (ofAdd x) = κ.val (ofAdd (extC x)) := by
  refine ⟨⟨κ.val.comp (extC).toMultiplicative, ?_⟩, fun _ => rfl⟩
  intro g x
  obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M g
  change κ.val (ofAdd (extC (ρ (s.restrictNormal P) x))) = κ.val (ofAdd (extC x))
  exact (congrArg (fun t => κ.val (ofAdd t))
    (cocharacterLattice.towerExtension_galois L P M T hs (s.restrictNormal P) s
      (fun t => (s.restrictNormal_commutes P t).symm) x)).trans (κ.property s _)

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- Read a local cup value using any prescribed normalized fundamental cocycle
over any chosen splitting field. -/
theorem finite_norm (hT : IsTorus T.toGrp) (hs : IsSplitTorus (baseChanged L P T).toGrp)
    (a : cocycles₂ A) (ha : IsFiniteFundamentalClass L P M (H2π A a))
    (κ : fixedDual (torusAction L M T)) (y : TorusH1 L M T) (v : ℂˣ)
    (hv : HasTorusValue L M T κ y v) :
    ∃ x : cocharacterLattice (baseChanged L P T),
      (∑ g : Gal(P/L), ρ g x) = 0 ∧ κ.val (ofAdd (extC x)) = v ∧
      ∃ (c : TwistedConjugacy.Cocycle Gal(M/L) (Lie.AffinePoints T.toGrp M))
        (hc : IsLocallyConstant c.val), lcClass c hc = y ∧
        ∀ s, c.val s = intrinsicFormula L P M T a x s := by
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free L P T hs
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite L P T hs
  have ht := localTateClass finiteInvariantStatement L P M (H2π A a) ha
  obtain ⟨_, e, he, _⟩ := finiteTensor freeTensorCup normZeroCocycle Gal(P/L) A D _ ht
  obtain ⟨s, hs', _⟩ := torusSplitting L P M T hT hs
  let ξ := e.symm (s.symm y).toAdd
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (integralAction D) ξ.val
  obtain ⟨hn, z, hz, hez⟩ := he a rfl ξ x hx
  have hy : s (ofAdd (H1π _ z)) = y := by
    rw [hez, show e ξ = (s.symm y).toAdd from e.apply_symm_apply _]
    exact s.apply_symm_apply y
  refine ⟨x, hn, ?_, ?_⟩
  · obtain ⟨χ, hχ⟩ := local_fixed L P M T hs κ
    obtain ⟨⟨b, hb⟩, hcup⟩ := exponentialCup normZeroCocycle Gal(P/L) A D χ
    have ha' : finiteInvariant L P M (H2π A a) =
        rationalClass (1 / (Fintype.card Gal(P/L) : ℚ)) := by
      rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
      exact ha
    have hv' : HasTorusValue L M T κ y (κ.val (ofAdd (extC x))) := by
      refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, hs, s, hs', χ, hχ, b, hb, z, hy, ?_⟩
      have ht' : torsionRestriction (integralAction D) χ (ofAdd ξ) = κ.val (ofAdd (extC x)) := by
        change onCoinvariants (integralAction D) χ (ofAdd ξ.val) = _
        rw [← hx]
        exact hχ x
      rw [← ht']
      exact hcup (finiteInvariant L P M) a ha' e (he a rfl) b hb ξ z hez
    obtain ⟨d, hd, _⟩ := (torusDuality L M T hT).1.2.2.2
    exact ((hd κ y _).mpr hv').symm.trans ((hd κ y _).mpr hv)
  · obtain ⟨c, hc, hec, hsc⟩ := hs' z
    refine ⟨c, hc, hsc.symm.trans hy, fun g => ?_⟩
    rw [hec]
    exact (congrArg (fun t : A ⊗[ULift.{u} ℤ] D => GaloisPoint.relativeExtend L P M T.toGrp
      (coefficientEvaluation L P T t).toMul) (congrFun hz (g.restrictNormal P))).trans
        (relative_norm L P M T a x g)

end Langlands.Stabilization.Elliptic.TorusTransfer
