import Langlands.Endoscopy.Weighted.CentralProjection.HyperspecialTest
import Langlands.Endoscopy.Weighted.CentralProjection.DescentValuation
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Rational.IndependentWeightProductProof

/-! # Positive geometric arguments and both projected hyperspecial units -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module

universe i u v w

variable {E : Type u} [Field E] {T : CommGroupScheme (Spec (CommRingCat.of E))}

-- The reduction calculation is the one for tangent weights in TorusAdjointRootData.
private theorem tangent_fst (χ : characterLattice T) (x : lieKernel T.toGrp E) :
    (Lie.characterValue χ x.val : DualNumber E).fst = 1 := by
  let y := Lie.targetMap (CommGroupScheme.groupHom χ) E x
  have hy : Lie.reduction (Gm (Spec (CommRingCat.of E))).toGrp y.val = 1 := y.property
  have h := Gm.affineUnitsEquiv_naturality (CommRingCat.of E)
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom E E E)) y.val
  change Gm.affineUnitsEquiv _ _ (Lie.reduction (Gm (Spec (CommRingCat.of E))).toGrp y.val) = _ at h
  rw [hy, map_one] at h
  exact (congrArg (fun z : Eˣ => z.val) h).symm

/-- Differentiate the actual geometric characters using the dual-number point. -/
def torusEval (x : lieKernel T.toGrp E) : characterLattice T →+ E where
  toFun χ := (Lie.characterValue χ x.val : DualNumber E).snd
  map_zero' := by rw [Lie.characterValue_zero, Units.val_one, TrivSqZeroExt.snd_one]
  map_add' χ ψ := by
    rw [IndependentWeightProduct.characterValue_add, Units.val_mul, TrivSqZeroExt.snd_mul,
      tangent_fst, tangent_fst, MulOpposite.op_one, one_smul, one_smul, add_comm]

/-- All induced projections with a common geometric torus and integral model coordinates
retain the unit test, including for arbitrary translates on the covering Lie algebra. -/
def RetainsUnit [ValuativeRel E] {X : Type v} [AddCommGroup X] (x : X →+ E) : Prop :=
  ∀ {R : CommRingCat.{u}} {F S : Type u} [Field F] [CommRing S]
    [Algebra R F] [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    (f : F →ₐ[R] E), Valuation.Integers ((valuation E).comap f.toRingHom) R →
    Valuation.Integers (valuation E) S →
    ∀ (G C : GroupScheme (Spec R)) [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
      (j : C ⟶ G) (D : BasedDatum.{i,v,v}) (e : D.X ≃+ X)
      (c : CotangentGenerators G S D.X D.I)
      (b : CotangentGenerators C S (Dual ℤ (corootLattice D)) D.I),
      CoverCoordinates D f c b j →
      ∀ (z : Additive (lieKernel G F)) (a : CenterTangent D E) (d : CoverTangent D E),
        Splits (centralPull D) (x.comp e.toAddMonoidHom) a d → CenterCoordinates D f c z a →
        Positive a ∧ Positive d ∧ z ∈ modelLattice G F ∧
        modelLattice C F = (modelLattice G F).comap (Lie.targetMapLinear j F).toAddMonoidHom ∧
        ∀ y : Additive (lieKernel C F),
          z + Lie.targetMapLinear j F y ∈ modelLattice G F ↔ y ∈ modelLattice C F

/-- The geometric character differential is functorial. Positivity at the original
argument of the descent implies retention of the unit for both projection families. -/
def ProjectedUnitStatement : Prop :=
  ∀ {E : Type u} [Field E] (T : CommGroupScheme (Spec (CommRingCat.of E))) (x : lieKernel T.toGrp E),
    (∀ (U : CommGroupScheme (Spec (CommRingCat.of E))) (j : T ⟶ U) (χ : characterLattice U),
      torusEval (Lie.targetMap (CommGroupScheme.groupHom j) E x) χ = torusEval x (j ≫ χ)) ∧
    ∀ [ValuativeRel E] (p : ℕ) [CharP (IsLocalRing.ResidueField (valuation E).integer) p],
      p.Prime → (∀ χ : characterLattice T, valuation E (Lie.characterValue χ x.val : DualNumber E).snd < 1) →
      ∀ {Y : Type v} {Γ : Type w} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
        [Group Γ] [Finite Γ] (ρ : Representation ℤ Γ Y), Function.Injective ρ →
        finrank ℤ Y + 1 < p →
        ∀ (M G H : BasedDatum.{i,v,v}) (eT : M.X ≃+ characterLattice T)
          (eM : ρ.dual.invariants ≃+ M.X) (eG : Dual ℤ ρ.invariants ≃+ G.X)
          (eH : H.X ≃+ Dual ℤ (corootLattice G)) (g : G.X →+ E)
          (z : CenterTangent G E) (d : CoverTangent G E),
          let m := (torusEval x).comp eT.toAddMonoidHom
          m.comp eM.toAddMonoidHom = (g.comp eG.toAddMonoidHom).comp (fixedPull ρ) →
          Splits (centralPull G) g z d →
          RetainsUnit.{i} m ∧ RetainsUnit.{i} (d.comp eH.toAddMonoidHom)

end Langlands.Endoscopy.Weighted.CentralProjection
