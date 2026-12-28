import Langlands.Endoscopy.Weighted.LocalOrbitSection

/-! # Geometric inputs to the comparison over a Laurent disc -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel _root_.CategoryTheory.MonObj
open ToralTwist

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra RelativeVector.affine

local notation "BC" k => CommGroupScheme.baseChange
  (algebraBaseMap (LaurentSeries k) (SeparableClosure (LaurentSeries k)))

/-- A chart giving the Weyl twist of the Galois action and the corresponding
rationality law of a toral point identifies the torus with the cameral torus
at the indicated lift of a regular field parameter. -/
def LaurentCameralStatement : Prop :=
  ∀ {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut)
    (k : Type) [Field k] [Finite k], GoodCharacteristic k D.base →
    ∀ (π : UnramifiedQuotient (LaurentSeries k) Γ)
      (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[LaurentSeries k])) Γ)
      (q : P.F.obj (op (geometricTest (laurentPoint k) (SeparableClosure (LaurentSeries k))))),
      (∀ τ, P.F.map (LocalModel.galoisOver τ).op q =
        P.act q (LocallyConstant.const _ (π.proj τ))) →
    ∀ (M : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P σ) (W : M.Weyl)
      (X : ToralPoint D (SeparableClosure (LaurentSeries k)))
      (c : Over.mk (laurentPoint k) ⟶ M.base.bundle)
      (hc : M.space.chart q (toralPointMorphism X) ≫ M.cover =
        geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k)) ≫ c),
      c.left ⁻¹ᵁ M.regular = ⊤ →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (LaurentSeries k))))
      (_ : IsTorus T.toGrp) (d : D.X ≃ₗ[ℤ] geometricCharacters T),
      ToralChart Set.univ σ π.proj X d →
    ∃ (J : CameralTorus W c) (L : chartAt J ⟨q, M.space.chart q (toralPointMorphism X)⟩ hc)
      (φ : T ≅ J.group), L.char = d.trans (chartPullback ((BC k).mapIso φ.symm))

/-- Construct the full Levi family with the identity embedding. Provide a
pinned description of the model and an integral characteristic with regular
generic fibre for the section attached to each chart. These conditions
precede the choice of Haar measure. -/
def LaurentPinnedStatement : Prop :=
  ∀ {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut)
    (h : IsLevi D σ Set.univ) (k : Type) [Field k] [Finite k], GoodCharacteristic k D.base →
    (∀ g, (σ g).indexEquiv '' D.simple = D.simple) →
    ∀ (π : UnramifiedQuotient (LaurentSeries k) Γ) {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
      (R : InducedDiagram (trivial h)) (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries k) p],
      GroupGoodAt D σ p → ¬ p ∣ Nat.card Γ →
      ∀ (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[LaurentSeries k])) Γ)
        (q : P.F.obj (op (geometricTest (laurentPoint k) (SeparableClosure (LaurentSeries k))))),
        (∀ τ, P.F.map (LocalModel.galoisOver τ).op q =
          P.act q (LocallyConstant.const _ (π.proj τ))) →
      ∀ (M : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P σ),
      ∃ U : StableLieFamily h π e, U.A = R ∧ U.Unramified ∧
        let A := U.Ci (full h)
        (∃ g : A.M = A.G, A.i = eqToHom g) ∧
        ∃ (I : RelativeVector A.B.group) (Z : RelativeVector A.G),
        ∀ (b : IntegralRegularParameter π σ Set.univ)
          (X : ToralPoint D (SeparableClosure (LaurentSeries k))) (_ : U.Chart b.val X),
          let x := targetMapLinear A.i (LaurentSeries k)
            ((U.Ui (full h)).y (U.parameter b.val (full h)))
          ∃ (section₀ : Over.mk (𝟙 (Spec (CommRingCat.of ↥𝒪[LaurentSeries k]))) ⟶ M.base.bundle)
            (c : Over.mk (laurentPoint k) ⟶ M.base.bundle),
            M.space.chart q (toralPointMorphism X) ≫ M.cover =
              geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k)) ≫ c ∧
            c.left = laurentPoint k ≫ section₀.left ∧ c.left ⁻¹ᵁ M.regular = ⊤ ∧
            ∀ (W : M.Weyl) (J : CameralTorus W c)
              (j : (J.group.toGrp : GroupScheme (Spec (CommRingCat.of (LaurentSeries k)))) ≅
                fibreGroup Z.adjointAction (lieSectionEquiv Z x))
              (hf : LieSection.FiniteClasses Z x),
              Nonempty (PinnedOrbit M (LieSection.ofTangent A.redG A.B I Z x j hf))

/-- Separate the geometry of the pinned family and the comparison of character
lattices from the orbital integral calculation. -/
def LaurentHalfReductionStatement : Prop :=
  LaurentPinnedStatement → LaurentCameralStatement → LaurentHalfStatement

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
