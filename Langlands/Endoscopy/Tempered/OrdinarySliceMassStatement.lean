import Langlands.Endoscopy.Tempered.OrdinaryCartanMassStatement
import Langlands.Endoscopy.Tempered.FactorDilationStatement
import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Constant regular slice coefficients for both projected rows -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe i₁ i₂ o₁ o₂ d₁ d₂

/-- The stabilizer mass in intrinsic Cartan coordinates, together with the
regular slices obtained when arbitrary extra weights are applied after
multiplication by the square root discriminant and the mass. -/
def KernelRows.MassSlices {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (X : OrbitRow P.dg.val (Space G)) (u : Space G → rationalPoints G)
    {I : Type i₁} {O : Type o₁} (D : CharacterGerm.{i₁,0,o₁,d₁} I (Space G) O)
    (s : Fˣ) (J : O → Fin X.count) (m : Fin X.count → ℂ) : Prop :=
  (∀ j, m j ≠ 0 ∧ (X.term j).FrameMass u (Cartan G (X.term j).x).subtype
    (P.dZ (X.term j).x) (m j)) ∧
  ∀ w : Fin X.count → ℂ, (X.withWeights (fun j =>
    (lieDiscriminantFactor F (X.term j).x : ℂ) * m j * w j)).RegularSlices D s (fun a => w (J a))

set_option maxHeartbeats 2600000 in
/-- The masses are constant separately on each projected stable class.
Their inverses give the slice coefficients of the original factor rows. -/
def OrdinarySliceMassStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {G H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {ψ : UnitaryAdditiveCharacter F} {C : OrdinaryContext K G G H}
    (P : Kernel G ψ) (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (hc : C.Compatible P P Q) (ha : LieTrace.Converges A) (hb : LieTrace.Converges B),
    IsConnectedReductive L → IsConnectedReductive R →
    CompactNormalized P.measures → CompactNormalized Q.measures →
    CompactNormalized A.measures → CompactNormalized B.measures →
    ∀ (p : H ⟶ L) (q : H ⟶ R), (∀ X : Over (Spec (CommRingCat.of F)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    ∀ e : Space H ≃L[F] (Space L × Space R),
    (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) →
    Q.dg.val.map (fun g => (rationalPoints.map p g, rationalPoints.map q g)) =
      A.dg.val.prod B.dg.val →
    (∀ x y, prodBilinForm A.pairing.form B.pairing.form (e x) (e y) = Q.pairing.form x y) →
    ∀ {E : OrdinaryData G H}, OrdinaryGeometry C E →
    ∀ (hX : ∀ i j, Regular G ((ordinarySource K E).point i j))
      (hY : ∀ i j, Regular L ((factorLeft K E e).point i j))
      (hZ : ∀ i j, Regular R ((factorRight K E e).point i j))
      (u : OpenPartialHomeomorph (Space G) (rationalPoints G))
      (v : OpenPartialHomeomorph (Space L) (rationalPoints L))
      (w : OpenPartialHomeomorph (Space R) (rationalPoints R)),
    0 ∈ u.source → (∀ z ∈ u.source, IsLieExponential G z (u z)) →
    0 ∈ v.source → (∀ z ∈ v.source, IsLieExponential L z (v z)) →
    0 ∈ w.source → (∀ z ∈ w.source, IsLieExponential R z (w z)) →
    ∀ (i : FactorIndex K E e) (j : Fin i.1.X.n) (m : ℂ),
    let X := rows P hc.1.converges (ordinarySource K E) hX i.1
    let Y := rows A ha (factorLeft K E e) hY i
    let Z := rows B hb (factorRight K E e) hZ i
    (X.term j).FrameMass u (Cartan G (i.1.X.point j)).subtype (P.dZ (i.1.X.point j)) m →
    ∀ (s : Fˣ) {I₁ : Type i₁} {I₂ : Type i₂} {O₁ : Type o₁} {O₂ : Type o₂}
      (D₁ : CharacterGerm.{i₁,0,o₁,d₁} I₁ (Space L) O₁)
      (D₂ : CharacterGerm.{i₂,0,o₂,d₂} I₂ (Space R) O₂)
      (J₁ : O₁ → Fin Y.count) (J₂ : O₂ → Fin Z.count) (b : Fin Y.count → ℂ) (c : Fin Z.count → ℂ),
    MassSlices A Y v D₁ s J₁ b → MassSlices B Z w D₂ s J₂ c →
    ∃ b₁ b₂ : ℂ, m = b₁ * b₂ ∧ (∀ k, b k = b₁) ∧ (∀ k, c k = b₂) ∧
      Y.RegularSlices D₁ s (fun _ => 1 / b₁) ∧ Z.RegularSlices D₂ s (fun _ => 1 / b₂)

end Langlands.Endoscopy.Tempered
