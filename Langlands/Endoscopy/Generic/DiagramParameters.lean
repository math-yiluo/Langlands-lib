import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Parametrization of ordinary pairs by finitely many torus diagrams -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

/-- A triple of regular Lie elements in the three fixed tori of a diagram,
related by its two given torus identifications. -/
structure ToralTriple {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {v w} (d : C.Diagram v w)
    (y : Space H) (x : Space G) (z : Space S) where
  u : lieKernel d.X.T.toGrp F
  t : lieKernel d.target.Y.T.toGrp F
  s : lieKernel d.target.Z.T.toGrp F
  source : Lie.targetMap d.X.i F u = x.toMul
  target : Lie.targetMap d.target.Y.i F t = y.toMul
  middle : Lie.targetMap d.target.Z.i F s = z.toMul
  inner : Lie.targetMap (CommGroupScheme.groupHom d.b.hom) F u = s
  admissible : Lie.targetMap (CommGroupScheme.groupHom d.target.a.hom) F t = s
  rx : Regular G x
  ry : Regular H y
  rz : Regular S z

/-- All regular triples on a fixed diagram give diagrams. A finite family
suffices to test the image relation on ordinary rows, with the same factor
after rational conjugation when the kernel comparison holds. -/
def DiagramParametersStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H →
    (∀ {v w} (d : C.Diagram v w) {y x z}, ToralTriple d y x z → Nonempty (C.Diagram y x)) ∧
    ∃ (n : ℕ) (d : Fin n → Σ y x, C.Diagram y x),
      (∀ y x (e : C.Diagram y x), ∃ (i : Fin n) (g : rationalPoints G) (h : rationalPoints H)
        (k : rationalPoints S), Nonempty (ToralTriple (d i).2.2 (h • y) (g • x) (k • e.z))) ∧
      ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
        OrdinaryGeometry C D → P.IsKernel → OrdinaryComparison K D P Q →
        ∀ y ∈ D.rows, ∀ x,
          (D.image y x ↔ ∃ (i : Fin n) (g : rationalPoints G) (h : rationalPoints H) (z : Space S),
            Nonempty (ToralTriple (d i).2.2 (h • y) (g • x) z)) ∧
          ∀ (g : rationalPoints G) (h : rationalPoints H), D.Δ (h • y) (g • x) = D.Δ y x


end Langlands.Endoscopy.Generic
