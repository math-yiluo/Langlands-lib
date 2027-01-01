import Langlands.Endoscopy.Weighted.DiagramTorusComponents
import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsion

/-! # Central representatives for the components of the twisted torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme CharZeroLocalField LocalGalois.Separable Weighted

universe u v

/-- Waldspurger §5.6 and §5.7(3) in the stable maximal torus of an
unramified diagram. The same component map works on the fixed torus,
the fixed central prime-to-residue-characteristic points and `I`. -/
def TwistedComponentsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    D.HasPinning →
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ {Z : DiagramCentralCocycle D} {X : Type v}
      {B : TwistedSpace (D.G.affinePoints A) X} {O : DiagramOrigin Z B}
      {ε : D.H.affinePoints A} (Q : DiagramUnramified O ε),
    let T := Q.point.twist
    let H := (affinePointsTarget Q.pair.S.toGrp Q.pair.s A).range ⊓ B.centralizer T.base
    let w := affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) A
    let L := twistCenter (B.ad T.base).toMonoidHom
    let K := unramifiedUnit D.M
    L ≤ H ∧ H ≤ T.I ∧ H ⊓ T.N = w.range ∧
    w.range ⊓ K = (unramifiedUnit Q.torus.Q).map w ∧
    (∀ z ∈ L, DiagramTorsion (residueChar F) z →
      z ∈ K ∧ ∀ τ : separableInertia F, τ.val • z = z) ∧
    ∃ (C : Type u) (_ : CommGroup C), Finite C ∧
      ∃ q : T.I →* C, Function.Surjective q ∧ q.ker.map T.I.subtype = T.N ∧
      ∀ c : C, ∃ z : T.I, q z = c ∧ z.val ∈ L ∧ DiagramTorsion (residueChar F) z.val

end Langlands.Endoscopy.Transfer.UnitLemma
