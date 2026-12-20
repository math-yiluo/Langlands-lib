import Langlands.Endoscopy.CoTempered.PacketStage

/-! # Recovering paths from induction in stages -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates
open scoped TensorProduct

universe u v w i g r o k n m a

variable {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}

namespace Presentation

/-- The final packet is multiplicity free, with distinct labels represented
by disjoint irreducibles. The top induction has projections giving its sum. -/
def Separated (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t) : Prop :=
  T.packet.MultiplicityFree ∧
    (∀ x y : T.Irr, x ≠ y → ∀ f : (T.model x).representation.IntertwiningMap
      (T.model y).representation, f = 0) ∧
    ∀ d : S.packet.Occ, let c := S.packet.label d
      ∃ π : ∀ b, (D.ind c).act.IntertwiningMap (T.model (D.data.label c b)).representation,
        ∀ f, ∑ b, D.emb c b (π b f) = f

end Presentation

variable (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1))
    (I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t)
    (O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1)

/-- An inclusion of normalized inductions, compatible with evaluation and
with a specified pair of operators. -/
structure StageInclusion {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P Q : Inducing.{g,r} G)
    (U : Type r) [AddCommGroup U] [Module ℂ U]
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (view : P.Sec →ₗ[ℂ] (G → U ⊗[ℂ] Y)) (e : X →ₗ[ℂ] Y)
    (a : Module.End ℂ P.Sec) (b : Module.End ℂ Q.Sec) where
  value : Q.levi ≃ₗ[ℂ] U ⊗[ℂ] X
  incl : Q.act.IntertwiningMap P.act
  injective : Function.Injective incl
  values : ∀ f g, view (incl f) g = TensorProduct.map LinearMap.id e (value (f.1.1 g))
  last : ∀ f, a (incl f) = incl (b f)

set_option maxHeartbeats 900000 in
/-- The transitivity map and the two operator descents before identifying
any final irreducible summand of the direct induction. -/
structure StageMaps where
  keep : ∀ j, I.block j = D.block j.castSucc
  last : O.block 0 = D.block (Fin.last t)
  gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (E.C.dim (O.block 0)) E.E)
  view : ∀ d : S.packet.Occ, (D.ind (S.packet.label d)).Sec →ₗ[ℂ]
    (T.G → gl ⊗[ℂ] (I.ind (S.packet.label d)).Sec)
  faithful : ∀ d, Function.Injective (view d)
  descend : ∀ d (j : Fin t) f g,
    view d (D.op (S.packet.label d) (D.refl j.castSucc) f) g =
      TensorProduct.map LinearMap.id (I.op (S.packet.label d) (I.refl j)) (view d f g)
  outer : ∀ j : I.data.Occ,
    let d := S.packet.label j.1
    let x := M.packet.label (I.data.matchOcc j)
    StageInclusion (D.ind d) (O.ind x) gl (view j.1) (I.emb d j.2).toLinearMap
      (D.op d (D.refl (Fin.last t))) (O.op x (O.refl 0))

/-- Multiplicity-freeness supplies separation for the actual packet stage.
For any separated top presentation the stage maps recover all the paths,
including the factorization through the outer summand. -/
def StagePathsStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {F : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : F.Operators) {x : Key K} (p : B.Presentation x) (A : PacketCoordinates B)
    (L : A.Row p.residual) (M : A.Row x) (T : Action R p) (J : LiftData L M T)
    (H : BlockData A p) (N : p.Counts) (S : R.Splitting p N),
      (B.packet x).MultiplicityFree → (J.stage N H S).Separated) ∧
  ∀ {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1))
    (I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t)
    (O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1),
    D.Separated → O.Restriction → StageMaps D I O → Nonempty (Stages D I O)

end Langlands.Endoscopy.CoTempered
