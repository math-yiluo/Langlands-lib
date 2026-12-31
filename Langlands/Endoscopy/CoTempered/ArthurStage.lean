import Langlands.Endoscopy.CoTempered.ArthurPacketModels
import Langlands.Endoscopy.CoTempered.ArthurOuter
import Langlands.Endoscopy.CoTempered.StageEmbedding

/-! # Induction in stages from the regular Arthur models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
open scoped TensorProduct

universe u v w i g r o k n m

set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

/-- Outer comparison data before constructing the inclusion of sections. -/
structure ArthurAction.OuterGeometry {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {U U' : Type (max g r)} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    {a : Module.End ℂ U} {b : Module.End ℂ U'}
    (X : ArthurAction.{g,r,max g r} G a) (Y : ArthurAction.{g,r,max g r} G b)
    (e : Y.V →ₗ[ℂ] X.V) where
  compact : X.C.K ≤ Y.C.K
  parabolic : X.D.P ≤ Y.D.P
  direction : ∀ q : X.D.P, X.C.direction (X.D.split.projection q) =
    Y.C.direction (Y.D.split.projection ⟨q, parabolic q.property⟩)
  p : X.D.P
  rep : X.w.rep⁻¹ = p.val * Y.w.rep⁻¹
  radical : Y.D.N ≤ X.D.N
  ι : Y.w.domain → X.w.domain
  quotient : ∀ v : Y.D.N, ι (Quotient.mk _ v) =
    Quotient.mk _ (Subgroup.inclusion radical v)
  matchLine : X.C.MatchesWeyl Y.C ι X.c Y.c
  stable : Y.C.Stable
  extension : ∀ v, X.extension (X.correction p (e v)) = e (Y.extension v)

namespace Presentation

variable {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1)}
    {I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t}
    {O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1}
    (A : D.ArthurModels) (B : I.ArthurModels) (F : O.ArthurModels)

/-- Transport a map of inducing spaces into the coordinates of the last
reflection upstairs and of the single reflection of the outer induction. -/
def outerRead [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G]
    (c : S.Irr) (x : M.Irr) (e : (O.ind x).levi →ₗ[ℂ] (D.ind c).levi) :
    (F.act x (O.refl 0)).V →ₗ[ℂ] (A.act c (D.refl (Fin.last t))).V :=
  (A.coord c (D.refl (Fin.last t))).toLinearMap ∘ₗ e ∘ₗ (F.coord x (O.refl 0)).symm.toLinearMap

/-- A product Levi model of the direct induction, with compatible geometric
and inducing data for each inner reflection and each intermediate summand. -/
structure ArthurStage [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)] where
  gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (E.C.dim (O.block 0)) E.E)
  inner : ∀ c : S.Irr, StageView (D.ind c)
      (gl.representation.comp (⊤ : Subgroup (GeneralLinear (E.C.dim (O.block 0)) E.E)).subtype)
      (twist (I.ind c).half.toMonoidHom (I.ind c).levi.representation)
  [compact : ∀ c : S.Irr, CompactSpace (Induction.LeftQuotient (I.ind c).P)]
  coord : ∀ c : S.Irr, (inner c).Coordinates (ρ := gl) (Q := I.ind c)
  nested : ∀ c : S.Irr, (D.ind c).P ≤ (inner c).Q
  reflect : ∀ (c : S.Irr) (j : Fin t),
    let d := D.refl j.castSucc
    let b := I.refl j
    (A.act c d).Restriction (B.act c b) ((inner c).ambientMoving (ρ := gl) (Q := I.ind c))
      ((inner c).insertion (ρ := gl) (Q := I.ind c) (A.act c d) (B.act c b)
        ((coord c).α.trans (A.coord c d)) (B.coord c b))
  value : ∀ j : I.data.Occ,
    (O.ind (M.packet.label (I.data.matchOcc j))).levi ≃ₗ[ℂ]
      gl ⊗[ℂ] M.model (I.data.label (S.packet.label j.1) j.2)
  compatible : ∀ j : I.data.Occ,
    let c := S.packet.label j.1
    let x := M.packet.label (I.data.matchOcc j)
    (coord c).Compatible (O := O.ind x) (τ := M.model (I.data.label c j.2))
      (I.emb c j.2) (value j)
  outer : ∀ j : I.data.Occ,
    let c := S.packet.label j.1
    let x := M.packet.label (I.data.matchOcc j)
    (A.act c (D.refl (Fin.last t))).OuterGeometry (F.act x (O.refl 0))
      (outerRead A F c x ((coord c).read (O := O.ind x) (τ := M.model (I.data.label c j.2))
        (I.emb c j.2) (value j)))

end Presentation

/-- For a cut with matching blocks, the regular models give both descents
of operators in the transitivity map. -/
def ArthurStageStatement : Prop :=
  ∀ {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1)}
    {I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t}
    {O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1}
    {A : D.ArthurModels} {B : I.ArthurModels} {F : O.ArthurModels}
    [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G] [SecondCountableTopology T.G]
    [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)],
    (∀ j, I.block j = D.block j.castSucc) → O.block 0 = D.block (Fin.last t) →
    Presentation.ArthurStage A B F → Nonempty (StageMaps D I O)

end Langlands.Endoscopy.CoTempered
