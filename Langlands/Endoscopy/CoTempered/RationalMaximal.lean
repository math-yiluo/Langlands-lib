import Langlands.Endoscopy.CoTempered.RationalTransport
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient

/-! # Normalized comparisons in literal and conjugate standard Levi coordinates -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep
open WeylBranchPieces

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E] {P : Subgroup G}

/-- The correction by the inner action is natural for all equivariant maps. -/
def RationalRealization.innerNatIso {H : Type u} [Group H] [TopologicalSpace H]
    (e e' : H ≃ₜ* G) (x : H) (hx : ∀ y, e' y = e (x * y * x⁻¹)) :
    pullbackFunctor.{u,u,v} e' ≅ pullbackFunctor e :=
  NatIso.ofComponents (innerIso e e' x hx) (fun {A B} f => by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    exact (Representation.IntertwiningMap.isIntertwining _ _ (hom f) (e x⁻¹) z).symm)

/-- The external tensor on the concrete Levi, in the coordinates used by `Occurs`. -/
abbrev ClassicalLevi.tensorAction (L : ClassicalLevi E P)
    (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E)) (σ : SmoothRep.{0,u,v} ℂ L.H) :=
  (Representation.tprod (ρ.representation.comp (MonoidHom.fst _ L.H))
    (σ.representation.comp (MonoidHom.snd (GeneralLinear L.k E) _))).comp L.equiv.toMonoidHom

namespace ClassicalLevi.RationalData
variable {L : ClassicalLevi E P} {D : RationalRealization F G} (R : L.RationalData D)
local instance : T2Space F := BruhatTits.localField_t2Space F

abbrev pointDecomp := RepresentedParabolic.isSemidirectDecomposition_pointImage R.p R.l R.r
  R.hp.isClosedSubgroup R.hr R.hmul
abbrev pointClosed := RepresentedParabolic.isClosed_pointImage_comp R.p R.r
  R.hp.isClosedSubgroup R.hr.1.isClosedSubgroup
abbrev pointJacquet := RepresentedParabolic.jacquetFunctor.{u,v} R.p R.l R.r R.hp R.hr R.hl R.hmul
abbrev pointInduction := RepresentedParabolic.inductionFunctor.{u,v} R.p R.l R.r R.hp R.hr R.hl R.hmul
abbrev standardJacquet := jacquetFunctor.{u,v} (D.rationalDecomp R.J) (D.rationalClosed R.J)
abbrev standardInduction := normalizedInductionFunctor.{u,v} (D.rationalDecomp R.J) (D.rationalClosed R.J)

/-- Occurrence in the literal point-image Jacquet module. -/
abbrev PointOccurs (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,v} ℂ L.H) : Prop :=
  let τ := (L.tensorAction ρ σ).comp R.pointEquiv.toMonoidHom
  Representation.IsIrreducible τ ∧ IsSubquotient (R.pointJacquet.obj (D.rep π)).representation τ

/-- Occurrence on the standard Levi after conjugating its coordinates. -/
abbrev StandardOccurs (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,v} ℂ L.H) : Prop :=
  let τ := (L.tensorAction ρ σ).comp R.standardEquiv.toMonoidHom
  Representation.IsIrreducible τ ∧ IsSubquotient (R.standardJacquet.obj (D.rep π)).representation τ

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

def pointJacquetIso : jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.pointEquiv ≅
    pullbackFunctor D.equiv ⋙ R.pointJacquet :=
  GroupTransport.jacquetIso L.decomp R.pointDecomp D.equiv R.pointM R.pointU L.closed R.pointClosed

def pointInductionIso : normalizedInductionFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor D.equiv ≅
    pullbackFunctor R.pointEquiv ⋙ R.pointInduction :=
  GroupTransport.inductionIso L.decomp R.pointDecomp D.equiv R.pointP R.pointM R.pointU
    L.closed R.pointClosed

def standardJacquetIso : jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.standardEquiv ≅
    pullbackFunctor D.equiv ⋙ R.standardJacquet :=
  GroupTransport.jacquetIso L.decomp (D.rationalDecomp R.J) (D.conjugated R.x)
    R.standardM R.standardU L.closed (D.rationalClosed R.J) ≪≫
  Functor.isoWhiskerRight (RationalRealization.innerNatIso D.equiv (D.conjugated R.x) R.x
    (fun _ => rfl)) R.standardJacquet

def standardInductionIso : normalizedInductionFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor D.equiv ≅
    pullbackFunctor R.standardEquiv ⋙ R.standardInduction :=
  Functor.isoWhiskerLeft (normalizedInductionFunctor L.decomp L.closed)
    (RationalRealization.innerNatIso D.equiv (D.conjugated R.x) R.x (fun _ => rfl)).symm ≪≫
  GroupTransport.inductionIso L.decomp (D.rationalDecomp R.J) (D.conjugated R.x)
    R.standardP R.standardM R.standardU L.closed (D.rationalClosed R.J)

end ClassicalLevi.RationalData
end Langlands.Endoscopy.CoTempered
