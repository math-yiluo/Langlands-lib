import Langlands.Endoscopy.Weighted.DiagramUnramifiedTori
import Langlands.Endoscopy.Weighted.FixedTorusCentralizer

/-! # The neutral fixed torus in an unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField LocalGalois.Separable

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A geometric cocharacter fixed by the automorphism and regular in the
ambient group. Regularity is expressed on all test schemes. -/
def HasFixedRegularDirection (s : S.toGrp ⟶ G) (β : Aut S.toGrp) : Prop :=
  let f := algebraBaseMap F (SeparableClosure F)
  let sK := (GroupScheme.baseChange f).map s
  ∃ ν : cocharacterLattice ((CommGroupScheme.baseChange f).obj S),
    CommGroupScheme.groupHom ν ≫ (GroupScheme.baseChange f).map β.asIso.hom =
      CommGroupScheme.groupHom ν ∧
    (torusCentralizer (CommGroupScheme.groupHom ν ≫ sK)).IsRepresentedBy sK

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : GroupScheme (Spec (CommRingCat.of F))}

/-- The two inclusions of the neutral fixed torus `W` of `S`, with a
single integral model for all intersections. -/
structure DiagramFixedSubtorus (i : D ⟶ G) (s : S.toGrp ⟶ G) (β : Aut S.toGrp)
    (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F D)
    (P : IntegralModel ↥𝒪[F] F S.toGrp) where
  W : CommGroupScheme (Spec (CommRingCat.of F))
  w : W.toGrp ⟶ S.toGrp
  a : W.toGrp ⟶ D
  fixed : IsConnectedFixed β w
  square : a ≫ i = w ≫ s
  maximal : IsMaximalTorus a
  centralizer : (torusCentralizer (w ≫ s)).IsRepresentedBy s
  Q : IntegralModel ↥𝒪[F] F W.toGrp
  modelS : IsIntersectedModel w Q P
  modelD : IsIntersectedModel a Q N
  modelG : IsIntersectedModel (w ≫ s) Q M
  unr : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj W.toGrp)

/-- A stable maximal torus with a fixed regular direction gives a maximal
torus of the neutral fixed group and is recovered as its centralizer. -/
def DiagramFixedSubtorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    ∀ (α : Aut G), DiagramTorsion (residueChar F) α →
    (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G)
      (N : IntegralModel ↥𝒪[F] F D), IsConnectedFixed α i → IsIntersectedModel i N M →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ G)
      (P : IntegralModel ↥𝒪[F] F S.toGrp) (β : Aut S.toGrp),
    IsMaximalTorus s → IsIntersectedModel s P M →
    s ≫ α.asIso.hom = β.asIso.hom ≫ s → HasFixedRegularDirection s β →
    Nonempty (DiagramFixedSubtorus i s β M N P)

end Langlands.Endoscopy.Weighted
