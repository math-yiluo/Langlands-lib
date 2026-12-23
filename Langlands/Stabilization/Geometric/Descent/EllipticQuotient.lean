import Langlands.Stabilization.Geometric.Descent.CocharacterLift
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatio
import Langlands.Stabilization.Geometric.Descent.QuotientLevels
import Langlands.GroupScheme.Rational.CentralQuotientCenter
import Langlands.GroupScheme.Reductive.MultiplicativeTypePreimageCentrality
import Langlands.GroupScheme.Reductive.ConnectedFibreLocusFibres
import Langlands.GroupScheme.Torus.ConnectedQuotientCommutative
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType

/-! # Ellipticity through a central quotient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.SubgroupPreimage

variable {F : Type u} [Field F]
    {G H Q : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- Every rational cocharacter central in the subgroup is central in the ambient group. -/
def CentralCocharactersIn (j : H ⟶ Q) : Prop :=
  ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ H, IsCentral ν → IsCentral (ν ≫ j)

theorem CentralCocharactersIn.iso {j : H ⟶ Q} (hj : CentralCocharactersIn j)
    (e : G ≅ H) : CentralCocharactersIn (e.hom ≫ j) := by
  intro ν hν
  rw [← Category.assoc]
  exact hj _ (hν.comp_iso e)

namespace CentralQuotient

/-- Centrality of a cocharacter can be tested after projecting along an induced
central kernel. The source need only be connected, affine and locally of finite type. -/
theorem central_iff [ConnectedSpace G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hz : IsInducedTorus Z) (hi : IsClosedSubgroup i) (hc : IsCentral i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    IsCentral ν ↔ IsCentral (ν ≫ q) := by
  let := hq.1
  let := hq.2.1
  refine ⟨fun hν => hν.comp_flat_surjective q, ?_⟩
  intro he
  have : GeometricallyConnected G.X.hom := geometricallyConnected_of_connectedSpace F G
  have hd : MultiplicativeTypePreimageCentral.Hyp i q (ν ≫ q)
      (SubgroupPreimage.inclusion q (ν ≫ q)) :=
    ⟨hi.mono_overHom, hc, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, he, range_inclusion _ _⟩
  have ht := hd.isCentral hz.isTorus.isRelativeTorus.isMultiplicativeType
    isSplitTorus_gm.isTorus.isRelativeTorus.isMultiplicativeType
  let l : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ groupScheme q (ν ≫ q) :=
    pullback.lift ν (𝟙 _) (Category.id_comp _).symm
  have hl : l ≫ SubgroupPreimage.inclusion q (ν ≫ q) = ν := pullback.lift_fst _ _ _
  exact hl ▸ ht.comp l

variable (h : CentralQuotient i q)

include h in
theorem cocharacter_central_iff (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    IsCentral ν ↔ IsCentral (ν ≫ q) := by
  let := h.source.isAffineHom
  let := h.source.smooth
  let := h.source.connectedSpace
  exact central_iff h.induced h.closed h.central h.quotient ν

include h in
theorem centralCocharactersIn_preimage_iff [CharZero F] (j : H ⟶ Q) (hj : IsClosedSubgroup j)
    [ConnectedSpace (groupScheme q j).X.left] :
    CentralCocharactersIn (SubgroupPreimage.inclusion q j) ↔ CentralCocharactersIn j := by
  let := h.source.isAffineHom
  let := h.source.smooth
  let := hj.mono_overHom
  let := h.closed.mono_overHom
  let := SubgroupPreimage.isAffineHom q j hj
  have : IsClosedImmersion (SubgroupPreimage.inclusion q j).hom.hom.left :=
    SubgroupPreimage.isClosedSubgroup q j hj
  have : LocallyOfFiniteType (SubgroupPreimage.inclusion q j).hom.hom.left := inferInstance
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have : LocallyOfFiniteType (groupScheme q j).X.hom := by
    rw [← Over.w (SubgroupPreimage.inclusion q j).hom.hom]
    infer_instance
  have hp := central_iff h.induced
    (isClosedSubgroup_quotientKernelInclusion q j i h.quotient h.closed hj)
    (isCentral_quotientKernelInclusion q j i h.quotient h.central)
    (isFppfQuotient_projection_of_kernel q j i h.quotient)
  have he : SubgroupPreimage.inclusion q j ≫ q = projection q j ≫ j :=
    subgroupIntersection_condition q j
  constructor
  · intro hP ν hν
    obtain ⟨m, lam, hm, hl⟩ := h.exists_cocharacter_lift (ν ≫ j)
    let a := CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of F)) m)
    have e : lam ≫ q = (a ≫ ν) ≫ j := hl.trans (Category.assoc _ _ _).symm
    let b : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ groupScheme q j := pullback.lift lam (a ≫ ν) e
    have eb : b ≫ projection q j = a ≫ ν := pullback.lift_snd _ _ _
    have hb := (hp b).mpr (eb.symm ▸ hν.comp a)
    have hc := (h.cocharacter_central_iff _).mp (hP b hb)
    rw [Category.assoc, he, ← Category.assoc, eb, Category.assoc] at hc
    exact central_of_power hm hc
  · intro hQ ν hν
    apply (h.cocharacter_central_iff _).mpr
    rw [Category.assoc, he, ← Category.assoc]
    exact hQ _ ((hp ν).mp hν)

include h in
theorem isElliptic_iff_of_range [CharZero F] (x : rationalPoints G)
    (hr : SubgroupFunctor.range (neutralι h.source x) =
      SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q)) :
    IsElliptic h.source x ↔ IsElliptic h.target (rationalPoints.map q x) := by
  let y := rationalPoints.map q x
  let A := SubgroupFunctor.range (neutralι h.source x)
  have hn : A.IsRepresentedBy (neutralι h.source x) :=
    ⟨(neutralι_closed h.source x).mono_overHom, rfl⟩
  have hd : A.IsRepresentedBy (descendantι h.target y q) :=
    ⟨(descendantι_closed _ _ _).mono_overHom, hr.symm⟩
  have : ConnectedSpace (descendant h.target y q).X.left :=
    ConnectedFibreLocus.connectedSpace_of_iso (hn.isoOfIsRepresentedBy hd)
  change CentralCocharactersIn (neutralι h.source x) ↔ CentralCocharactersIn (neutralι h.target y)
  rw [← h.centralCocharactersIn_preimage_iff _ (neutralι_closed h.target y)]
  constructor
  · intro hc
    have ht := hc.iso (hd.isoOfIsRepresentedBy hn)
    rw [hd.isoOfIsRepresentedBy_hom_comp hn] at ht
    exact ht
  · intro hc
    have ht := CentralCocharactersIn.iso (j := descendantι h.target y q) hc
      (hn.isoOfIsRepresentedBy hd)
    rw [hn.isoOfIsRepresentedBy_hom_comp hd] at ht
    exact ht

include h in
theorem isElliptic_iff [CharZero F] (hcomp : RationalComponentRatioStatement.{u})
    (x : rationalPoints G) :
    IsElliptic h.source x ↔ IsElliptic h.target (rationalPoints.map q x) :=
  h.isElliptic_iff_of_range x (hcomp F Z G Q i q h x).1

open Global Filter

include h in
theorem invariantWeight_eq_of_bounded [NumberField F] (hcomp : RationalComponentRatioStatement.{u})
    {S : Finset (Place F)} {K : Levels G} {s : rationalPoints G}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (hs : BoundedOutside S s)
    (hint : ∀ᶠ v in cofinite, localSection (rationalPoints.map q s) v ∈ quotientLevels q K v) :
    invariantWeight h.source S K s =
      invariantWeight h.target S (quotientLevels q K) (rationalPoints.map q s) :=
  h.invariantWeight_eq hS hK hs hint (h.isElliptic_iff hcomp s)

end CentralQuotient

end Langlands.Stabilization.Geometric.Descent
