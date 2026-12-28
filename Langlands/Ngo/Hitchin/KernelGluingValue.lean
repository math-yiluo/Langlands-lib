import Langlands.Ngo.Hitchin.KernelGluingNatural
import Langlands.Ngo.Hitchin.PicardDiscAffine

/-! # The point of a local kernel associated to a pair on a formal disc -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

attribute [local instance] TwistBaseChange.action

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {J H : CommGroupScheme (family X (Over.mk t)).left}
  (j : J ⟶ H) [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]
  (d : FormalDisc X t) [IsAffineHom ((CommGroupScheme.baseChange d.map).obj J).toGrp.X.hom]
  [IsAffineHom ((CommGroupScheme.baseChange d.map).obj H).toGrp.X.hom]
  [Smooth ((CommGroupScheme.baseChange d.map).obj J).toGrp.X.hom]
  [Smooth ((CommGroupScheme.baseChange d.map).obj H).toGrp.X.hom]
  {Q : GroupScheme (Spec (.of Ω))}
  (P : KernelPresentation
    (picardLaw (k := .of Ω) ((CommGroupScheme.baseChange d.map).obj J).toGrp)
    (mapGroupOfTwists (k := .of Ω) twistedTorsorStatement
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange d.map).map j))) Q)
  (A : CommAlgCat.{u} Ω) (hP : PuncturedIso d A j)

local instance affineDiscGroup {K : CommGroupScheme (family X (Over.mk t)).left}
    [h : IsAffineHom ((CommGroupScheme.baseChange d.map).obj K).toGrp.X.hom] :
    IsAffineHom ((GroupScheme.baseChange d.map).obj K.toGrp).X.hom := h

local instance smoothDiscGroup {K : CommGroupScheme (family X (Over.mk t)).left}
    [h : Smooth ((CommGroupScheme.baseChange d.map).obj K).toGrp.X.hom] :
    Smooth ((GroupScheme.baseChange d.map).obj K.toGrp).X.hom := h

/-- The canonical framed class of a pair belongs to the presented local kernel. -/
theorem mem_local (R : DiscPairs d A j) :
    Quotient.mk _ (discFramed d A j hP R) ∈ Set.range (P.incl A) :=
  (P.range A _).mpr (extendClass_discFramed d A j hP R)

/-- The unique point of the presentation whose image is the canonical framed class. -/
def value (R : DiscPairs d A j) : discTest A ⟶ Q.X :=
  (mem_local j d P A hP R).choose

theorem incl_value (R : DiscPairs d A j) :
    P.incl A (value j d P A hP R) = Quotient.mk _ (discFramed d A j hP R) :=
  (mem_local j d P A hP R).choose_spec

theorem value_eq_iff (R R' : DiscPairs d A j) :
    value j d P A hP R = value j d P A hP R' ↔ Nonempty (R ≅ R') := by
  rw [← (P.injective A).eq_iff, incl_value, incl_value]
  exact ⟨fun h => nonempty_iso_of_rel d A j hP R R' (Quotient.exact h),
    fun ⟨e⟩ => Quotient.sound (discFramed_rel_of_iso d A j hP e)⟩

theorem value_surjective : Function.Surjective (value j d P A hP) := by
  intro z
  obtain ⟨y, hy⟩ := Quotient.exists_rep (P.incl A z)
  have hz := (P.range A (Quotient.mk _ y)).mp ⟨z, hy.symm⟩
  obtain ⟨R, hR⟩ := exists_pair_of_extendClass d A j hP y hz
  refine ⟨R, P.injective A ?_⟩
  exact (incl_value j d P A hP R).trans ((Quotient.sound hR).trans hy)

/-- The local point of a restricted pair depends only on the global isomorphism class. -/
theorem value_restrict_eq {F F' : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)}
    (e : F ≅ F') : value j d P A hP (restrictDisc d A j F) =
      value j d P A hP (restrictDisc d A j F') := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  exact (value_eq_iff j d P A hP _ _).mpr
    ⟨(QuotientObject.pullbackFunctor ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
      ((Over.pullback (famMap X t A)).obj H.X) (d.familyMap A)).mapIso e⟩

/-- A kernel product restricts to multiplication of the corresponding local points. -/
theorem value_mul (R S T : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (h : IsKernelProduct (Over.mk (projection X (Over.mk t))) j R S T) :
    value j d P A hP (restrictDisc d A j T) = value j d P A hP (restrictDisc d A j R) *
      value j d P A hP (restrictDisc d A j S) := by
  obtain ⟨D, hD⟩ := discFramed_product d A j hP R S T h
  let := (picardLaw (k := .of Ω) ((CommGroupScheme.baseChange d.map).obj J).toGrp).group A
  apply P.injective A
  rw [map_mul, incl_value, incl_value, incl_value]
  exact ((Picard.mul_mk (k := CommRingCat.of Ω) twistedTorsorStatement
    (discFramed d A j hP (restrictDisc d A j R)) (discFramed d A j hP (restrictDisc d A j S)) D).trans
      (Quotient.sound hD)).symm

/-- Restriction to a disc commutes on local kernel points with any change of coefficients. -/
theorem value_map {B : CommAlgCat.{u} Ω} (f : A ⟶ B) (hP' : PuncturedIso d B j)
    (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    value j d P B hP' (restrictDisc d B j
      ((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj F)) =
      (algSpec (CommRingCat.of Ω)).map f.op ≫ value j d P A hP (restrictDisc d A j F) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  apply P.injective B
  refine (incl_value j d P B hP' _).trans ?_
  refine Eq.trans ?_ (P.natural f (value j d P A hP (restrictDisc d A j F)))
  rw [incl_value]
  exact (mapGrassmannian_discFramed d f j hP hP' F).symm

end Langlands.Ngo.Hitchin.KernelGluing
