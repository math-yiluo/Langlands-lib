import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.GroupScheme.SubgroupPreimageQuotient
import Langlands.GroupScheme.Torus.CentralExtensionProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.ImageProof
import Langlands.GroupScheme.Torus.RationalCocharacterLift
import Langlands.GroupScheme.Rational.CharacterFpqcProof
import Langlands.GroupScheme.Rational.PolynomialNormImage

/-! # Rational cocharacter lifts through an induced central quotient -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.CentralQuotient

open GroupScheme GroupScheme.SubgroupPreimage

variable {F : Type u} [Field F]
    {G Q : GroupScheme (Spec (CommRingCat.of F))}
    {Z T : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}
    (h : CentralQuotient i q) (j : T.toGrp ⟶ Q) (hT : IsTorus T.toGrp) (hj : IsClosedSubgroup j)

include h hT hj in
theorem preimage_isTorus : IsTorus (groupScheme q j) := by
  let := h.closed.mono_overHom
  let := hj.mono_overHom
  let := h.source.isAffineHom
  let := h.target.isAffineHom
  have : IsAffineHom (q.hom.hom.left ≫ Q.X.hom) := by rw [Over.w]; infer_instance
  have hq : IsAffineHom q.hom.hom.left := IsAffineHom.of_comp _ Q.X.hom
  exact centralTorusExtensionStatement F _ Z (quotientKernelInclusion q j i h.quotient)
    h.induced.isTorus (isClosedSubgroup_quotientKernelInclusion q j i h.quotient h.closed hj)
    (isCentral_quotientKernelInclusion q j i h.quotient h.central) T (projection q j) hT
    (MorphismProperty.of_isPullback (isPullback_scheme q j) hq)
    (isFppfQuotient_projection_of_kernel q j i h.quotient)

/-- The torus above a closed subtorus of the quotient. -/
def preimageTorus (h : CentralQuotient i q) (j : T.toGrp ⟶ Q) (hT : IsTorus T.toGrp)
    (hj : IsClosedSubgroup j) : CommGroupScheme (Spec (CommRingCat.of F)) :=
  { groupScheme q j with comm := (h.preimage_isTorus j hT hj).isCommMonObj }

include h hT hj in
theorem exists_lift_in_torus [CharZero F] (ν : cocharacterLattice T) :
    ∃ (m : ℤ) (lifted : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G), m ≠ 0 ∧
      lifted ≫ q = CommGroupScheme.groupHom (Gm.powerHom _ m) ≫ CommGroupScheme.groupHom ν ≫ j := by
  let := h.closed.mono_overHom
  let := hj.mono_overHom
  let E := h.preimageTorus j hT hj
  let p : E ⟶ T := Additive.ofMul (projection q j)
  have hE : IsTorus E.toGrp := h.preimage_isTorus j hT hj
  have hp := inducedTorusQuotientPointSurjectivity F F Z E.toGrp T.toGrp
    (quotientKernelInclusion q j i h.quotient) (projection q j) h.induced
    (isClosedSubgroup_quotientKernelInclusion q j i h.quotient h.closed hj)
    (isCentral_quotientKernelInclusion q j i h.quotient h.central)
    hE.isConnectedReductive_of_fieldSplitting hT.isConnectedReductive_of_fieldSplitting
    (isFppfQuotient_projection_of_kernel q j i h.quotient)
  obtain ⟨m, lam, hm, he⟩ := RationalCocharacterLift.exists_cocharacterMapInt_eq_smul F p hE hT hp
    ⟨-1, by
      intro he
      have he' := congrArg (fun x : Fˣ => (x : F)) he
      norm_num at he'⟩ ν
  refine ⟨m, CommGroupScheme.groupHom lam ≫ SubgroupPreimage.inclusion q j, hm, ?_⟩
  have e : lam ≫ p = Gm.powerHom _ m ≫ ν := by
    rw [Gm.powerHom_apply, Preadditive.zsmul_comp, Category.id_comp]
    exact he
  have e' : CommGroupScheme.groupHom lam ≫ projection q j =
      CommGroupScheme.groupHom (Gm.powerHom _ m) ≫ CommGroupScheme.groupHom ν :=
    congrArg (fun f => CommGroupScheme.groupHom f) e
  rw [Category.assoc, show SubgroupPreimage.inclusion q j ≫ q = projection q j ≫ j from
    subgroupIntersection_condition q j, ← Category.assoc, e', Category.assoc]

include h in
/-- A rational cocharacter of the quotient lifts after precomposition with a
nonzero integral power of the multiplicative group. -/
theorem exists_cocharacter_lift [CharZero F]
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Q) :
    ∃ (m : ℤ) (lam : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G), m ≠ 0 ∧
      lam ≫ q = CommGroupScheme.groupHom (Gm.powerHom _ m) ≫ ν := by
  let := h.target.isAffineHom
  let := h.target.smooth
  obtain ⟨A, a, f, hA, ha, rfl⟩ := torusImageClosedTorusStatement F Q _
    isSplitTorus_gm.isTorus ν
  exact h.exists_lift_in_torus a hA ha (Additive.ofMul f)

/-- A nonzero power detects centrality of a cocharacter. -/
theorem central_of_power {m : ℤ} (hm : m ≠ 0)
    {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hc : IsCentral (CommGroupScheme.groupHom (Gm.powerHom _ m) ≫ ν)) : IsCentral ν := by
  have hp : Gm.powerHom (Spec (CommRingCat.of F)) m ≠ 0 := by
    intro he
    exact hm (Gm.powerHom_injective F (he.trans (map_zero _).symm))
  obtain ⟨_, hf, hs⟩ := RelativeRoot.characterFpqc F _ isSplitTorus_gm (Gm.powerHom _ m) hp
  exact IsCentral.of_flat_surjective_precomp _ hc

end Langlands.Stabilization.Geometric.Descent.CentralQuotient
