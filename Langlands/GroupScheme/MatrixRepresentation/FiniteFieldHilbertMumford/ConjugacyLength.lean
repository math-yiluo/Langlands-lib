import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Rational.DynamicLeviParabolicTransfer
import Langlands.GroupScheme.Rational.SemistandardWeylConjugacyCoverageProof
import Langlands.GroupScheme.Rational.WeylPositiveCocharacter

/-! # Transport of a Weyl-invariant cocharacter length by conjugacy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G}

local notation "S" => Spec (CommRingCat.of k)
local notation "torusCocharacter" => fun ν => CommGroupScheme.groupHom ν ≫ i

/-- Two conjugate cocharacters in a maximal split torus belong to the same
orbit of its Weyl quotient. -/
theorem exists_weylCocharacterAction_eq_of_homConjugate
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) [Mono i.hom.hom.left]
    {ν ξ : cocharacterLattice T}
    (h : HomConjugate (torusCocharacter ν) (torusCocharacter ξ)) :
    ∃ w : relativeWeylGroup i, relativeWeylCocharacterAction i w ν = ξ := by
  let _ : IsAffineHom G.X.hom := hG.isAffineHom
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨g, hg⟩ := h
  change (CommGroupScheme.groupHom ν ≫ i) ≫ (G.innerIso g).hom =
    CommGroupScheme.groupHom ξ ≫ i at hg
  let χ := torusCocharacter ξ
  let Z := Dynamic.Affine.centralizerScheme χ
  let j : Z ⟶ G := Dynamic.Affine.centralizerHom χ
  have hj : IsClosedSubgroup j := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  have hrep : (Dynamic.centralizer χ).IsRepresentedBy j :=
    Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hZ := dynamicCentralizerReductive k G hG χ Z j hj hrep
  obtain ⟨iZ, -, hiZ⟩ :=
    hi.exists_lift hrep hj (range_le_centralizer_groupHom_comp i ξ)
  let i' := i ≫ (G.innerIso g).hom
  have hRange : SubgroupFunctor.range i' ≤ Dynamic.centralizer χ := by
    have hχ : torusCocharacter ξ = CommGroupScheme.groupHom ν ≫ i' :=
      hg.symm.trans (Category.assoc _ _ _)
    rw [show χ = _ from hχ]
    exact range_le_centralizer_groupHom_comp i' ν
  obtain ⟨s, -, hs⟩ := (hi.comp_iso (G.innerIso g)).exists_lift hrep hj hRange
  obtain ⟨z, hz⟩ := exists_mul_mem_normalizerPoints_of_closedSubgroup hZ j hj i hi iZ hiZ s g hs
  let n : normalizerPoints i := ⟨_, hz⟩
  have hz' : z ≫ j.hom.hom ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 S)) := by
    rw [← hrep.2]
    exact SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩
  refine ⟨QuotientGroup.mk n, ?_⟩
  rw [relativeWeylCocharacterAction_mk]
  have heq : CommGroupScheme.groupHom (cocharacterAut (normalizingAut i n) ν) ≫ i = χ := by
    rw [groupHom_cocharacterAut_comp]
    change (CommGroupScheme.groupHom ν ≫ i) ≫ (G.innerIso ((z ≫ j.hom.hom) * g)).hom = χ
    rw [innerIso_mul_hom, ← Category.assoc, hg]
    exact Dynamic.comp_innerIso_hom_of_mem_centralizer χ hz'
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact (cancel_mono i.hom.hom.left).mp
    (congrArg (fun f : (Gm S).toGrp ⟶ G => f.hom.hom.left) heq)

/-- An invariant length on one maximal split torus determines a length on
all cocharacters by conjugacy. The same construction works for any
Weyl-invariant function. -/
theorem exists_cocharacterLength_of_weylInvariant
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) [Mono i.hom.hom.left]
    {α : Type*} (ℓ : cocharacterLattice T → α)
    (hℓ : ∀ w ν, ℓ (relativeWeylCocharacterAction i w ν) = ℓ ν) :
    ∃ length : ((Gm S).toGrp ⟶ G) → α,
      ∀ χ ν, HomConjugate χ (torusCocharacter ν) → length χ = ℓ ν := by
  let _ : IsAffineHom G.X.hom := hG.isAffineHom
  let _ : Smooth G.X.hom := hG.smooth
  let _ : ConnectedSpace G.X.left := hG.connectedSpace
  have hrep (χ : (Gm S).toGrp ⟶ G) :
      ∃ ν : cocharacterLattice T, HomConjugate χ (torusCocharacter ν) := by
    obtain ⟨g, ν, hν⟩ := exists_innerIso_comp_eq_cocharacter smoothMaximalSplitTorusConjugacy hi χ
    exact ⟨ν, g, hν⟩
  refine ⟨fun χ => ℓ (hrep χ).choose, ?_⟩
  intro χ ν h
  obtain ⟨w, hw⟩ := exists_weylCocharacterAction_eq_of_homConjugate hG hi
    ((hrep χ).choose_spec.symm.trans h)
  rw [← hw, hℓ]

end Langlands.GroupScheme
