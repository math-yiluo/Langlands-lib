import Langlands.GroupScheme.Dynamic.ParabolicCharacters
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.Representation.Plancherel.RationalCharacterTopology

/-! # The absolute value of a centralizer character on a dynamic parabolic

For a cocharacter `ν` of an affine group `G` over a nonarchimedean local field `F`, with dynamic
parabolic `P = P_G(ν)` and centralizer `Z = Z_G(ν)`, every rational character `ψ` of `Z`
extends to `P` through the limit homomorphism `P ⟶ Z`. The absolute value of the extended
character is a homomorphism `P(F) → ℝ` that agrees with `|ψ|` on `Z(F)`, equals `1` on every
compact subgroup of `G(F)` met with `P(F)`, and equals `1` on the points of `P(F)` lying in the
dynamic unipotent subgroup of any cocharacter of `P`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.GroupScheme.Dynamic

/-- **The absolute value of a centralizer character on the parabolic.** Let `F` be a
nonarchimedean local field, `G` an affine group scheme over `F`, `ν` a cocharacter of `G`, and
`iP : P ⟶ G`, `iZ : Z ⟶ G` representatives of the dynamic parabolic `P_G(ν)` and the dynamic
centralizer `Z_G(ν)`. For a rational character `ψ` of `Z` and a subgroup `K` of `G(F)` that is
compact in the canonical topology on `G(F)`, there is a homomorphism `wt : P(F) → ℝ` such that

* `wt p = |ψ(z)|_F` whenever `p ∈ P(F)` and `z ∈ Z(F)` have the same image in `G(F)`;
* `wt p = 1` whenever the image of `p` in `G(F)` lies in `K`;
* `wt p = 1` whenever, for some cocharacter `τ` of `P`, the image of `p` in `G(F)` lies in the
  dynamic unipotent subgroup `U_G(τ)`. -/
theorem exists_parabolicCharacterWeight
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G P Z : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {iP : P ⟶ G} {iZ : Z ⟶ G}
    (hP : (parabolic ν).IsRepresentedBy iP) (hZ : (centralizer ν).IsRepresentedBy iZ)
    (ψ : rationalCharacters Z) (K : Subgroup (rationalPoints G))
    (hK : haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI := rationalPointTopology F G.X; IsCompact (K : Set (rationalPoints G))) :
    ∃ wt : rationalPoints P →* ℝ,
      (∀ (z : rationalPoints Z) (p : rationalPoints P),
        rationalPoints.map iP p = rationalPoints.map iZ z →
          wt p = LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval ψ z : F)) ∧
      (∀ p, rationalPoints.map iP p ∈ K → wt p = 1) ∧
      (∀ (τ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ P) (p : rationalPoints P),
        rationalPoints.map iP p ∈ (unipotent (τ ≫ iP)).rationalPoints → wt p = 1) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hc : IsClosedSubgroup iP := Affine.isClosedSubgroup_of_isRepresentedBy_parabolic ν hP
  have : IsClosedImmersion iP.hom.hom.left := hc
  have : IsAffine P.X.left := isAffine_of_isAffineHom iP.hom.hom.left
  let χP : rationalCharacters P := characterRestrict (limitGroupHom hP hZ) ψ
  let wt : rationalPoints P →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp
      ((Plancherel.fieldNormUnits F).comp (rationalCharacterEval χP)))
  have hwt (p : rationalPoints P) : wt p =
      LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval χP p : F) := rfl
  refine ⟨wt, ?_, ?_, ?_⟩
  · intro z p h
    have hp : p = rationalPoints.map (centralizerToParabolic hP hZ) z := by
      apply hP.1.right_cancellation
      change rationalPoints.map iP p = _
      rw [h, rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
        ← Grp.comp_hom_hom, centralizerToParabolic_comp]
    have hz : rationalPoints.map (limitGroupHom hP hZ)
        (rationalPoints.map (centralizerToParabolic hP hZ) z) = z := by
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
        centralizerToParabolic_comp_limitGroupHom, Grp.id_hom_hom, Category.comp_id]
    rw [hwt, hp, rationalCharacterEval_characterRestrict, hz]
  · intro p hp
    let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let : TopologicalSpace (rationalPoints P) := rationalPointTopology F P.X
    have he : IsClosedEmbedding (fun p : rationalPoints P => p ≫ iP.hom.hom) :=
      isClosedEmbedding_rationalPointMap F iP.hom.hom
    have hK' : IsCompact ((K.comap (rationalPoints.map iP) : Subgroup (rationalPoints P)) :
        Set (rationalPoints P)) :=
      he.isCompact_preimage hK
    have hmem := Plancherel.compactSubgroup_le_rationalCommonNormKernel P _ hK'
      (show p ∈ K.comap (rationalPoints.map iP) from hp)
    rw [Plancherel.mem_rationalCommonNormKernel] at hmem
    rw [hwt, ← Plancherel.fieldNormUnits_val, hmem χP]
    simp
  · intro τ p hp
    have hl : HasLimit (τ ≫ iP) (p ≫ iP.hom.hom) (1 ≫ iP.hom.hom) := by
      rw [MonObj.one_comp]
      exact hp
    have hl' := (hasLimit_comp_hom_iff τ iP hc).mp hl
    have : IsSeparated (Gm (Spec (CommRingCat.of F))).X.hom := by
      have : IsSeparated Gm.overSpecZ.{u}.hom := by
        change IsSeparated (Spec.map _)
        infer_instance
      change IsSeparated (Limits.pullback.snd _ (Gm.toSpecZ _))
      infer_instance
    have h1 := comp_eq_comp_of_hasLimit_to_commutative τ (Gm _) χP.toMul hl'
    have hone : rationalCharacterEval χP p = 1 := by
      rw [rationalCharacterEval_apply, h1, ← rationalCharacterEval_apply, map_one]
    rw [hwt, hone]
    simp

end Langlands.GroupScheme.Dynamic
