import Langlands.Representation.Aubert.General.LocalFieldMatrixInvolutivityProof
import Langlands.Representation.Geometric.JacquetRegrouping

/-! Lowering the matrix Aubert sum to the surviving reversed Jacquet terms. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

namespace Langlands.Aubert.General.RationalPointFamily.GL

open GeneralLinear Geometric CuspidalSupport Parabolic SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

variable {F : Type u} [Field F] (T : LocalFieldData F) {n : ℕ}

variable (h : LocalFieldMatrixParabolicExactLength.{u,v} T n)

/-- The surviving term for a prescribed source shape, obtained by normalized
Jacquet restriction, Levi transport, unflattening and refined induction. -/
def localFieldJacquetGeometricTerm (B C : BlockShape n) (R : BlockRefinement C)
    (w : Equiv.Perm (Fin n)) (hw : ConjugatesLevi (F := F) B (C.flatten R) w)
    (hc : LocalFieldMatrixRefinementExactLength.{u,v} T C) :
    letI := T.topology
    SmoothRep.FiniteLengthGrothendieckGroup.{0,u,max (u + 1) v} ℂ (GeneralLinear n F) →ₗ[ℤ]
      SmoothRep.FiniteLengthGrothendieckGroup.{0,u,max (u + 1) v} ℂ (C.Levi F) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  exact (map (T.normalizedRefinedInductionFunctor C R) (hc R).1 (hc R).2.1).comp
    ((flattenedLeviK0.{u,max (u + 1) v} F C R).symm.toLinearMap.comp
      ((leviTransportK0.{u,max (u + 1) v} F B (C.flatten R) w hw).toLinearMap.comp
        (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2)))

/-- A permutation and a target refinement determine at most one standard
source Levi. Use its exact map when that Levi exists. -/
def localFieldCanonicalJacquetGeometricTerm (C : BlockShape n) (R : BlockRefinement C)
    (w : Equiv.Perm (Fin n)) (hc : LocalFieldMatrixRefinementExactLength.{u,v} T C) :
    letI := T.topology
    SmoothRep.FiniteLengthGrothendieckGroup.{0,u,max (u + 1) v} ℂ (GeneralLinear n F) →ₗ[ℤ]
      SmoothRep.FiniteLengthGrothendieckGroup.{0,u,max (u + 1) v} ℂ (C.Levi F) := by
  classical
  exact if he : ∃ B : BlockShape n, ConjugatesLevi (F := F) B (C.flatten R) w then
    localFieldJacquetGeometricTerm T h he.choose C R w he.choose_spec hc
  else 0

/-- Every standard source shape conjugated by `w` onto `C.flatten R` gives the
canonical term: such a shape is unique. -/
theorem localFieldCanonicalJacquetGeometricTerm_eq
    (B C : BlockShape n) (R : BlockRefinement C) (w : Equiv.Perm (Fin n))
    (hw : ConjugatesLevi (F := F) B (C.flatten R) w)
    (hc : LocalFieldMatrixRefinementExactLength.{u,v} T C) :
    letI := T.topology
    localFieldCanonicalJacquetGeometricTerm T h C R w hc =
      localFieldJacquetGeometricTerm T h B C R w hw hc := by
  classical
  have heq (K L : BlockShape n) (hK : ConjugatesLevi (F := F) K (C.flatten R) w)
      (hL : ConjugatesLevi (F := F) L (C.flatten R) w) :
      localFieldJacquetGeometricTerm T h K C R w hK hc =
        localFieldJacquetGeometricTerm T h L C R w hL hc := by
    have hKL := blockShape_eq_of_conjugatesLevi_same_target hK hL
    subst L
    rfl
  let he : ∃ B : BlockShape n, ConjugatesLevi (F := F) B (C.flatten R) w := ⟨B, hw⟩
  rw [localFieldCanonicalJacquetGeometricTerm, dite_eq_left he]
  exact heq _ B he.choose_spec hw

/-- A geometric piece after outer restriction has the class of the
canonical flattened term for its permutation and target refinement. -/
theorem localFieldFlattenedGeometricTerm_apply
    (B C : BlockShape n) (w : Equiv.Perm (Fin n))
    (S : BlockRefinement B) (R : BlockRefinement C)
    (hS : sourceLevi F B C w = refinedLevi F B S)
    (hR : sourceLevi F C B w⁻¹ = refinedLevi F C R)
    (hb : LocalFieldMatrixRefinementExactLength.{u,v} T B)
    (hc : LocalFieldMatrixRefinementExactLength.{u,v} T C) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let P := AllField.CuspidalSupport.geometricPieceSmoothFunctor F T B C w S R hS hR
    ∀ (A : SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear n F)) (hA : A.HasFiniteLength),
      let J := (T.normalizedJacquetFunctor B).obj A
      ∀ (hP : (P.obj J).HasFiniteLength),
        ofRepresentation (P.obj J) hP =
          localFieldCanonicalJacquetGeometricTerm T h C R w hc (ofRepresentation A hA) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro P A hA J hP
  let hw := conjugatesLevi_flattened_intersections F B C w S R hS hR
  let cB := flattenedLeviK0.{u,max (u + 1) v} F B S
  let cC := flattenedLeviK0.{u,max (u + 1) v} F C R
  let tr := leviTransportK0.{u,max (u + 1) v} F (B.flatten S) (C.flatten R) w hw
  let t := refinedIntersectionTransportK0.{u,max (u + 1) v} F B C w S R hS hR
  let i := map (T.normalizedRefinedInductionFunctor C R) (hc R).1 (hc R).2.1
  let rS := map (T.normalizedRefinedJacquetFunctor B S) (hb S).2.2.1 (hb S).2.2.2
  let r (D : BlockShape n) := map (T.normalizedJacquetFunctor D) (h D).2.2.1 (h D).2.2.2
  let x := ofRepresentation A hA
  have hj : r B x = ofRepresentation J ((h B).2.2.1 A hA) :=
    map_ofRepresentation _ _ _ A hA
  have hm : cC (t (rS (r B x))) = tr (cB (rS (r B x))) :=
    LinearMap.congr_fun (flattenedLeviK0_comp_refinedIntersectionTransportK0.{u,max (u + 1) v}
      F B C w S R hS hR hw) (rS (r B x))
  have hf : cB (rS (r B x)) = r (B.flatten S) x :=
    LinearMap.congr_fun (localFieldIteratedJacquetMap_eq_flattened T B S h hb) x
  rw [localFieldCanonicalJacquetGeometricTerm_eq T h _ C R w hw hc]
  calc
    _ = i (t (rS (r B x))) := by
      rw [hj]
      exact localFieldGeometricPieceClass_eq_refined T B C w S R hS hR hb hc J _ hP
    _ = i (cC.symm (tr (r (B.flatten S) x))) := by
      congr 1
      exact cC.injective (by rw [LinearEquiv.apply_symm_apply, hm, hf])
    _ = _ := rfl

/-- After applying actual Jacquet restriction to the matrix Aubert sum,
the finite type A coefficient calculation leaves only the reversed block
permutation for each target refinement. -/
theorem localFieldMatrixJacquet_reversalSum (hn : 0 < n) (C : BlockShape n)
    (hR : ∀ B : BlockShape n, LocalFieldMatrixRefinementExactLength.{u,v} T B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI : Fintype (BlockRefinement C) := Fintype.ofFinite _
    let r := map (T.normalizedJacquetFunctor C) (h C).2.2.1 (h C).2.2.2
    r.comp (localFieldMatrixAlternatingOperator T n h) =
      ∑ Q : BlockRefinement C, (-1 : ℤ) ^ refinementSignExponent C Q •
        localFieldCanonicalJacquetGeometricTerm T h C Q C.reversePermutation (hR C) := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let _ : Fintype (BlockRefinement C) := Fintype.ofFinite _
  let _ : Fintype (BlockShape n) := Fintype.ofFinite _
  let _ (B : BlockShape n) : Fintype (MinimalRepresentatives B C) := Fintype.ofFinite _
  intro r
  let j (B : BlockShape n) := map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2
  let i (B : BlockShape n) := map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1
  choose S R hS hRC m e hFormula using
    (fun B : BlockShape n => localFieldMatrixGeometricGrothendieck.{u,v} F T n hn B C)
  have hGeometric (B : BlockShape n) :
      (r.comp (i B)).comp (j B) =
        ∑ w : MinimalRepresentatives B C,
          localFieldCanonicalJacquetGeometricTerm T h C (R B w) w.val (hR C) := by
    apply hom_ext_object ℂ (GeneralLinear n F)
    intro X
    let J := (T.normalizedJacquetFunctor B).obj X.val
    let hJ := (h B).2.2.1 X.val X.property
    let x := ofRepresentation X.val X.property
    obtain ⟨_hLength, hP, he⟩ := hFormula B J hJ
    change r (i B (j B x)) = (∑ w : MinimalRepresentatives B C,
      localFieldCanonicalJacquetGeometricTerm T h C (R B w) w.val (hR C)) x
    rw [LinearMap.sum_apply, show j B x = ofRepresentation J hJ from map_ofRepresentation _ _ _ _ _]
    simp only [r, i, map_ofRepresentation]
    refine Eq.trans he ?_
    calc
      _ = ∑ a : Fin (m B), localFieldCanonicalJacquetGeometricTerm T h C
          (R B (e B a)) (e B a).val (hR C) x := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact localFieldFlattenedGeometricTerm_apply T h B C (e B a).val (S B (e B a)) (R B (e B a))
          (hS B (e B a)).2.1 (hRC B (e B a)).2.1 (hR B) (hR C) X.val X.property (hP a)
      _ = _ := Fintype.sum_equiv (e B) _ _ fun _ => rfl
  calc
    _ = ∑ B : BlockShape n, (-1 : ℤ) ^ (n - B.length) •
        ∑ w : MinimalRepresentatives B C,
          localFieldCanonicalJacquetGeometricTerm T h C (R B w) w.val (hR C) := by
      apply LinearMap.ext
      intro x
      change r ((∑ B : BlockShape n, ((-1 : ℤ) ^ (n - B.length)) • (i B).comp (j B)) x) = _
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun B _ => congrArg (((-1 : ℤ) ^ (n - B.length)) • ·) ?_
      simpa only [LinearMap.comp_apply, LinearMap.sum_apply] using
        LinearMap.congr_fun (hGeometric B) x
    _ = _ := jacquetRefinementSignedSum_eq F C R (fun B w => (hRC B w).2.1)
      (fun w Q => localFieldCanonicalJacquetGeometricTerm T h C Q w (hR C))

end Langlands.Aubert.General.RationalPointFamily.GL
