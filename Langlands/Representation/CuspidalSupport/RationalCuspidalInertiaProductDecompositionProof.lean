import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalBlockVisibility
import Langlands.Representation.Category.DecompositionCentralProjectors
import Langlands.Representation.Category.SpanningDisjointCoproduct

/-! # Renard VI.3.5, the cuspidal inertia-product decomposition -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

/-- A surjection that kills one leg of a two-component coproduct restricts to
an actual surjection from the other leg. -/
private theorem isQuotient_of_killing_component
    {H : Type uF} [Group H] [TopologicalSpace H]
    {B : Bool → SmoothRep.{0, uF, uV} ℂ H} {A Q : SmoothRep.{0, uF, uV} ℂ H}
    {legs : ∀ b, B b ⟶ A} (hc : IsColimit (Cofan.mk A legs))
    (b : Bool) (q : A ⟶ Q) (hq : Function.Surjective (SmoothRep.hom q))
    (hkill : legs b ≫ q = 0) : SmoothRep.IsQuotient Q (B (!b)) := by
  let p := SmoothRep.cofanProjection hc (!b)
  have hfactor : p ≫ legs (!b) ≫ q = q := by
    apply Cofan.IsColimit.hom_ext hc
    intro j
    change legs j ≫ (p ≫ legs (!b) ≫ q) = legs j ≫ q
    rw [← Category.assoc]
    by_cases he : j = !b
    · subst j
      rw [show legs (!b) ≫ p = 𝟙 _ from SmoothRep.inj_cofanProjection_self hc (!b),
        Category.id_comp]
    · rw [show legs j ≫ p = 0 from SmoothRep.inj_cofanProjection_ne hc he, zero_comp]
      have hj : j = b := by cases b <;> cases j <;> simp_all
      subst j
      exact hkill.symm
  refine ⟨legs (!b) ≫ q, fun v => ?_⟩
  obtain ⟨w, hw⟩ := hq v
  refine ⟨SmoothRep.hom p w, ?_⟩
  change SmoothRep.hom (p ≫ legs (!b) ≫ q) w = v
  rwa [hfactor]

/-- The entire actual smooth category decomposes into the cuspidal inertia
blocks and the factor with no nonzero cuspidal subquotient. -/
theorem rationalCuspidalInertiaProductDecomposition :
    RationalCuspidalInertiaProductDecompositionStatement.{uF, uV} := by
  classical
  intro F _ _ _ _ G hG T i hi
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro _ _ _ ν hν hStandard hRoots hU
  let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
  let h := isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν
  let M := SmoothRep.{0, uF, uV} ℂ (rationalPoints G)
  let I := RationalCuspidalInertiaClass.{uF, uV} G i ν h hU
  let P := rationalCuspidalInertiaProductProperties.{uF, uV} G i ν h hU
  change Renard.IsCategoryDecomposition P
  have hdisjoint {b c : Option I} (hbc : b ≠ c) {X Y : M} (hX : P b X) (hY : P c Y)
      (D : M) (hD : D.IsIrreducible) (hDX : SmoothRep.IsSubquotient D X)
      (hDY : SmoothRep.IsSubquotient D Y) : False := by
    have hne : Nontrivial D := QuasicuspidalEmbedding.nontrivial_of_isIrreducible
      D.representation hD
    cases b with
    | none =>
      cases c with
      | none => exact hbc rfl
      | some c =>
        exact hX D hne hDX (isCuspidal_of_rationalCuspidalInertiaClass_eq
          G i ν hStandard hG hi hν h hU c D hD (hY D hD hDY))
    | some b =>
      cases c with
      | none =>
        exact hY D hne hDY (isCuspidal_of_rationalCuspidalInertiaClass_eq
          G i ν hStandard hG hi hν h hU b D hD (hX D hD hDX))
      | some c =>
        exact hbc (congrArg some (Subtype.ext ((hX D hD hDX).symm.trans (hY D hD hDY))))
  refine ⟨?_, fun b c hbc X Y hX hY =>
    SmoothRep.hom_eq_zero_of_no_common_irreducibleSubquotient (hdisjoint hbc hX hY)⟩
  intro V
  obtain ⟨X, ιX, hX, ⟨hcX⟩⟩ := (rationalWholeCuspidalCategoryDecomposition.{uF, uV}
    F G hG T i hi ν hν hStandard hRoots hU).1 V
  have classSplits (c : I) : ∃ (Y : Bool → M) (legs : ∀ b, Y b ⟶ V),
      rationalCuspidalInertiaClassBlockProperty G i ν h hU c (Y true) ∧
      (∀ (D : M) (hD : D.IsIrreducible), SmoothRep.IsSubquotient D (Y false) →
        rationalIrreducibleInertiaClass G D hD ≠ c.val) ∧
      Nonempty (IsColimit (Cofan.mk V legs)) := by
    obtain ⟨π, hπ, hπcusp, hπc⟩ := c.property
    obtain ⟨Y, legs, hY, hc⟩ := (rationalCuspidalInertiaDecomposition.{uF, uV}
      F G hG T i hi ν hν hStandard hRoots hU π hπ hπcusp).1 V
    refine ⟨Y, legs, ?_, ?_, hc⟩
    · intro D hD hDY
      exact ((rationalIrreducibleInertiaClass_eq_iff G π D hπ hD).mpr
        (hY true D hD hDY)).symm.trans hπc
    · intro D hD hDY hDc
      exact hY false D hD hDY ((rationalIrreducibleInertiaClass_eq_iff G π D hπ hD).mp
        (hπc.trans hDc.symm))
  choose Y ιY hY hYcompl hcY using classSplits
  let B : Option I → M
    | none => X false
    | some c => Y c true
  let leg : (k : Option I) → B k ⟶ V
    | none => ιX false
    | some c => ιY c true
  let W (k : Option I) : Subrepresentation V.representation := (SmoothRep.hom (leg k)).range
  have hW (k : Option I) : P k (SmoothRep.subrepresentation V (W k)) := by
    have hWB : SmoothRep.IsSubquotient (SmoothRep.subrepresentation V (W k)) (B k) :=
      (SmoothRep.image_isQuotient (leg k)).isSubquotient
    cases k with
    | none => exact rationalNoCuspidalSubquotientProperty_of_isSubquotient (hX false) hWB
    | some c =>
      intro D hD hDW
      exact hY c D hD (smoothSubquotientTransitivity ℂ _ _ _ _ hDW hWB)
  have hspan : (⨆ k, W k) = ⊤ := by
    let S := ⨆ k, W k
    let Q := SmoothRep.quotient V S
    let q := SmoothRep.mkQ V S
    have hq := SmoothRep.mkQ_surjective V S
    have hkill (k : Option I) : leg k ≫ q = 0 := by
      ext v
      change SmoothRep.hom q (SmoothRep.hom (leg k) v) = 0
      exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr ((le_iSup W k) ⟨v, rfl⟩)
    have hQ : Subsingleton Q := by
      by_contra hn
      let : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hn
      obtain ⟨D, hD, hDQ⟩ := SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial Q
      have hQX := (isQuotient_of_killing_component hcX false q hq (hkill none)).isSubquotient
      have hDcusp := hX true D (smoothSubquotientTransitivity ℂ _ _ _ _ hDQ hQX)
      let c := rationalCuspidalInertiaClass G i ν h hU D hD hDcusp
      have hQY := (isQuotient_of_killing_component (hcY c).some true q hq
        (hkill (some c))).isSubquotient
      exact hYcompl c D hD (smoothSubquotientTransitivity ℂ _ _ _ _ hDQ hQY) rfl
    apply top_unique
    intro v _
    exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp (hQ.elim (SmoothRep.hom q v) 0)
  exact ⟨_, (SmoothRep.invariantSubspaceCofan W).inj, hW,
    ⟨SmoothRep.invariantSubspaceCofanIsColimit W hspan (fun b c hbc =>
      hdisjoint hbc (hW b) (hW c))⟩⟩

end Langlands.CuspidalSupport
