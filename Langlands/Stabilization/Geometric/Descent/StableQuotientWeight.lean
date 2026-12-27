import Langlands.Stabilization.Geometric.Descent.StableExtension

/-! # Stable weights computed in the common quotient -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {G G' Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A}

/-- Dual-centre data on the quotient and its neutral centralizers. -/
structure QuotientChoices (Q : GlobalKGroup F) where
  ambient : ∀ i, Choice F (Q.component i).G
  neutral : ∀ i (s : (Q.component i).points), (Q.component i).Semisimple s →
    Choice F (identityComponent (fullCentralizer (Q.component i).reductive s).group)

variable (R : QuotientChoices Q)

/-- The arithmetic ratio on the quotient, extended by zero off the semisimple locus. -/
def QuotientChoices.ratio (z : Σ i, (Q.component i).points) : ℂ :=
  if h : (Q.component z.1).Semisimple z.2 then
    (tamagawaFactor (R.ambient z.1) : ℂ) * (tamagawaFactor (R.neutral z.1 z.2 h) : ℂ)⁻¹
  else 0

namespace StableSum

variable (Y : StableSum W C B)

/-- The indicator, ratio and component scheme are all taken on the quotient side. -/
def quotientSummand (d : B.Fibre) : ℂ :=
  if h : (Y.rep d).indicator ≠ 0 then
    (Y.rep d).indicator * R.ratio (Y.rep d).sectionAt * (Y.term d h).inner
  else 0

/-- Formula with the arithmetic normalization on `Q` and its neutral centralizers. -/
def QuotientFormula : Prop := (Function.support (Y.quotientSummand R)).Finite ∧
  C.bEll ⟨B.i, B.ambient⟩ e = ∑ᶠ d, Y.quotientSummand R d

/-- The two component sequences now concern the map to the quotient and
its actual pullback to the neutral centralizer. -/
structure QuotientComparison where
  ambient : TamagawaSequence (q.globalKernel.embed B.i) (R.ambient (q.index B.i)) Y.choice
  projection : ambient.projection = q.map B.i
  neutral : ∀ d h, let V := Y.term d h
    TamagawaSequence (V.E.center.embed V.l ≫ V.E.iso.hom)
      (R.neutral (q.index B.i) (Y.rep d).image (Y.rep d).matchesAt.1) V.choice
  pullback : ∀ d h, (neutral d h).projection =
    SubgroupPreimage.projection (q.map B.i)
      (neutralι (Q.component (q.index B.i)).reductive (Y.rep d).image)
  restrict : ∀ d, (Y.rep d).indicator ≠ 0 → Function.Surjective (characterRestrict
    (descendantι (Q.component (q.index B.i)).reductive (Y.rep d).image (q.map B.i)))

variable {Y R} (D : Y.QuotientComparison R)

include D in
theorem quotientSummand_eq : Y.quotientSummand R = Y.summand := by
  funext d
  unfold quotientSummand summand
  split_ifs with h
  · let V := Y.term d h
    let j := V.E.center.embed V.l ≫ V.E.iso.hom
    let m := descendantι (Q.component (q.index B.i)).reductive (Y.rep d).image (q.map B.i)
    have hj : j ≫ m = q.globalKernel.embed B.i := by
      unfold j
      rw [Category.assoc]
      exact V.E.center_embed_comp
    have hr := D.ambient.ratio (D.neutral d h) m hj (D.restrict d h)
    have hc : R.ratio (Y.rep d).sectionAt =
        (tamagawaFactor Y.choice : ℂ) * (tamagawaFactor V.choice : ℂ)⁻¹ := by
      unfold QuotientChoices.ratio
      split
      · exact hr
      · next hn => exact (hn (Y.rep d).matchesAt.1).elim
    rw [hc]
    exact congrArg (· * V.inner) (mul_assoc _ _ _).symm
  · rfl

include D in
theorem quotientFormula_iff : Y.QuotientFormula R ↔ Y.Formula := by
  rw [QuotientFormula, quotientSummand_eq D]
  rfl

end StableSum

namespace StableExtension

variable {q' : GlobalCentralExtension G' Q} {χ' : q'.globalKernel.Character}
    {T' : GeometricTests χ' S} {A' : DistributionBasis χ' S T'}
    {l : GlobalCentralExtension G' G} {X : EllipticTransport M A A'} {Z : ZExtensionReduction l X}
    {Y : StableSum W (X.left W.b) B} (L : StableExtension Z Y)

/-- In the common normalization, transport uses only the identical quotient
section and the inner comparison. -/
theorem quotientSummand (ht : InvariantLeviTransportStatement) (d : L.base.Fibre) :
    L.upper.quotientSummand R d = Y.quotientSummand R (L.outer d) := by
  have hi : (L.upper.rep d).indicator = (Y.rep (L.outer d)).indicator := L.indicator d
  have he : (L.upper.rep d).sectionAt = (Y.rep (L.outer d)).sectionAt :=
    StableBase.liftRepresentative_section L.same d _
  unfold StableSum.quotientSummand
  by_cases h : (Y.rep (L.outer d)).indicator ≠ 0
  · have h' : (L.upper.rep d).indicator ≠ 0 := fun hz => h (hi.symm.trans hz)
    rw [dite_eq_left h', dite_eq_left h, he, hi]
    exact congrArg (_ * ·) ((L.lifts d h).inner ht).symm
  · rw [dite_eq_right (fun hn => h (fun hz => hn (hi.trans hz))), dite_eq_right h]

theorem quotientFormula_iff (ht : InvariantLeviTransportStatement) (ha : A.admissibleΔE e) :
    Y.QuotientFormula R ↔ L.upper.QuotientFormula R := by
  have hv := finsum_eq_of_bijective L.outer L.outer.bijective (L.quotientSummand R ht)
  have hf : Function.support (L.upper.quotientSummand R) =
      L.outer ⁻¹' Function.support (Y.quotientSummand R) := by
    ext d
    exact not_congr (iff_of_eq (congrArg (· = 0) (L.quotientSummand R ht d)))
  rw [StableSum.QuotientFormula, StableSum.QuotientFormula, hv, L.ambient ht ha, hf]
  refine and_congr_left' ⟨fun hs => hs.preimage L.outer.injective.injOn, fun hs => ?_⟩
  apply (hs.image L.outer).subset
  intro z hz
  obtain ⟨d, rfl⟩ := L.outer.surjective z
  exact ⟨d, hz, rfl⟩

end StableExtension
end Langlands.Stabilization.Geometric.Descent
