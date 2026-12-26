import Langlands.Stabilization.Ordinary.Spectral.WeightedComparison

/-! The proper extension sum for the unitary-minus-discrete comparison. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Stabilization.Vanishing
open scoped CategoryTheory.MonObj Classical NNReal

namespace Langlands.Stabilization.Ordinary.Spectral

universe w r k p v a b c z m s l

/-- One datum of a Levi on the quasisplit form. `U` indexes its proper
extensions. `principal` indicates whether the full sum also includes the group
itself. The pair of parameters consists of the level and outside labels. -/
structure OutsideRow (U : Type w) (X : Type r) (principal : Prop) where
  Φ : Type p
  C : Type k
  pair : X ≃ Φ × C
  full : Type w
  labels : U ⊕ PLift principal ≃ full
  weight : full → ℂ
  unit : ∀ h, weight (labels (.inr h)) = 1
  stable : full → C → ℂ
  ratio : C → ℂ
  test : Φ → ℂ

namespace OutsideRow

variable {U : Type w} {X : Type r} {principal : Prop} (A : OutsideRow.{w,r,k,p} U X principal)

/-- The specialization of (8.10) to the outside parameters in this row. -/
def Identity : Prop :=
  ∀ c, A.ratio c = ∑ᶠ e, A.weight e * A.stable e c

def term (e : A.full) (x : X) : ℂ := A.stable e (A.pair x).2 * A.test (A.pair x).1

def invariant (x : X) : ℂ := A.ratio (A.pair x).2 * A.test (A.pair x).1

def correction (x : X) : ℂ :=
  if h : principal then A.term (A.labels (.inr ⟨h⟩)) x else 0

theorem collected [Finite U] (h : A.Identity) (x : X) :
    (∑ᶠ e, A.weight (A.labels (.inl e)) * A.term (A.labels (.inl e)) x) =
      A.invariant x - A.correction x := by
  let := Fintype.ofFinite U
  let := Fintype.ofFinite (PLift principal)
  have hf : A.invariant x = ∑ᶠ e, A.weight e * A.term e x := by
    rw [invariant, h, finsum_mul]
    exact finsum_congr fun e => mul_assoc _ _ _
  rw [eq_sub_iff_add_eq, hf, ← finsum_comp_equiv A.labels]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, A.unit, one_mul]
  refine congrArg (_ + ·) ?_
  by_cases hs : principal
  · rw [correction, dite_eq_left hs, Finset.sum_eq_single (⟨hs⟩ : PLift principal)]
    · intro b _ hb
      exact (hb (Subsingleton.elim _ _)).elim
    · simp
  · have : IsEmpty (PLift principal) := ⟨fun h => hs h.down⟩
    simp [correction, hs]

end OutsideRow

namespace InvariantInduction.Site

open DiscreteInduction

variable {F : Type} [Field F] [NumberField F] (X : Site.{a,b,c} F)
    (D : LeviExtensionSum.{0,v,w,r} X.Proper)

/-- Rows after collecting the lower proper Levi contributions at one
test. Missing Levis have zero transferred test value. -/
structure OutsideRows where
  obj : D.Star → GroupScheme (Spec (CommRingCat.of F))
  map : ∀ R, obj R ⟶ X.S.twist.star.G
  levi : ∀ R, IsLeviIn (map R)
  setting : D.Star → Setting F
  datum : ∀ R, D.Datum R ≃ (setting R).EellOutside X.level.V
  row : ∀ R d, OutsideRow.{w,r,k,p} (D.Extension R d) (D.Index R d)
    (X.S.G.toMultipleGroup.IsQuasiSplit ∧ IsSelf (setting R) (datum R d).toEell)
  weight : ∀ R d e, D.extensionWeight R d e =
    (row R d).weight ((row R d).labels (.inl e))
  value : ∀ R d e x, D.value R d e x = (row R d).term ((row R d).labels (.inl e)) x
  missing : ∀ R, ¬ ComesFrom X.S.twist (map R) → ∀ d φ, (row R d).test φ = 0

namespace OutsideRows

variable {X D} (A : X.OutsideRows.{w,r,k,p,v,a,b,c} D)

def correspondence : LeviCorrespondence X.S.G D where
  twist := X.S.twist
  obj := A.obj
  map := A.map
  levi := A.levi
  I R d := (A.row R d).invariant
  S R d := (A.row R d).correction

theorem vanishing : A.correspondence.VanishingInput := by
  intro R hm d x
  change (A.row R d).ratio _ * (A.row R d).test _ = 0
  rw [A.missing R hm, mul_zero]

/-- The identity for spherical factors is required only on matching
Levis, since the common test value is zero for all other rows. -/
theorem formula (h : ∀ R, ComesFrom X.S.twist (A.map R) → ∀ d, (A.row R d).Identity) :
    A.correspondence.LocalFormula := by
  intro R d x
  let := D.finiteExtension R d
  change D.B R d x = (A.row R d).invariant x -
    if X.S.G.toMultipleGroup.IsQuasiSplit then (A.row R d).correction x else 0
  have hs : (if X.S.G.toMultipleGroup.IsQuasiSplit then (A.row R d).correction x else 0) =
      (A.row R d).correction x := by
    by_cases hq : X.S.G.toMultipleGroup.IsQuasiSplit
    · exact ite_eq_left hq
    · simp [hq, OutsideRow.correction]
  rw [hs]
  simp only [LeviExtensionSum.B, A.weight, A.value]
  by_cases hm : ComesFrom X.S.twist (A.map R)
  · exact (A.row R d).collected (h R hm d) x
  · simp [OutsideRow.invariant, OutsideRow.correction, OutsideRow.term, A.missing R hm]

end OutsideRows
end InvariantInduction.Site

namespace InvariantInduction.Diagram

variable {F : Type} [Field F] [NumberField F] {J : Type z} {A : Diagram.{a,b,c,z} F J}
    {i : J} {t : ℝ≥0} {f : (A.site i).Test}
    {D : LeviIntegrals.{0,v,w,r} (A.site i).Proper}
    {M : Type m} {q : M → ℂ} {Y : M → SpectralRows.{w,r}}
    {V : ∀ j, (Y j).Values}

theorem Series.proper_outside {B : A.Series} (H : B.LowerExpansion.{a,b,c,z,v,w,r,s} i t f D)
    (hL : LeviExtensionSumStatement.{0,v,w,0,s})
    (hC : LeviCorrespondenceStatement.{0,0,v,w,0,m,l})
    (Z : (A.site i).OutsideRows D.data)
    (hr : ∀ R, ComesFrom (A.site i).S.twist (Z.map R) → ∀ d, (Z.row R d).Identity)
    (T : D.Weyl.{0,0,v,w,r,m,l} Z.correspondence q Y)
    (hi : ∀ j, (Y j).Absolute (Y j).data.value)
    (align : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → D.Alignment Z.correspondence q Y V) :
    B.proper i t f = (∑ᶠ j, q j * (Y j).evaluate (Y j).data.value) -
      if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
        ∑ᶠ j, q j * (Y j).evaluate (V j) else 0 := by
  rw [B.proper_integral i t f H.rows H.lower H.test H.matching D H.absolute hL H.term
    H.pairs H.expansion, T.comparison hC H.absolute (Z.formula hr) Z.vanishing hi]
  split
  · rename_i hq
    rw [(align hq).total]
  · rfl

end InvariantInduction.Diagram
end Langlands.Stabilization.Ordinary.Spectral
