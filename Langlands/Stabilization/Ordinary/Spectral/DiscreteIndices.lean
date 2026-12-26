import Langlands.Endoscopy.Global.Principal
import Langlands.Endoscopy.Global.AuxiliaryForget
import Langlands.Endoscopy.Global.Coefficient
import Langlands.Stabilization.Geometric.Descent.Induction
import Langlands.Stabilization.Ordinary.EllipticFiniteness

/-! The proper elliptic indices of the adelic discrete sum. -/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

variable {F : Type} [Field F] [NumberField F] (S : Setting F)

/-- The term accounted for separately by ε(G) in the discrete sum. -/
def IsSelf (c : S.Eell) : Prop :=
  S.G.toMultipleGroup.IsQuasiSplit ∧
    ∃ h : S.IsEllipticRelevant S.principal, c = Setting.ClassesWith.mk S.principal h

/-- For a non-quasisplit group the principal datum remains in the sum. -/
abbrev ProperClass := {c : S.Eell // ¬ IsSelf S c}

variable {S}

theorem isSelf_iff (c : S.Eell) (x : S.RealizedRepresentative c) :
    IsSelf S c ↔ S.G.toMultipleGroup.IsQuasiSplit ∧ x.datum.IsPrincipal := by
  constructor
  · rintro ⟨hq, h, he⟩
    refine ⟨hq, Setting.Datum.isPrincipal_iff_equivalent.mpr ?_⟩
    have e : (Quotient.mk (S.setoid.comap
        (Subtype.val : {d : S.Datum // S.IsEllipticRelevant d} → S.Datum))
        ⟨x.datum, x.property⟩) = Quotient.mk _ ⟨S.principal, h⟩ := x.class_eq.trans he
    exact Quotient.exact e
  · rintro ⟨hq, hp⟩
    have h := Setting.Datum.isPrincipal_iff_equivalent.mp hp
    have hE : S.IsEllipticRelevant S.principal :=
      ⟨Setting.IsRelevant.of_equivalent h x.property.1,
       (Setting.IsEquivalence.isElliptic_iff h.choose_spec).mp x.property.2⟩
    refine ⟨hq, hE, x.class_eq.symm.trans ?_⟩
    apply Quotient.sound
    exact h

/-- Comparison results used for all the auxiliary groups over `F`. -/
structure DimensionBounds (F : Type) [Field F] [NumberField F] : Prop where
  base : Realization.DerivedDimensionStatement (F := F)
  auxiliary : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F)
  principal : Realization.PrincipalStatement (F := F)

theorem rank_lt (h : DimensionBounds F) (c : ProperClass S)
    (x : S.RealizedRepresentative c.val) (A : x.realization.Auxiliary)
    (hq : IsQuasiSplit (A.H.component A.index).G) :
    Descent.inductionRank A.H < Descent.inductionRank S.G := by
  have hs : A.H.Smaller S.G := (A.toQuasiSplit hq).smaller h.base h.auxiliary fun hg =>
    x.realization.isEmpty_iso_of_not_isPrincipal h.principal fun hp =>
      c.property ((isSelf_iff c.val x).mpr ⟨hg, hp⟩)
  have hh := hs (Classical.choice A.H.nonempty) (Classical.choice S.G.nonempty)
  unfold Descent.inductionRank
  rcases hh with hh | ⟨he, hH, hG⟩
  · split_ifs <;> omega
  · rw [ite_eq_left hH, ite_eq_right hG, he]
    omega

/-- Only the classes unramified outside one finite set can contribute. -/
def SupportedOutside (V : Finset (Place F)) (a : ProperClass S → ℂ) : Prop :=
  ∀ c, c.val ∉ Set.range (Setting.EellOutside.toEell (S := S) (V := V)) → a c = 0

theorem SupportedOutside.finite {V : Finset (Place F)} {a : ProperClass S → ℂ}
    (ha : SupportedOutside V a) (hf : EllipticFinitenessStatement)
    (hv : S.IsAdmissible V) (hd : DenseInertiaOutside S V) :
    (Function.support a).Finite := by
  let := hf F S V hv hd
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    (Set.finite_range (Setting.EellOutside.toEell (S := S) (V := V)))
  exact fun c hc => Classical.byContradiction fun h => hc (ha c h)

/-- Put the omitted value back at the quasisplit principal class. -/
def full (a : ProperClass S → ℂ) (b : ℂ) (c : S.Eell) : ℂ :=
  if h : ¬ IsSelf S c then a ⟨c, h⟩ else b

theorem full_hasSum (hp : S.G.toMultipleGroup.IsQuasiSplit → S.IsEllipticRelevant S.principal)
    {a : ProperClass S → ℂ} {z : ℂ} (ha : HasSum a z) (b : ℂ) :
    HasSum (full a b) (z + if S.G.toMultipleGroup.IsQuasiSplit then b else 0) := by
  let s : Set S.Eell := {c | ¬ IsSelf S c}
  have hs : HasSum (s.indicator (full a b)) z := by
    apply hasSum_subtype_iff_indicator.mp
    refine ha.congr_fun fun c => ?_
    exact dite_eq_left c.property
  by_cases hq : S.G.toMultipleGroup.IsQuasiSplit
  · rw [ite_eq_left hq]
    let c₀ : S.Eell := Setting.ClassesWith.mk S.principal (hp hq)
    refine (hs.add (hasSum_ite_eq c₀ b)).congr_fun fun c => ?_
    by_cases e : c = c₀
    · have hc : IsSelf S c := ⟨hq, hp hq, e⟩
      have hn : c ∉ s := fun h => h hc
      rw [Set.indicator_of_notMem hn, ite_eq_left e, zero_add, full, dite_eq_right (not_not.mpr hc)]
    · have hc : c ∈ s := fun h => e h.2.choose_spec
      rw [Set.indicator_of_mem hc, ite_eq_right e, add_zero]
  · rw [ite_eq_right hq, add_zero]
    exact hs.congr_fun fun c =>
      (Set.indicator_of_mem (show c ∈ s from fun h => hq h.1) (full a b)).symm

/-- With unit principal coefficient, the sum has the same weights on the
full elliptic index set as on its proper part. -/
theorem weighted_hasSum
    (hp : S.G.toMultipleGroup.IsQuasiSplit → S.IsEllipticRelevant S.principal)
    (hi : ∀ c, IsSelf S c → S.iota c = 1)
    (a : ProperClass S → ℂ) {z : ℂ} (ha : HasSum (fun c => (S.iota c.val : ℂ) * a c) z)
    (b : ℂ) :
    HasSum (fun c => (S.iota c : ℂ) * full a b c)
      (z + if S.G.toMultipleGroup.IsQuasiSplit then b else 0) := by
  refine (full_hasSum hp ha b).congr_fun fun c => ?_
  by_cases h : ¬ IsSelf S c
  · simp only [full, dite_eq_left h]
  · simp only [full, dite_eq_right h, hi c (not_not.mp h), Rat.cast_one, one_mul]

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
