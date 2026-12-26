import Langlands.Stabilization.Local.MatchingPairs
import Langlands.Stabilization.Local.MatrixParameterProof
import Langlands.Stabilization.Local.PairFinitenessProof

/-! # Matching pairs over a splitting field: descent, local detection, finiteness and separation -/

noncomputable section

namespace Langlands.Stabilization.Local.MatchingPairs

open Endoscopy Endoscopy.Nonstandard DualTwist TwistedTerms WeilLocalization
open Global Global.AdelicFunctoriality Global.CompletionPadic ClassFieldTheory.Global
open WeilAbelianization PairFiniteness MatrixParameter

universe u i x y

variable {F : Type u} [Field F] [NumberField F]
  {c : FundamentalClass.ClassFamily.{u}} {Ω : Type u} [Field Ω] [Algebra F Ω]
  {h : FundamentalClass.Restriction c} {S : WeilMapSystem c F Ω h}
  {E : FiniteGaloisIntermediateField F Ω}
  {D : BasedDatum.{i,x,y}} {θ : basedAutomorphisms D.datum D.base}
  {σ : (E ≃ₐ[F] E) →* D.datum.Aut} {hσ : ∀ g, Commute (σ g) θ.val}

private theorem reduced_central (t : First D θ) (ht : t ∈ U D θ) :
    reduced D θ t ∈ dualCentre D := by
  obtain ⟨s, hs, rfl⟩ := ht
  exact (dualCentre D).div_mem hs ((dualAction_mem_dualCentre_iff D θ.val s).mpr hs)

private def twisting (z : SplittingFiniteness.Parameter S E D θ σ hσ) :
    (projection S E).ker →* dualCentre D :=
  ((reduced D θ).comp (character z.val).toMonoidHom).codRestrict (dualCentre D)
    fun w => reduced_central _ (z.property w)

private def toU (z : SplittingFiniteness.Parameter S E D θ σ hσ) :
    (projection S E).ker →ₜ* U D θ where
  toMonoidHom := (character z.val).toMonoidHom.codRestrict (U D θ) z.property
  continuous_toFun := (character z.val).continuous.subtype_mk z.property

private def onClasses (z : SplittingFiniteness.Parameter S E D θ σ hσ) :
    IdeleClasses E →ₜ* U D θ :=
  (descend S E (toU z)).exists.choose

private theorem onClasses_apply (z : SplittingFiniteness.Parameter S E D θ σ hσ)
    (w : (projection S E).ker) :
    onClasses z (toClasses S E w) = toU z w :=
  DFunLike.congr_fun (descend S E (toU z)).exists.choose_spec w

private theorem local_value (z : SplittingFiniteness.Parameter S E D θ σ hσ)
    (v : FinitePlace E) (t : (FiniteCompletion E v)ˣ) (w : (projection S E).ker)
    (hw : toClasses S E w = finiteClassInclusion E v t) :
    component (onClasses z) v t = SplittingFiniteness.sharpValue z w := by
  rw [component, ← hw, onClasses_apply]
  rfl

private theorem local_trivial (z : SplittingFiniteness.Parameter S E D θ σ hσ)
    (v : FinitePlace E) (t : (FiniteCompletion E v)ˣ) (w : (projection S E).ker)
    (hw : toClasses S E w = finiteClassInclusion E v t) :
    component (onClasses z) v t = 1 ↔ 1 = character z.val w := by
  rw [component, ← hw, onClasses_apply]
  constructor
  · intro he
    exact congrArg Subtype.val (sharp_injective D θ ((map_one _).trans he.symm))
  · intro he
    have he' : toU z w = 1 := Subtype.ext he.symm
    rw [he', map_one]

theorem matching : Statement.{u,i,x,y} := by
  intro c F _ _ Ω _ _ _ h S E D θ σ hσ M _ α L b R A g B C ht H
  choose z hf hb ha hr using
    fun p : XE A g => MatrixParameter.parameter hσ R ht H p.1.val.val (B.k p) (C p)
  let P : XE A g → SplittingFiniteness.Parameter S E D θ σ hσ :=
    fun p => ⟨Quotient.mk _ (z p), fun w => (hr p w).1⟩
  have hc (p : XE A g) (w : (projection S E).ker) :
      character (P p).val w = (C p).f w.val :=
    congrFun (hf p) w.val
  have hp := PairFiniteness.finiteness S E D θ σ hσ R A g B P
    (fun p => ⟨z p, rfl, ha p⟩)
  refine ⟨P, fun p => onClasses (P p), fun p => ⟨z p, rfl, hf p, hb p⟩, ?_, ?_, ?_, ?_⟩
  · intro p w
    refine ⟨?_, (hr p w).2⟩
    rw [onClasses_apply]
    exact hc p w
  · intro p v t w hw
    rw [local_trivial _ _ _ _ hw, hc]
    simpa only [map_one, inv_one, one_mul] using ((C p).fibre w.val 1).symm
  · intro he V
    cases isEmpty_or_nonempty (XE A g) with
    | inl h0 => exact Set.toFinite _
    | inr h0 =>
      obtain ⟨p₀⟩ := h0
      have hfin := EllipticFiniteness.finiteness S E D θ ht σ hσ he V (twisting (P p₀))
      apply Set.Finite.of_finite_image _ hp.1.injOn
      apply hfin.subset
      rintro _ ⟨p, hu, rfl⟩
      constructor
      · intro w
        apply R.injective
        exact (hr p w).2.trans (hr p₀ w).2.symm
      · intro v hv t ht' w hw
        rw [← local_value _ v t w hw]
        exact hu _ hv _ ht'
  · intro v hv j hj p r hl
    rcases (hp.2.2 v hv j hj).2 p r hl with he | hd
    · exact Or.inl he
    right
    intro V
    obtain ⟨w, hw, t, x, hx, hne⟩ := hd V
    refine ⟨w, hw, t, ?_⟩
    rw [local_value _ _ _ _ hx, local_value _ _ _ _ hx]
    exact hne

end Langlands.Stabilization.Local.MatchingPairs
