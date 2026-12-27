import Langlands.Stabilization.Geometric.Descent.StablePeriodSum
import Langlands.Stabilization.Geometric.Descent.CharacterReduction

/-! # Extracting a stable coefficient from the central period -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}

private theorem residual_full {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {A : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{0,0,0,0} A) (hs : C.FormSupport elliptic)
    (h : G.toMultipleGroup.IsQuasiSplit) (g : T.space) :
    C.residualForm elliptic h g = ∑ᶠ a, C.residualTerm elliptic g a := by
  have hu : C.Covers elliptic Set.univ Set.univ :=
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
  rw [(((geometricExpansion C).1 elliptic hs).2.2.2.2.2 _ _ hu).2.2.1 h g, finsum_mem_univ]

namespace CharacterReduction

variable {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    (X : CharacterReduction M V D A) {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} (R : QuotientChoices Q)
    (f : normOne q.globalKernel S → U.space) {g : T.space} (L : O.Test V g)

/-- Group the extended residual labels of each translated test by the
projected stable class. Unassigned labels are retained for cancellation.
Only the outer set of classes has to be uniform in the translate. -/
structure Partition where
  active : Finset B.Fibre
  labels : normOne q.globalKernel S → Finset D.ΔE
  covers : ∀ z, Function.support ((X.plain W.b).residualTerm elliptic (f z)) ⊆ ↑(labels z)
  index : normOne q.globalKernel S → D.ΔE → Option ↥active
  row_eq : ∀ z (d : ↥active),
    (∑ a ∈ (labels z).filter (fun a => index z a = some d),
      (X.plain W.b).residualTerm elliptic (f z) a) * weight (ζ := χ) z = L.row R d.val z
  outside : ∀ d ∉ active, L.row R d = 0

namespace Partition

variable {X R f L} (N : X.Partition R f L)

def remainder (z : normOne q.globalKernel S) : ℂ :=
  (∑ a ∈ (N.labels z).filter (fun a => N.index z a = none),
    (X.plain W.b).residualTerm elliptic (f z) a) * weight (ζ := χ) z

include N in
theorem finite : (Function.support (L.row R)).Finite := by
  apply N.active.finite_toSet.subset
  intro d hd
  exact Classical.byContradiction fun h => hd (N.outside d h)

theorem group (z : normOne q.globalKernel S) :
    (X.plain W.b).residualForm elliptic ⟨B.i, B.ambient⟩ (f z) * weight (ζ := χ) z =
      N.remainder z + ∑ᶠ d, L.row R d z := by
  have hs : Function.support (fun d => L.row R d z) ⊆ ↑N.active := by
    intro d hd
    exact Classical.byContradiction fun h => hd (congrFun (N.outside d h) z)
  have ha : (∑ d : ↥N.active, L.row R d.val z) = ∑ d ∈ N.active, L.row R d z :=
    Finset.sum_attach N.active (fun d => L.row R d z)
  rw [residual_full _ (((W.supported ⟨_, X.src⟩).2 elliptic).1),
    finsum_eq_sum_of_support_subset _ (N.covers z), finsum_eq_sum_of_support_subset _ hs,
    ← Finset.sum_fiberwise (N.labels z) (N.index z), Fintype.sum_option, add_mul, ← ha]
  conv_lhs =>
    rhs
    rw [Finset.sum_mul]
  exact congrArg (N.remainder z + ·) (Finset.sum_congr rfl (fun d _ => N.row_eq z d))

/-- Period of the labels other than the one being extracted. -/
def Cancels : Prop := m.Integrates N.remainder
  (∑ᶠ (a) (_ : a ≠ e), (X.fixed W.b).residualTerm elliptic g a)

/-- A test isolating the given label requires no cancellation theorem for
other labels when the unassigned part upstairs vanishes. -/
theorem cancels_of_isolated (hz : ∀ z, N.remainder z = 0)
    (hg : ∀ a ≠ e, (X.fixed W.b).residualTerm elliptic g a = 0) : N.Cancels := by
  have he : (∑ᶠ (a) (_ : a ≠ e), (X.fixed W.b).residualTerm elliptic g a) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    by_cases h : a = e
    · simp [h]
    · simp [hg a h]
  unfold Cancels
  rw [he]
  exact ⟨fun _ => 0, fun z => (hz z).symm, integrable_zero _ _ _, integral_zero _ _⟩

variable {I : Set (EllipticCase.{0,0,0,0} F)} (hM : M.Inputs)
    (ih : InductionHypothesis G I) (hc : X.aux.Covered W.b I)
    (hI : X.aux.InvariantPeriods m W.b)
    (hp : Projects V (f 1) g) (hg : g ∈ T.adm) (hf : ∀ z, f z ∈ U.adm)
    (ht : ∀ z x, (f z).val x = (f 1).val (shift z x))

include hM ih hc hI hp hg hf ht in
/-- Remove precisely the unassigned part from (2.7), on the full extended
basis, and retain the chosen coefficient times its test value. -/
theorem extract (hn : N.Cancels) :
    m.Integrates (fun z => ∑ᶠ d, L.row R d z)
      ((X.fixed W.b).bEll ⟨B.i, B.ambient⟩ e * A.endoscopic e g) := by
  have ht' := X.aux.stable hM W.solves ih hc hI (X.root f g hp hg hf ht)
    ⟨B.i, B.ambient⟩ ⟨B.i, B.ambient⟩
  have hs : (X.fixed W.b).FormSupport elliptic := ((W.supported ⟨_, X.tgt⟩).2 elliptic).1
  have hb := (((geometricExpansion (X.fixed W.b)).1 elliptic hs).2.2.2.1 g).2.2
  have he := residual_full (X.fixed W.b) hs ⟨B.i, B.ambient⟩ g
  rw [← add_finsum_cond_ne e hb] at he
  change m.Integrates (fun z => (X.plain W.b).residualForm elliptic ⟨B.i, B.ambient⟩ (f z) *
    weight (ζ := χ) z) ((X.fixed W.b).residualForm elliptic ⟨B.i, B.ambient⟩ g) at ht'
  rw [he] at ht'
  have hsub := ht'.sub hn
  rw [add_sub_cancel_right] at hsub
  exact hsub.congr fun z => by rw [N.group, add_sub_cancel_left]

include hM ih hc hI hp hg hf ht in
/-- Coefficient comparison before applying (2.12). -/
theorem plain (hn : N.Cancels) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hne : A.endoscopic e g ≠ 0) :
    (Function.support (O.summand R)).Finite ∧
      (X.fixed W.b).bEll ⟨B.i, B.ambient⟩ e = ∑ᶠ d, O.summand R d := by
  obtain ⟨hfin, hi⟩ := L.integrates_plain R hsc N.finite hne
  have h := N.extract hM ih hc hI hp hg hf ht hn
  exact ⟨hfin, mul_right_cancel₀ hne (h.unique hi (fun _ => rfl))⟩

include hM ih hc hI hp hg hf ht in
/-- With the support and matched coefficient comparison on the descendants,
this gives the stable descent formula in quotient normalization. -/
theorem quotientFormula (hn : N.Cancels) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hne : A.endoscopic e g ≠ 0) (hb : O.Compares) : Y.QuotientFormula R := by
  unfold StableSum.QuotientFormula
  rw [← O.summand_eq R hb]
  exact N.plain hM ih hc hI hp hg hf ht hn hsc hne

end Partition
end CharacterReduction
end Langlands.Stabilization.Geometric.Descent
