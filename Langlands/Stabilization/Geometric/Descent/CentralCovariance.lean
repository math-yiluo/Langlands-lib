import Langlands.Stabilization.Geometric.CentralTranslates
import Langlands.Stabilization.Geometric.Descent.EllipticTransport
import Langlands.Stabilization.Geometric.Descent.ProperPeriod

/-! # Rational central translation in the elliptic coefficient recursion -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange CoefficientFamilies

variable {F : Type} [Field F] [NumberField F]

/-- A bounded rational central translation and its action on both bases.
The direction is such that evaluation at the new index on `f_z` is
evaluation at the old index on `f`. -/
structure CentralShift (A : GeometricSetting F) where
  centre : GlobalCentre A.G
  z : centre.boundedOutside A.V
  invariant : centre.TranslationInvariant A.Z A.V A.T.space
  basis : BasisTransport A.D A.D
  translates : ∀ f, basis.test f = centre.translateTest A.T invariant z f

/-- A family of translations that commute with transfer to each proper
auxiliary, with the corresponding central point on the auxiliary. -/
structure CentralTransfers (M : CoefficientSystem.{0,0,0,0} F) where
  shifts : ∀ i : ↥M.settings, Set (CentralShift i.val)
  weyl : ∀ i, ∀ _ ∈ shifts i, i.val.ζ.WeylConstant i.val.V
  variation : ∀ i, ∀ _ ∈ shifts i, i.val.D.LocalVariation elliptic
  matching : ∀ i, ∀ _ ∈ shifts i, (M.transfers i).Matches
  transfer : ∀ i, ∀ a ∈ shifts i, ∀ e, ∃ c ∈ shifts (M.next i e),
    ∀ f ∈ i.val.T.adm, ∃ g ∈ (M.next i e).val.T.adm,
      ((M.transfers i).aux e).Match f g ∧
      ((M.transfers i).aux e).Match (a.basis.test f) (c.basis.test g)

namespace CentralTransfers

variable {M : CoefficientSystem.{0,0,0,0} F} (R : CentralTransfers M)
    (b : ∀ i, M.Lower i)

/-- Only the original invariant distribution is required to be unchanged. -/
def InvariantForms : Prop :=
  ∀ i, ∀ a ∈ R.shifts i, ∀ f ∈ i.val.T.adm,
    (M.families i (b i)).invariantForm elliptic f =
    (M.families i (b i)).invariantForm elliptic (a.centre.translateTest i.val.T a.invariant a.z f)

variable {R b} {i : ↥M.settings} {a : CentralShift i.val}
    (hM : M.Inputs) (hb : M.IsSolution b) (hI : R.InvariantForms b)

open PeriodTransfers

include hM hb hI in
theorem invariant_block (ha : a ∈ R.shifts i) (p : i.val.ζ.Part i.val.V)
    (hp : elliptic.allowed p) :
    (M.families i (b i)).invariantBlocks elliptic p =
      a.basis.pull p ((M.families i (b i)).invariantBlocks elliptic (a.basis.part p)) := by
  have hs := ((((coefficientInduction M).2 hM).2 b hb).1 i).2 elliptic |>.1
  have hf : i.val.D.FiniteOnSupports ((M.families i (b i)).invariantBlocks elliptic) := by
    intro A hA
    apply (hs.1 A hA).subset
    rintro t ⟨ht, hx⟩
    exact ⟨fun h => ht (by simp [invariantBlocks, h]), hx⟩
  apply a.basis.compare (R.weyl i a ha) (R.variation i a ha) hf hf _ p hp
  intro f hf'
  rw [a.translates]
  exact hI i a ha f hf'

include hM hb in
theorem proper_block (ha : a ∈ R.shifts i)
    (h : ∀ f ∈ i.val.T.adm, properValue (M := M) b i f =
      properValue (M := M) b i (a.basis.test f))
    (p : i.val.ζ.Part i.val.V) (hp : elliptic.allowed p) :
    (M.families i (b i)).properSum elliptic p =
      a.basis.pull p ((M.families i (b i)).properSum elliptic (a.basis.part p)) := by
  have hs := ((((coefficientInduction M).2 hM).2 b hb).1 i).2 elliptic |>.1
  have hf := (properExpansion (M.families i (b i)) elliptic hs.2.1 hs.2.2).2.1
  exact a.basis.compare (R.weyl i a ha) (R.variation i a ha) hf hf h p hp

include hM hb hI in
theorem residual (ha : a ∈ R.shifts i)
    (h : ∀ f ∈ i.val.T.adm, properValue (M := M) b i f =
      properValue (M := M) b i (a.basis.test f))
    (d : i.val.D.ΔE) (hd : elliptic.allowed d.1) :
    (M.families i (b i)).residualCoordinates elliptic d.1 d.2 =
      (M.families i (b i)).residualCoordinates elliptic (a.basis.endoscopic d).1
        (a.basis.endoscopic d).2 := by
  obtain ⟨p, j⟩ := d
  let C := M.families i (b i)
  have he := a.basis.repr_B p
    (C.invariantBlocks elliptic (a.basis.part p) - C.properSum elliptic (a.basis.part p)) j
  unfold C at he
  rw [map_sub (a.basis.pull p), ← invariant_block hM hb hI ha p hd,
    ← proper_block hM hb ha h p hd] at he
  exact he

include hM hb hI in
theorem auxiliary (ha : a ∈ R.shifts i)
    (h : ∀ f ∈ i.val.T.adm, properValue (M := M) b i f =
      properValue (M := M) b i (a.basis.test f)) (f : i.val.T.space) (hf : f ∈ i.val.T.adm) :
    ProperTransport.auxiliaryForm (M := M) b i f =
      ProperTransport.auxiliaryForm (M := M) b i (a.basis.test f) := by
  let σ : ↥i.val.D.Δ ≃ ↥i.val.D.Δ := a.basis.endoscopic.subtypeEquiv
    (fun d => (a.basis.stable_iff d).symm)
  apply finsum_eq_of_bijective σ σ.bijective
  intro d
  have he : i.val.D.endoscopic (σ d).val (a.basis.test f) = i.val.D.endoscopic d.val f :=
    a.basis.extended d.val.1 d.val.2 f
  by_cases hz : i.val.D.endoscopic d.val f = 0
  · rw [he, hz, mul_zero, mul_zero]
  have hw := R.weyl i a ha
  have hp := allowed_of_eval hw (i.val.D.B d.val.1 d.val.2) hf hz
  have hq := allowed_of_eval hw (i.val.D.B (σ d).val.1 (σ d).val.2)
    (a.basis.adm f hf) (fun h' => hz (he.symm.trans h'))
  have hl := ((localization i.val.D).2.2 hw).2.1
  rw [he, ite_eq_left ((hl d.val).mpr hp), ite_eq_left ((hl (σ d).val).mpr hq)]
  exact congrArg (· * i.val.D.endoscopic d.val f) (residual hM hb hI ha h d.val hp)

include hM hb hI in
/-- Transfer commutes with the action at all proper terms, with no use of
stability of the full residual on a smaller group. -/
theorem proper (i : ↥M.settings) (a : CentralShift i.val) (ha : a ∈ R.shifts i)
    (f : i.val.T.space) (hf : f ∈ i.val.T.adm) :
    properValue (M := M) b i f = properValue (M := M) b i (a.basis.test f) := by
  have hi := R.matching i a ha
  choose c hc ht using R.transfer i a ha
  choose g hg hm hm' using fun e => ht e f hf
  rw [proper_matching hM hb i hi (Equiv.refl _) f g hm,
    proper_matching hM hb i hi (Equiv.refl _) (a.basis.test f)
      (fun e => (c e).basis.test (g e)) hm']
  apply finsum_congr
  intro e
  apply congrArg (fun x : ℂ => (((M.transfers i).aux e).weight : ℂ) * x)
  exact (ProperTransport.lower_eq (i := i) hb e (g e)).trans
    ((auxiliary hM hb hI (hc e) (proper (M.next i e) (c e) (hc e)) _ (hg e)).trans
      (ProperTransport.lower_eq (i := i) hb e ((c e).basis.test (g e))).symm)
termination_by inductionRank i.val.G
decreasing_by exact rank_decreases i e

include hM hb hI

/-- The coefficient in the full ordinary basis is unchanged by the
permutation dual to translation of tests. -/
theorem endoscopic (ha : a ∈ R.shifts i)
    (γ : i.val.D.Γ) (hadm : i.val.D.admissibleΓ γ) :
    (M.families i (b i)).aEndEll γ =
      (M.families i (b i)).aEndEll (a.basis.invariant γ) := by
  obtain ⟨p, j⟩ := γ
  have hp := ((localization i.val.D).2.2 (R.weyl i a ha)).1 _ |>.mp hadm
  by_cases h : i.val.G.toMultipleGroup.IsQuasiSplit
  · have he := a.basis.repr_A p
      ((M.families i (b i)).invariantBlocks elliptic (a.basis.part p)) j
    rw [← invariant_block hM hb hI ha p hp, invariantBlocks, invariantBlocks,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
    have hr := (coefficientRecursion (M.families i (b i))).2.2.2.2.1 h
    unfold aEndEll
    rw [(hr _ _).1, (hr _ _).1]
    exact he
  have he := a.basis.repr_A p ((M.families i (b i)).properSum elliptic (a.basis.part p)) j
  rw [← proper_block hM hb ha (proper hM hb hI i a ha) p hp] at he
  simp only [aEndEll, endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
    decide_eq_false h, Bool.false_eq_true, ite_false, add_zero]
  exact he

/-- Covariance holds on the entire extended endoscopic basis in the
quasi-split case, before restricting to the stable subset. -/
theorem stable (ha : a ∈ R.shifts i) (hq : i.val.G.toMultipleGroup.IsQuasiSplit)
    (d : i.val.D.ΔE) (hd : i.val.D.admissibleΔE d) :
    (M.families i (b i)).bEll hq d =
      (M.families i (b i)).bEll hq (a.basis.endoscopic d) :=
  residual hM hb hI ha (proper hM hb hI i a ha) d
    ((((localization i.val.D).2.2 (R.weyl i a ha)).2.1 d).mp hd)

end CentralTransfers
end Langlands.Stabilization.Geometric.Descent
