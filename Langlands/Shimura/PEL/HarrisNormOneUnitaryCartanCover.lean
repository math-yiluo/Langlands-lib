import Langlands.Shimura.PEL.HarrisNormOneConcreteCartanCoordinates
import Langlands.Shimura.Unitary.HarrisRegularCartanCover

/-! # The regular multiplier-one Cartan cover in exponential coordinates -/

noncomputable section

open Algebra NumberField Set
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)
  {l m : ℕ} (eEll : Fin l ≃ J × Fin (r + 2)) (eSplit : Fin (m + 1) ≃ J × Fin (r + 2))

local notation "n" => (r + 2)
local notation "d" => re C.distinguished
local notation "G₁" => normOne D.rationalInvolution
local notation "ι" => harrisNormOneReindexedUnitaryInclusion D C re
local notation "exp₁" => harrisNormOneMatrixExponential D C

/-- The multiplier-one regular locus is covered up to conjugacy by the bounded elliptic
parameters and the positive split ray with bounded remaining angles. -/
def HarrisNormOneUnitaryCartanCoverStatement : Prop :=
  eSplit 0 = (d, 0) → ∀ g : G₁, g ∈ normOneUnitary D.rationalInvolution →
  IsRegularSemisimple D C g.val →
    (∃ x : Fin l → ℝ, (∀ i, |x i| < 2 * Real.pi) ∧
      IsConj g.val (exp₁ (harrisNormOneEllipticGenerator D C re eEll x)).val) ∨
    (∃ (t : ℝ) (x : Fin m → ℝ), 0 < t ∧ (∀ i, |x i| < 2 * Real.pi) ∧
      IsConj g.val (exp₁ (harrisNormOneSplitGenerator D C re eSplit (Fin.cons t x))).val)

theorem harrisNormOneUnitaryCartanCover : HarrisNormOneUnitaryCartanCoverStatement D C re eEll eSplit := by
  intro he g hg hreg
  let e := (D.harrisNormOneGroupChart C).trans (harrisUnitaryReindex re C.distinguished)
  let u := e ⟨g, hg⟩
  have hu : ι u = g := by
    change (e.symm (e ⟨g, hg⟩)).val = g
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hmatrix := normOneMatrixRealization_reindexedUnitaryInclusion D C re u
  rw [hu] at hmatrix
  have hregular : u ∈ harrisUnitaryRegularSet n J d := by
    intro j
    have h := hreg (re.symm j)
    have heq : pointMatrices D C g.val (re.symm j) = harrisUnitaryMatrix u j := by
      have h := congrFun hmatrix (re.symm j)
      change pointMatrices D C g.val (re.symm j) = harrisUnitaryMatrix u (re (re.symm j)) at h
      rwa [Equiv.apply_symm_apply] at h
    rw [heq] at h
    change (harrisUnitaryMatrix u j).charpoly.Separable
    exact (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
      (IsAlgClosed.splits _)).mp h
  have hconj (q y : HarrisUnitaryGroup n J d) (h : q⁻¹ * y * q = u) : IsConj g.val (ι y).val := by
    apply IsConj.symm
    refine isConj_iff.mpr ⟨(ι q).val⁻¹, ?_⟩
    simpa only [hu, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      congrArg (fun z => (ι z).val) h
  rcases harrisRegularCartanCover (r := r) hregular with hell | hsplit
  · obtain ⟨⟨q, a⟩, ⟨-, ha⟩, h⟩ := hell
    let x (i : Fin l) := a (eEll i).1 (eEll i).2
    have hx : harrisCartanParameterReindex eEll x = a := by
      funext j i
      simp [x]
    refine Or.inl ⟨x, fun i => abs_lt.mpr (ha.1 _ _), ?_⟩
    rw [harrisNormOneEllipticExponential_eq_chart, hx]
    exact hconj q _ h
  · obtain ⟨⟨q, a⟩, ⟨-, ha⟩, h⟩ := hsplit
    let y (i : Fin (m + 1)) := a (eSplit i).1 (eSplit i).2
    let x (i : Fin m) := y i.succ
    have hy : Fin.cons (a d 0) x = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [y, he]
      · exact Fin.cons_succ _ _ _
    have ha' (j : J) (i : Fin n) :
        a j i ∈ if j = d ∧ i = 0 then Ioi (0 : ℝ) else Ioo (-(2 * Real.pi)) (2 * Real.pi) :=
      ha.1 j i
    have hangle (i : Fin m) : |x i| < 2 * Real.pi := by
      have hne : ¬ ((eSplit i.succ).1 = d ∧ (eSplit i.succ).2 = 0) := by
        intro hi
        exact Fin.succ_ne_zero i (eSplit.injective ((Prod.ext hi.1 hi.2).trans he.symm))
      exact abs_lt.mpr (by
        simpa only [ite_eq_right hne, mem_Ioo] using ha' (eSplit i.succ).1 (eSplit i.succ).2)
    have hx : harrisCartanParameterReindex eSplit y = a := by
      funext j i
      simp [y]
    refine Or.inr ⟨a d 0, x, by simpa using ha' d 0, hangle, ?_⟩
    rw [harrisNormOneSplitExponential_eq_chart, hy, hx]
    exact hconj q _ h

end Langlands.Shimura.KottwitzReal
