import Langlands.Stabilization.Geometric.OrdinaryHyperspecial
import Langlands.Stabilization.Geometric.OrdinaryStableRowsProof
import Langlands.Stabilization.Geometric.UnramifiedLeviTransferProof

/-! # Reindexing the ordinary expansion at a common enlarged level -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]

namespace UnramifiedLeviSystem.EllipticTable

variable {S : Finset (Place F)} {B : CoefficientCase.{0,0,0,0} F}

private theorem BoundedRow.sum {Y : B.Enlargement S} {q : B.G.toMultipleGroup.IsQuasiSplit}
    {δ : B.D.ΔE} {s : Y.I.Stable → ℂ} {α : Type} {cls : Finset α} {b u : α → ℂ}
    (H : BoundedRow Y q δ s cls b u) :
    (∑ᶠ l ∈ Y.I.stableEllipticClasses Y.C, Y.C.bEll q (Y.I.productE δ l) * s l) =
      ∑ l ∈ cls, b l * u l := by
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := cls.map H.index), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Set.indicator_of_mem (H.domain l hl), H.coeff l hl, H.value l hl]
  · intro l hl
    rw [Function.mem_support] at hl
    by_cases h : l ∈ Y.I.stableEllipticClasses Y.C
    · rw [Set.indicator_of_mem h] at hl
      exact H.support l h hl
    · exact (hl (Set.indicator_of_notMem h _)).elim

namespace Realization

variable {X : UnramifiedLeviSystem.{0,0,0}} {ι Λ : Type} {P : X.EllipticTable ι Λ}
    {t : ∀ p, X.endo p → ℂ} {L : OrbitalLevis B} {Y : L.Level S} {W : L.WeylOrders}
    {q : B.G.toMultipleGroup.IsQuasiSplit}
    {hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit}
    {sM : ∀ j, (Y.sub j).I.Stable → ℂ} {δ : ι → B.D.ΔE}
    (H : P.Realization t Y W q hM sM δ)

include H

private theorem unit_sum (a : ι) :
    Y.stableUnitRow q (δ a) = P.weight none * ∑ l ∈ P.cls a none,
      P.bS a none l * (X.withTransferred t).stableFunction (P.pair none) l := by
  rw [weight, one_mul]
  refine (H.unit a).sum.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [(X.withTransferred t).stableFunction_eq _ H.quasi H.unram,
    Finset.sum_eq_zero (fun e _ => (e.property (H.unique e.val)).elim), sub_zero]
  rfl

private theorem proper_sum (a : ι) (j : Λ) :
    L.stableTerm (H.levi j) (Y.sub (H.levi j)).I (Y.sub (H.levi j)).C
      (hM (H.levi j)) (sM (H.levi j)) (δ a) =
      ∑ l ∈ P.cls a (some j), P.bS a (some j) l *
        (X.withTransferred t).stableFunction (P.pair (some j)) l := by
  let c := (Y.sub (H.levi j)).I.leviStableCoefficient (Y.sub (H.levi j)).C
    (hM (H.levi j)) (sM (H.levi j))
  trans ∑ᶠ n, masked L (H.levi j) (δ a) n * c n
  · by_cases h : δ a ∈ L.Δ <;> simp [OrbitalLevis.stableTerm, masked, h, c]
  have hf : Function.support (fun n => masked L (H.levi j) (δ a) n * c n) ⊆
      ↑((P.res a j).support.map (H.basis j)) :=
    fun _ h => H.support a j (mul_ne_zero_iff.mp h).1
  rw [finsum_eq_sum_of_support_subset _ hf, Finset.sum_map]
  simp only [bS, Finset.sum_mul]
  rw [Finset.sum_comm (s := P.cls a (some j))]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [H.restriction, show c (H.basis j n) = _ from (H.proper a j n hn).sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

private theorem combined [Fintype Λ] (a : ι) :
    Y.stableUnitRow q (δ a) + Y.properStableRow W hM sM (δ a) =
      ∑ j, P.weight j * ∑ l ∈ P.cls a j,
        P.bS a j l * (X.withTransferred t).stableFunction (P.pair j) l := by
  let : Fintype L.Index := Fintype.ofEquiv Λ H.levi
  rw [Fintype.sum_option, H.unit_sum a, OrbitalLevis.Level.properStableRow,
    finsum_eq_sum_of_fintype]
  congr 1
  symm
  refine Fintype.sum_equiv H.levi _ _ fun j => ?_
  rw [H.ratio, H.proper_sum]
  rfl

end Realization

end UnramifiedLeviSystem.EllipticTable

private theorem LargeSetting.expansion {x : GeometricSetting F} (A : LargeSetting x)
    (q : x.G.toMultipleGroup.IsQuasiSplit) (p : x.ζ.Part x.V) : A.Expansion q p := by
  obtain ⟨hs, hz⟩ := (ordinaryStableRows A.inputs A.R A.Q A.localInputs A.closed A.i
    A.included A.good A.products A.global A.factors q).2 p
  refine ⟨hz, hs.mono ?_⟩
  intro S he h ι Λ _ d X P t hfit a
  obtain ⟨H⟩ := hfit
  exact (he h (d a)).trans (H.combined a)

/-- Derive the coefficient expansion and vanishing at large `V`, then apply the
hyperspecial independence hypothesis at one common enlargement. -/
theorem ordinaryHyperspecial : OrdinaryHyperspecialStatement := by
  refine ⟨fun A => A.expansion, ?_⟩
  intro hind F _ _ _ G Z ζ V T D₁ D₂ A B q p e hbasis hcommon
  obtain ⟨zeroA, rowsA⟩ := A.expansion q p
  obtain ⟨zeroB, rowsB⟩ := B.expansion q p
  obtain ⟨S₀, h₀⟩ := eventually_atTop.1 (rowsA.and rowsB)
  obtain ⟨S, hS, h, X, t, E, E', τ, hf, hw, Λ, inst, P, fitA, fitB⟩ := hcommon S₀
  let : Fintype Λ := inst
  obtain ⟨expandA, expandB⟩ := h₀ S hS
  exact hind D₁ D₂ A.C B.C p e hbasis X t E E' τ hf hw Finset.univ P.weight P.pair P.cls P.bS
    (expandA h Subtype.val P X.transferred fitA) (expandB h (fun d => (e d).val) P t fitB)
    zeroA zeroB

end Langlands.Stabilization.Geometric
