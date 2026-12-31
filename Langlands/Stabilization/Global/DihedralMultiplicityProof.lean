import Langlands.Stabilization.Global.DihedralMultiplicity
import Langlands.Stabilization.Global.HeckeSplitProof
import Langlands.Stabilization.Global.HeckeJointProof
import Langlands.Stabilization.Global.HeckeDiscreteProof
import Langlands.Stabilization.Global.HeckeOrdinaryProof
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.Stabilization.Global.HeckeMultiplicityTrace
import Langlands.Stabilization.Global.JointTensorProof
import Langlands.Stabilization.Global.HeckeFamilyProductProof
import Langlands.Stabilization.Global.PlaceTestsProof

/-! # Counting isotypic copies by isolating local tuples -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
open HeckeSpectrum HeckeDiagram Spectral
universe r u v w k z

namespace Dihedral.PacketTest

section Counting
variable {α β : Type*} (l : α → Option β) (p : α → ℕ)

private theorem finite_label (hp : ∀ a, 0 < p a) (b : β) (g : α → ℂ) (hg : Summable g)
    (h : ∀ a, l a = some b → g a = (p a : ℂ)) : {a | l a = some b}.Finite := by
  have small : ∀ᶠ a in cofinite, ‖g a‖ < 1 :=
    hg.tendsto_cofinite_zero.norm.eventually (gt_mem_nhds (by simp))
  apply (eventually_cofinite.mp small).subset
  intro a ha
  change ¬ ‖g a‖ < 1
  rw [h a ha, Complex.norm_natCast, not_lt]
  exact_mod_cast hp a

private theorem sum_labels [Fintype β] (L : β → Finset α)
    (hL : ∀ b a, a ∈ L b ↔ l a = some b) (χ : α → ℂ) (w : β → ℂ)
    (hχ : ∀ a, χ a = match l a with | none => 0 | some b => w b) :
    HasSum (fun a => (p a : ℂ) * χ a) (∑ b, ((∑ a ∈ L b, p a : ℕ) : ℂ) * w b) := by
  let g (b : β) (a : α) : ℂ := if l a = some b then (p a : ℂ) * w b else 0
  have hg (b : β) : HasSum (g b) (((∑ a ∈ L b, p a : ℕ) : ℂ) * w b) := by
    have hs : HasSum (g b) (∑ a ∈ L b, g b a) :=
      hasSum_sum_of_ne_finset_zero fun a ha => ite_eq_right (mt (hL b a).mpr ha)
    rw [Nat.cast_sum, Finset.sum_mul]
    convert hs using 1
    exact Finset.sum_congr rfl fun a ha => (ite_eq_left ((hL b a).mp ha)).symm
  have he : (fun a => (p a : ℂ) * χ a) = fun a => ∑ b, g b a := by
    funext a
    rw [hχ a]
    cases h : l a <;> simp [g, h]
  rw [he]
  exact hasSum_sum (fun b _ => hg b)

private theorem sign_count (hp : ∀ a, 0 < p a) (b : β) (L : Finset α)
    (hL : ∀ a, a ∈ L ↔ l a = some b) (ε : Prop) [Decidable ε] :
    (∑ a ∈ L, p a) = (if ε then 1 else 0) ↔
      if ε then ∃ a, p a = 1 ∧ ∀ a', l a' = some b ↔ a' = a
      else ∀ a, l a ≠ some b := by
  have bound : L.card ≤ ∑ a ∈ L, p a := by
    calc
      _ = ∑ _a ∈ L, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => hp a
  split_ifs with hε
  · constructor
    · intro he
      have pos : 0 < L.card := by
        apply Finset.card_pos.mpr
        by_contra! hn
        simp [hn] at he
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show L.card = 1 by omega)
      exact ⟨a, by simpa using he, fun a' => (hL a').symm.trans Finset.mem_singleton⟩
    · rintro ⟨a, ha, he⟩
      have eq : L = {a} := Finset.ext fun a' =>
        (hL a').trans ((he a').trans Finset.mem_singleton.symm)
      rw [eq, Finset.sum_singleton, ha]
  · constructor
    · intro he a ha
      have pos := Finset.card_pos.mpr (show L.Nonempty from ⟨a, (hL a).mpr ha⟩)
      omega
    · intro he
      have eq : L = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => he a ((hL a).mp ha)
      rw [eq, Finset.sum_empty]

end Counting

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S : Finset (FinitePlace F)} {f : X.Level S}
  (R : PacketTest.{k,z} X S f) (D : HeckeDiscrete X) (t : ℝ) (c : Dihedral.Class X)
  (l : D.parts id t c → Option R.Labels)

omit [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] in
private theorem isolatingLevel (sep : R.Separates) (ord : X.D.θ = .refl _) (b : R.Labels) :
    ∃ (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h ∧
      ∀ b', R.productTrace b' h = if b' = b then 1 else 0 := by
  choose h hh using fun v => sep v (b v)
  have ht : R.product.TwistPreserves := by
    intro x hx
    rw [ord]
    exact hx
  have hl := ((jointTensor heckeFamilyProduct placeTests R.infinity).2 R.product h).2 ht
  rw [R.level, R.finite] at hl
  refine ⟨h, ⟨R.product.tensor h, hl⟩, rfl, fun b' => ?_⟩
  unfold productTrace
  split_ifs with he
  · subst b'
    exact Finset.prod_eq_one fun v _ => (hh v (b v)).trans (ite_eq_left rfl)
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ v) ((hh v (b' v)).trans (ite_eq_right hv))

private theorem countCopies (I : X.U.ClassParts X.D) (sep : R.Separates)
    (fac : R.CopyProducts D t c l) (hp : ∀ a : D.parts id t c, 0 < D.mult a.val)
    (hsum : ∀ u : X.Level S, HasSum (fun a : D.parts id t c =>
      (D.mult a.val : ℂ) * D.character a.val (includeLevel u)) (I (includeLevel u) c)) :
    ∃ m, R.Counts D t c l m ∧ R.Presents I c m ∧
      (∀ n, R.Presents I c n ↔ n = m) ∧ (m = R.multiplicity ↔ R.SignRule D t c l) := by
  have fin (b : R.Labels) : {a | l a = some b}.Finite := by
    obtain ⟨h, u, hu, hh⟩ := R.isolatingLevel sep D.ordinary b
    refine finite_label l _ hp b _ (hsum u).summable (fun a ha => ?_)
    simp [fac a h u hu, ha, hh]
  let L := fun b => (fin b).toFinset
  have hL (b : R.Labels) (a : D.parts id t c) : a ∈ L b ↔ l a = some b :=
    (fin b).mem_toFinset
  let m := fun b => ∑ a ∈ L b, D.mult a.val
  have pres : R.Presents I c m := by
    intro h u hu
    exact (hsum u).unique (sum_labels l (fun a => D.mult a.val) L hL
      (fun a => D.character a.val (includeLevel u)) (fun b => R.productTrace b h)
      (fun a => by rw [fac a h u hu]; cases l a <;> rfl))
  refine ⟨m, fun b => ⟨L b, hL b, rfl⟩, pres, fun n => ⟨fun hn => ?_, ?_⟩, ?_⟩
  · funext b
    obtain ⟨h, u, hu, hh⟩ := R.isolatingLevel sep D.ordinary b
    have eq := (hn h u hu).symm.trans (pres h u hu)
    simpa [hh] using eq
  · rintro rfl
    exact pres
  · rw [funext_iff]
    exact forall_congr' fun b => sign_count l _ hp b (L b) (hL b) (R.globalSign b = 1)

end Dihedral.PacketTest

/-- The isotypic counts give the unique discrete coefficients, and agree with
split type (a) precisely for one copy at positive sign and none otherwise. -/
theorem dihedralMultiplicity : DihedralMultiplicityStatement.{r,u,v,w,k,z} := by
  intro F _ _ Idx A G H i t ht X _ _ D c S hS V _ _ _ _ _ _ κ L _ _ ord spectral empty covers
    traceClass counted f R l sep fac
  refine R.countCopies D t c l (invariantClasses H i t) sep fac (fun a => D.mult_pos counted a.val) ?_
  obtain ⟨M, ⟨hM, -, hcmp⟩, -⟩ := (heckeSplit.{v,w,0,0} fixedRadius heckeJoint heckeOrdinary
    heckeLevels heckeDiscrete X L S (D.level S hS) t ((G.C i).invariant t) (G.R i t)
    (invariantClasses H i t) spectral (H.trace i t ht) (invariant_expands H i t ht) id c).2
    ord D rfl covers traceClass
  intro u
  obtain ⟨-, -, -, -, hzero, hsplit, -⟩ := hcmp u
  change Finsupp.mapDomain id (invariantClasses H i t (includeLevel u)) c = _ at hsplit
  rw [Finsupp.mapDomain_id, hzero empty, add_zero] at hsplit
  rw [hsplit.trans (hM (includeLevel u)).2]
  exact (D.fibreTrace id t c (includeLevel u) (traceClass _)).2

end Langlands.Stabilization.Global
