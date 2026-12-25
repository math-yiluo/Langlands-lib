import Langlands.Endoscopy.CoTempered.OrderedConjugation
import Langlands.Endoscopy.Tempered.SignedCyclesProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar

/-! # The signed cycle chart as a change of variables for the Levi twist -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers Tempered MeasureTheory
open scoped Classical
universe u v k i g r o a d

namespace OrderedProduct

private theorem addFlip (e t : ZMod 2) : flipBy (fun x => x + 1) e t = e + t := by
  revert e t
  decide

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {D : B.Transfers.{u,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {U : R.linear.Twists p} {w : p.Weyl}

private theorem cycles_exist (w : p.Weyl) : ∃ C, Cycles w C := by
  obtain ⟨C, l, _, hs, hr, _, ha, hb⟩ := signedCycles.{0,0,_} w.perm.symm w.flip
  refine ⟨C, fun j => (hs j).1, hr, ?_, fun j => (hs j).2, ?_⟩
  · have hf : signedAction id w.perm.symm w.flip p.gl = p.gl := by
      funext t
      simp [signedAction, flipBy, SignedTensor.source w.preserves t]
    intro j t
    simpa [CycleCoordinates.read, flipBy] using (hb id (fun _ => rfl) p.gl hf j).1 t
  · intro j t
    have hi : Function.Involutive (fun x : ZMod 2 => x + 1) := by
      unfold Function.Involutive
      decide
    have h := (ha _ hi (fun _ => 0)).2.2 j t
    simp only [CycleCoordinates.read, signedAction, addFlip, add_zero, (hs j).1] at h
    by_cases ht : t = Fin.last (C.m j)
    · subst t
      rw [finRotate_last, (hs j).1, ite_eq_left rfl]
      rw [ite_eq_left rfl] at h
      exact (show ∀ b c e : ZMod 2, b + c = e → c + 0 = b + e by decide) _ _ _ h
    · rw [ite_eq_right ht] at h ⊢
      exact (show ∀ b c e : ZMod 2, b + c = e → c + e = b + 0 by decide) _ _ _ h

private theorem multEntry {B : Type*} {X : B → Type g} [∀ b, Group (X b)]
    (θ : ∀ b, MulAut (X b)) {b c : B} (h : b = c) (e : ZMod 2) (y z : X b) :
    SignedTensor.entry (fun b => ⇑(θ b)) h e (y * z) =
      SignedTensor.entry (fun b => ⇑(θ b)) h e y * SignedTensor.entry (fun b => ⇑(θ b)) h e z := by
  subst c
  by_cases he : e = 0 <;> simp [SignedTensor.entry, flipBy, he]

private theorem nextEntry {I B : Type*} {X : B → Type g} (θ : ∀ b, X b → X b)
    (d : I → B) (z : ∀ i, X (d i)) {b : B} {i j t : I} (ht : t = j)
    (h : d t = d i) (hj : b = d j) (hi : b = d i) (hθ : Function.Involutive (θ (d i)))
    (a n c e : ZMod 2) (hs : a + n = c + e) (y : X b)
    (hz : z j = SignedTensor.entry θ hj n y) :
    SignedTensor.entry θ h a (z t) = SignedTensor.entry θ hi c (flipBy (θ b) e y) := by
  subst t
  rw [hz]
  suffices ∀ {b u v : B} (h : u = v) (hj : b = u) (hi : b = v), Function.Involutive (θ v) →
      ∀ y : X b, SignedTensor.entry θ h a (SignedTensor.entry θ hj n y) =
        SignedTensor.entry θ hi c (flipBy (θ b) e y) from this h hj hi hθ y
  intro b u v h hj hi hv y
  subst v
  subst u
  simp only [SignedTensor.entry, flipBy_flipBy hv, hs]

variable (T : LeviCycles.Blocks.{u,v,k,i,g,max g r,o,d,g} U w)
    {e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p}

private theorem mult_chart (he : Reads (R := R) T e) (y z : ∀ j, (T.X j).X) :
    e (y * z) = e y * e z := by
  funext i
  obtain ⟨⟨j,t⟩, rfl⟩ := T.C.pos.surjective i
  rw [Pi.mul_apply, he, he, he, Pi.mul_apply, map_mul, Pi.mul_apply]
  exact multEntry U.θ _ _ _ _

private theorem twist_alpha (j : Fin T.C.n) (y : (T.X j).X) (t : Fin (T.C.m j + 1)) :
    T.α j (T.η j y) t = flipBy (U.θ (p.gl (T.C.pos ⟨j,0⟩)))
      (if t = Fin.last (T.C.m j) then T.C.sign j else 0)
      (T.α j y (finRotate (T.C.m j + 1) t)) := by
  obtain ⟨shift, wrap, _⟩ := (T.transfer j).2
  induction t using Fin.lastCases with
  | last =>
    rw [wrap, ite_eq_left rfl, finRotate_last]
    by_cases h : T.C.sign j = 0 <;> simp [LeviCycles.wrap, flipBy, h]
  | cast t =>
    have h : finRotate (T.C.m j + 1) t.castSucc = t.succ := by
      ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last t).ne]
      simp
    rw [shift, ite_eq_right (Fin.castSucc_lt_last t).ne, h, flipBy_zero]

private theorem twist_chart (hl : R.SignedLifts p U) (hi : ∀ j, Function.Involutive (U.θ (p.gl j)))
    (hc : Cycles w T.C) (he : Reads (R := R) T e) (z : ∀ j, (T.X j).X) (h : (B.group p.residual).X) :
    (R.lift p w).act (e z, h) = (e (fun j => T.η j (z j)), h) := by
  rw [hl]
  refine Prod.ext ?_ rfl
  funext i
  obtain ⟨⟨j,t⟩, rfl⟩ := T.C.pos.surjective i
  change SignedTensor.entry (fun b => ⇑(U.θ b)) (SignedTensor.source w.preserves (T.C.pos ⟨j,t⟩))
    (w.flip (T.C.pos ⟨j,t⟩)) (e z (w.perm.symm (T.C.pos ⟨j,t⟩))) =
      e (fun j => T.η j (z j)) (T.C.pos ⟨j,t⟩)
  rw [he, twist_alpha]
  exact nextEntry (fun b => ⇑(U.θ b)) p.gl (e z) (hc.step j t) _ _ _ (hi (T.C.pos ⟨j,t⟩))
    _ _ _ _ (hc.transport j t) _ (he z j _)

private theorem continuous_twist (hl : R.SignedLifts p U) (j : Fin p.t) :
    Continuous (U.θ (p.gl j)) := by
  let w : p.Weyl := ⟨fun _ => 1, Equiv.refl _, fun _ => rfl⟩
  let ι : R.linear.points (p.gl j) → R.linear.tuples p :=
    Pi.mulSingle (M := fun i => R.linear.points (p.gl i)) j
  have hι : Continuous ι := continuous_mulSingle (A := fun i => R.linear.points (p.gl i)) j
  have h : (fun y => ((R.lift p w).act (ι y, 1)).1 j) = ⇑(U.θ (p.gl j)) := by
    funext y
    rw [hl]
    change flipBy (U.θ (p.gl j)) 1 (ι y j) = _
    simp [ι, flipBy]
  rw [← h]
  exact (continuous_apply j).comp ((R.lift p w).act.continuous.comp
    (hι.prodMk continuous_const)).fst

/-- Currying a finite product over a dependent sum gives the iterated product. -/
private theorem measurePreserving_curry {J : Type*} [Fintype J] {K : J → Type*}
    [∀ j, Fintype (K j)] {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun j (_ : K j) => X j))
      (Measure.pi fun p : Σ j, K j => μ p.1)
      (Measure.pi fun j => Measure.pi fun _ : K j => μ j) := by
  let e := MeasurableEquiv.piCurry (fun j (_ : K j) => X j)
  refine ⟨e.measurable, e.map_apply_eq_iff_map_symm_apply_eq.mpr (Measure.pi_eq ?_)⟩
  intro s _
  have pre : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun j => Set.univ.pi (fun k : K j => s ⟨j, k⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h j k => h ⟨j, k⟩, fun h p => h p.1 p.2⟩
  rw [MeasurableEquiv.map_apply, pre, Measure.pi_pi, Fintype.prod_sigma]
  simp only [Measure.pi_pi]

private theorem entry_haar {A : Type*} (G : A → LocalGroup.{g}) (θ : ∀ b, MulAut (G b).X)
    {b c : A} (h : b = c) (a : ZMod 2) [SecondCountableTopology (G c).X]
    (hc : Continuous (θ c)) (hi : Function.Involutive (θ c)) :
    MeasurePreserving (SignedTensor.entry (fun b => ⇑(θ b)) h a) (G b).haar (G c).haar := by
  subst c
  change MeasurePreserving (fun x => if a = 0 then x else θ b x) (G b).haar (G b).haar
  by_cases he : a = 0
  · simp only [ite_eq_left he]
    exact MeasurePreserving.id _
  · have hinv : ⇑(θ b).symm = ⇑(θ b) := funext fun x =>
      (θ b).injective (((θ b).apply_symm_apply x).trans (hi x).symm)
    let E : (G b).X ≃ₜ* (G b).X :=
      ⟨θ b, hc, by change Continuous (θ b).symm; rw [hinv]; exact hc⟩
    simp only [ite_eq_right he]
    exact RankinSelberg.measurePreserving_involutive_automorphism E hi (G b).haar

set_option maxHeartbeats 2200000 in
private theorem chart_haar (F : R.LeviFactors p) (hl : R.SignedLifts p U)
    (hi : ∀ j, Function.Involutive (U.θ (p.gl j))) (he : Reads (R := R) T e) :
    letI := F.countGL
    MeasurePreserving e (Measure.pi fun j => (T.X j).haar) (R.linear.glGroup p).haar := by
  let := F.countGL
  let I := fun j => Fin (T.C.m j + 1)
  let G := fun b => R.linear.group (B.C.dim b)
  let P := fun j => p.gl (T.C.pos ⟨j,0⟩)
  let _ : ∀ j, SecondCountableTopology (G (P j)).X := fun j => F.countGL (T.C.pos ⟨j,0⟩)
  have hα : ∀ j, MeasurePreserving (T.α j) (T.X j).haar
      (Measure.pi fun _ : I j => (G (P j)).haar) := by
    intro j
    obtain ⟨_, _, _, _, hm, _⟩ := (T.transfer j).2
    exact hm
  have h₁ := measurePreserving_pi (fun j => (T.X j).haar)
    (fun j => Measure.pi fun _ : I j => (G (P j)).haar) (f := fun j => ⇑(T.α j)) hα
  have h₂ := (measurePreserving_curry (K := I) (fun j => (G (P j)).haar)).symm
  have h₃ := measurePreserving_pi (fun t : Sigma I => (G (P t.1)).haar)
    (fun t => (G (p.gl (T.C.pos t))).haar)
    (f := fun t => SignedTensor.entry (fun b => ⇑(U.θ b)) (T.label t.1 t.2).symm (T.C.change t.1 t.2))
    (fun t => entry_haar G U.θ (T.label t.1 t.2).symm (T.C.change t.1 t.2)
      (continuous_twist hl (T.C.pos t)) (hi (T.C.pos t)))
  have h₄ := measurePreserving_piCongrLeft (fun i => (G (p.gl i)).haar) T.C.pos
  have hm := h₄.comp (h₃.comp (h₂.comp h₁))
  suffices ∀ {f : (∀ j, (T.X j).X) → R.linear.tuples p},
      (∀ z j t, f z (T.C.pos ⟨j,t⟩) = e z (T.C.pos ⟨j,t⟩)) →
      MeasurePreserving f (Measure.pi fun j => (T.X j).haar) (R.linear.glGroup p).haar →
      MeasurePreserving e (Measure.pi fun j => (T.X j).haar) (R.linear.glGroup p).haar by
    refine this ?_ hm
    intro z j t
    rw [he]
    exact Equiv.piCongrLeft_apply_apply _ _ _ _
  intro f hf hm
  have hfe : f = ⇑e := by
    funext z i
    obtain ⟨⟨j,t⟩, rfl⟩ := T.C.pos.surjective i
    exact hf z j t
  exact hfe ▸ hm

end OrderedProduct

open OrderedProduct

set_option maxHeartbeats 2000000 in
theorem orderedConjugation : OrderedConjugationStatement.{u,v,k,i,g,r,o,a,d} := by
  intro W _ _ K B x p w
  refine ⟨cycles_exist w, ?_⟩
  intro D R F U hl hi T hc
  let := F.countGL
  intro e he
  exact ⟨mult_chart T he, chart_haar T F hl hi he, twist_chart T hl hi hc he⟩

end Langlands.Endoscopy.CoTempered
