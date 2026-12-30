import Langlands.Stabilization.Descent.WeightIndependence
import Langlands.Stabilization.Descent.CoefficientEquationsProof

/-! # Induction on the ambient group for MW VI.5.3 -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global Local.Weighted Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Evaluating a stable distribution on the chosen representatives gives its descent. -/
theorem Input.lift_eq_descend (A : Input F V) (d : Dist A.ordinary) (h : A.IsStable d) :
    A.lift.val.dualMap d = A.descend d h := by
  apply LinearMap.ext
  intro x
  have hx : A.stable.classOf (A.lift.val x) = x := LinearMap.congr_fun A.lift.property x
  exact congrArg (A.descend d h) hx

namespace System

variable {S : System.{u} F V} {X : S.WeightedFamily} {i l : S.Inner} {k : X.K i}

namespace WeightedFamily

/-- During induction the stable form takes its input via the fixed section. -/
private def Independent (X : S.WeightedFamily) (i : S.Inner) (k : X.K i) : Prop :=
  ∀ (b c : X.Scale k) (O : (S.input i.val).Class),
    (X.pair i k).I b (S.SA i O) = (X.pair i k).I c (S.SA i O) ∧
    (X.pair i k).stable b ((S.input i.val).lift.val.dualMap (S.SA i O)) =
      (X.pair i k).stable c ((S.input i.val).lift.val.dualMap (S.SA i O))

/-- Induct on the ambient `dimSC` so the subtraction can keep the same Levi. -/
private def Below (X : S.WeightedFamily) {i : S.Inner} (k : X.K i) : Prop :=
  ∀ (l : S.Inner) (r : X.K l), S.rank (X.pair l r).ambient < S.rank (X.pair i k).ambient →
    X.Independent l r

private theorem Series.sum_eq (Y : X.Series k l) (ih : X.Below k)
    (m : ℕ) (b c : X.Scale k) (P : (S.input l.val).Class) :
    Y.sum m b ((S.input l.val).lift.val.dualMap (S.SA l P)) =
      Y.sum m c ((S.input l.val).lift.val.dualMap (S.SA l P)) := by
  unfold sum endoscopicWeighted
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := ih l (Y.step j).target ((Y.step j).term.smaller (X.pair i k).ambient.property)
  simp only [LinearMap.smul_apply]
  refine congrArg (fun d : Dist (X.top k).ordinary =>
    endoscopicFactor (Y.step j).row.datum.IsElliptic m (matrixCenterIndex (Y.step j).row.datum) • d)
    ?_
  exact congrArg (Y.step j).term.transfer.dualMap (h ((Y.step j).change b) ((Y.step j).change c) P).2

private theorem invariant_eq (hr : X.RationalIdentity)
    (ha : ∀ i : S.Inner, ∀ C, (S.input i.val).coeff C ∈ Submodule.span ℂ (Set.range (X.orbital i)))
    (b c : X.Scale k) (O : (S.input i.val).Class) :
    (X.pair i k).I b ((S.input i.val).invariant O) =
      (X.pair i k).I c ((S.input i.val).invariant O) := by
  have he : Set.EqOn ((X.pair i k).I b) ((X.pair i k).I c) (Set.range (X.orbital i)) := by
    rintro _ ⟨a, rfl⟩
    exact hr i k b c a
  unfold Input.invariant
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => LinearMap.eqOn_span he (ha i _)

private theorem transferred_eq (ht : X.TransferIdentity)
    (hd : ∀ i : S.Inner, ∀ O, S.SA i O ∈ X.allowed i)
    (ih : X.Below k) (b c : X.Scale k) (O : (S.input i.val).Class) :
    let d := S.transferred (fun a => (S.input a).lift) i.val (fun j => S.SA (S.child i.val j)) O
    (X.pair i k).I b d = (X.pair i k).I c d := by
  dsimp only [System.transferred]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨Y, hY⟩ := ht i k j
  unfold Term.contribution
  rw [map_smul, map_smul]
  refine congrArg (fun d : Dist (X.top k).ordinary =>
    (Coefficient.mwCoefficient ((S.family i.val).term j).globalData : ℂ) • d) ?_
  let e := (S.family i.val).term j
  let push := e.transfer.dualMap.comp (S.input (S.child i.val j).val).lift.val.dualMap
  change ((X.pair i k).I b).comp push (e.unionSum (S.SA (S.child i.val j)) O) =
    ((X.pair i k).I c).comp push (e.unionSum (S.SA (S.child i.val j)) O)
  unfold Term.unionSum
  erw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have h := hd (S.child i.val j) P.val
  exact (hY b _ h).trans ((Y.sum_eq ih _ b c P.val).trans (hY c _ h).symm)

private theorem step (hd : ∀ i : S.Inner, ∀ O, S.SA i O ∈ X.allowed i)
    (ha : ∀ i : S.Inner, ∀ C, (S.input i.val).coeff C ∈ Submodule.span ℂ (Set.range (X.orbital i)))
    (hr : X.RationalIdentity) (hs : X.StableRecursion) (ht : X.TransferIdentity)
    (ih : X.Below k) : X.Independent i k := by
  intro b c O
  have h : (X.pair i k).I b (S.SA i O) = (X.pair i k).I c (S.SA i O) := by
    have he : S.SA i = (S.input i.val).invariant -
        S.transferred (fun a => (S.input a).lift) i.val (fun j => S.SA (S.child i.val j)) :=
      S.stableWith_satisfies _ i
    rw [he, Pi.sub_apply, map_sub, map_sub, invariant_eq hr ha b c O,
      transferred_eq ht hd ih b c O]
  refine ⟨h, ?_⟩
  obtain ⟨Y, hY⟩ := hs i k
  have hq := (hY b _ (hd i O)).trans
    ((congrArg₂ (· - ·) h (Y.sum_eq ih 1 b c O)).trans (hY c _ (hd i O)).symm)
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := (X.top k).stable.kernel.mkQ_surjective f
  exact LinearMap.congr_fun hq g

private theorem induction (hd : ∀ i : S.Inner, ∀ O, S.SA i O ∈ X.allowed i)
    (ha : ∀ i : S.Inner, ∀ C, (S.input i.val).coeff C ∈ Submodule.span ℂ (Set.range (X.orbital i)))
    (hr : X.RationalIdentity) (hs : X.StableRecursion) (ht : X.TransferIdentity)
    (n : ℕ) : ∀ (i : S.Inner) (k : X.K i), S.rank (X.pair i k).ambient = n →
      X.Independent i k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro i k rfl
    exact step hd ha hr hs ht fun l r h => ih _ h l r rfl

end WeightedFamily

/-- MW VI.5.3 for two admissible systems, under the stated orbital span,
stability, support, recursion and comparison hypotheses. -/
theorem weightIndependence : WeightIndependenceStatement.{u} := by
  intro F _ _ V S X hst hd ha hr hs ht i k b c O
  have h := WeightedFamily.induction hd ha hr hs ht _ i k rfl b c O
  have ho := hst i _ (hd i O)
  refine ⟨h.1, ho, ?_⟩
  rw [← Input.lift_eq_descend]
  exact h.2

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
