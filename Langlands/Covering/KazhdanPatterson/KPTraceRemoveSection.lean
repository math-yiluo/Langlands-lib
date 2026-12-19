import Langlands.Covering.KazhdanPatterson.KPRealizedRegularReduction
import Langlands.Covering.KazhdanPatterson.KPTraceSymbolProjection
import Langlands.Covering.KazhdanPatterson.KPTraceSectionIsolation

/-! # Removing the regular section test by spherical projection -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson.KPTracePlace
open BaseChange
open scoped Classical
open private dominating from Langlands.Covering.KazhdanPatterson.KPRemoveRegularPlace
open private integral_factor from Langlands.Covering.KazhdanPatterson.KPRemoveAuxiliary
variable {r n : ℕ} [NeZero n] {c : ℤ} {V I : Type} [Fintype V]
  (P : V → KPTracePlace r n c) (Q : Bool → KPTracePlace r n c)
  (s : ∀ v, (P v).TwistedModel) (t : ∀ j, (Q j).TwistedModel) (y : ∀ j, (Q j).Test)
  (p : KPTracePlace r n c) (L : p.Test → ℂ)

/-- A comparison with two fixed auxiliary tests and a variable regular matching pair. -/
def RegularTestComparison : Prop :=
  ∃ (I : Type) (M : I → ℕ) (d : I → ∀ j, (Q j).Term) (a : I → ∀ v, (P v).Term) (e : I → p.Term),
    ∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) → ∀ f : p.Test, p.RegularMatch f →
      HasSum (fun i => auxiliaryWeight P Q s t y M d a x (some i) * p.cover (e i) f)
        (auxiliaryWeight P Q s t y M d a x none * L f)

private theorem auxiliary_dominating (hy : ∀ j, (Q j).IntegralPair (y j))
    (M : I → ℕ) (d : I → ∀ j, (Q j).Term) (a : I → ∀ v, (P v).Term) (x : ∀ v, (P v).Test) :
    ∃ (x' : ∀ v, (P v).Test) (b : ℂ), (∀ v, (P v).Matches (x' v)) ∧
      (∀ i, ∃ k : ℕ, b * auxiliaryWeight P Q s t y M d a x' (some i) = k) ∧
      ∀ i, auxiliaryWeight P Q s t y M d a x (some i) ≠ 0 →
        b * auxiliaryWeight P Q s t y M d a x' (some i) ≠ 0 := by
  obtain ⟨hc,k,hk⟩ := integral_factor Q y hy M d
  let A := ∏ j, (Q j).linear (y j)
  obtain ⟨x',hx',hN,hd⟩ := dominating P s k a x
  have he (z : ∀ v, (P v).Test) (i : I) :
      auxiliaryWeight P Q s t y M d a z (some i) = A * regularCoefficient P s k a z (some i) := by
    simp only [auxiliaryWeight, regularCoefficient, hk, A, mul_assoc]
  refine ⟨x',A⁻¹,hx',?_,?_⟩
  · intro i
    rw [he, inv_mul_cancel_left₀ (show A ≠ 0 from hc)]
    exact hN i
  intro i
  rw [he, he, inv_mul_cancel_left₀ (show A ≠ 0 from hc)]
  exact fun h => hd i (mul_ne_zero_iff.mp h).2

/-- Spectral weights after projecting the regular trace to the ordinary tuple. -/
def ProjectedAuxiliary (z : Fin (r+1) → ℂˣ) : Prop :=
  ∃ (I : Type) (M : I → ℕ) (d : I → ∀ j, (Q j).Term) (a : I → ∀ v, (P v).Term),
    ∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) →
      HasSum (fun i => auxiliaryWeight P Q s t y M d a x (some i))
        (auxiliaryWeight P Q s t y M d a x none) ∧
      ∀ w : StrictWeight (r+1), HasSum (fun i => auxiliaryWeight P Q s t y M d a x (some i) *
        kpCellCharacterSum (weylTupleMultiset z) w)
        (auxiliaryWeight P Q s t y M d a x none * kpCellCharacterSum (weylTupleMultiset z) w)

theorem projectSection (hy : ∀ j, (Q j).IntegralPair (y j)) (hp : p.HasRegularProjection L)
    (h : RegularTestComparison P Q s t y p L) : ∃ z, ProjectedAuxiliary P Q s t y z := by
  obtain ⟨I,M,d,a,e,h⟩ := h
  obtain ⟨m,D,z,k,b,hm,hz,hk,hb,ht⟩ := hp
  let u := fun i : Option I => m (i.map e)
  have hu : u none ≠ 0 := by
    change m none ≠ 0
    intro h0
    simp [kpCellProjection, h0] at hz
  have hs (x : ∀ v, (P v).Test) (hx : ∀ v, (P v).Matches (x v)) :
      HasKPSectionComparison u (auxiliaryWeight P Q s t y M d a x) := by
    intro w
    obtain ⟨f,hf,hl,he⟩ := ht w
    apply (hasSum_mul_left_iff hb).mp
    simpa only [he, hl, u, Option.map_some, Option.map_none, mul_left_comm b] using h x hx f hf
  let M' := fun i => M i * k (e i)
  refine ⟨z,I,M',d,a,fun x hx => ?_⟩
  obtain ⟨x',c',hx',hn,hd⟩ := auxiliary_dominating P Q s t y hy M d a x
  have H := (kpTraceSectionIsolation ((hs x' hx').mul_left c') hn hu
    (fun i => hm (i.map e)) (hs x hx) hd).2 z
  have hh : HasSum (fun i => auxiliaryWeight P Q s t y M' d a x (some i))
      (auxiliaryWeight P Q s t y M' d a x none) := by
    simp only [u, Option.map_some, Option.map_none, hz, hk, mul_one] at H
    refine H.congr_fun fun i => ?_
    simp only [auxiliaryWeight, M', Nat.cast_mul]
    ac_rfl
  exact ⟨hh, fun w => hh.mul_right _⟩

def RemoveSectionStatement : Prop :=
  (∀ j, (Q j).IntegralPair (y j)) → p.HasRegularProjection L →
  RegularTestComparison P Q s t y p L → RegularAuxiliaryComparison P Q s t y

theorem removeSection : RemoveSectionStatement P Q s t y p L := by
  intro hy hp h
  obtain ⟨z,I,M,d,a,H⟩ := projectSection P Q s t y p L hy hp h
  refine ⟨I,M,d,a,fun _ => 1, fun _ => weylTupleMultiset z, fun _ => z, fun _ => True,
    ∏ j, z j, fun _ => one_ne_zero, trivial, fun _ => ⟨le_rfl,fun _ => rfl,fun h => (h trivial).elim⟩,
    fun x hx => ⟨?_,fun i _ _ => by simp⟩⟩
  exact HasKPSectionComparison.regular (m := fun _ => weylTupleMultiset z) (H x hx).2

end Langlands.KazhdanPatterson.KPTracePlace
