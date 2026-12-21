import Langlands.Endoscopy.Classification.SwapOrbital
import Langlands.Endoscopy.Classification.LocalPrincipalTerms

/-! # Principal matching for a change of packet coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis
universe u v w i g r o a b d h g' h'

namespace PrincipalCuts
variable {A : LocalGroup.{g}} {A' : LocalGroup.{g'}}
    {B : LocalGroup.{h}} {B' : LocalGroup.{h'}}
    {θ : MulAut A.X} {τ : MulAut A'.X}

/-- The same normalized orbital integral in two charts, specified on points
and measures before evaluation at any test. -/
def Orbit.Corresponds (e : A.X ≃ₜ* A'.X) (he : ∀ x, e (θ x) = τ (e x))
    (p : Orbit A θ) (q : Orbit A' τ) : Prop :=
  p.discriminant = q.discriminant ∧
    SameOrbit (L := A) (M := A') (θ := θ) (τ := τ) (δ := p.point) (γ := q.point)
      e he p.measure q.measure

theorem Orbit.Corresponds.value_eq {e : A.X ≃ₜ* A'.X} {he : ∀ x, e (θ x) = τ (e x)}
    {p : Orbit A θ} {q : Orbit A' τ} (h : p.Corresponds e he q)
    (ha : Measure.map e A.haar = A'.haar)
    {f : SchwartzBruhat A.X} {f' : SchwartzBruhat A'.X} (hf : ∀ x, f x = f' (e x)) :
    p.value f = q.value f' := by
  let := q.second
  have ht : (f : A.X → ℂ) = (f' : A'.X → ℂ) ∘ e := funext hf
  unfold Orbit.value
  rw [h.1, ht]
  exact congrArg (fun z : ℂ => (q.discriminant : ℂ) * z) (h.2.integral ha f')

/-- A row comparison keeps the stable and twisted index sets separate.
It permits a new representative of each rational orbit on either side. -/
structure Row.Change (e : A.X ≃ₜ* A'.X) (he : ∀ x, e (θ x) = τ (e x))
    (j : B.X ≃ₜ* B'.X) (R : Row A B θ) (S : Row A' B' τ) where
  src : R.source ≃ S.source
  tgt : R.target ≃ S.target
  factor : ∀ i : R.source, R.factor i.val = S.factor (src i).val
  twisted : ∀ i : R.source, i.val.Corresponds e he (src i).val
  stable : ∀ i : R.target, i.val.Corresponds j (fun _ => rfl) (tgt i).val

theorem Row.Change.matches {e : A.X ≃ₜ* A'.X} {he : ∀ x, e (θ x) = τ (e x)}
    {j : B.X ≃ₜ* B'.X} {R : Row A B θ} {S : Row A' B' τ} (c : R.Change e he j S)
    (ha : Measure.map e A.haar = A'.haar) (hb : Measure.map j B.haar = B'.haar)
    {f : SchwartzBruhat A.X} {f' : SchwartzBruhat A'.X}
    {t : SchwartzBruhat B.X} {t' : SchwartzBruhat B'.X}
    (hf : ∀ x, f x = f' (e x)) (ht : ∀ x, t x = t' (j x)) (m : R.Matches f t) :
    S.Matches f' t' := by
  unfold Row.Matches at m ⊢
  rw [← Finset.sum_coe_sort R.target, ← Finset.sum_coe_sort R.source] at m
  rw [← Finset.sum_coe_sort S.target, ← Finset.sum_coe_sort S.source,
    ← Equiv.sum_comp c.tgt, ← Equiv.sum_comp c.src]
  refine Eq.trans ?_ (m.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => ((c.stable i).value_eq hb ht).symm
  · apply Finset.sum_congr rfl
    intro i _
    rw [c.factor, (c.twisted i).value_eq ha hf]

end PrincipalCuts

namespace PacketTable
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData}

/-- Identify the two identity components using the equality in the catalog. -/
def connectedMap {P Q : B.C.G} (h : P = Q) :
    (connected (B.Y.group P)).X ≃ₜ* (connected (B.Y.group Q)).X := by
  subst h
  exact ContinuousMulEquiv.refl _

theorem connectedMap_haar {P Q : B.C.G} (h : P = Q) :
    Measure.map (connectedMap (B := B) h) (connected (B.Y.group P)).haar =
      (connected (B.Y.group Q)).haar := by
  subst h
  exact Measure.map_id

theorem connectedMap_test {P Q : B.C.G} (h : P = Q) (t : B.S.ConnectedTest P)
    (z : (connected (B.Y.group P)).X) :
    restrict (B.Y.group P) t.val z =
      restrict (B.Y.group Q) (cast (congrArg B.S.ConnectedTest h) t).val (connectedMap (B := B) h z) := by
  subst h
  rfl

namespace Transfers
variable (D) (x)

abbrev PrincipalRows := Set (Row (D.gl x).glGroup (connected (B.group x)) (D.gl x).twist)

/-- The matching relation read from the principal rational orbital equations. -/
def PresentsRows (rows : D.PrincipalRows x) : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t ↔
    ∀ R ∈ rows, R.Matches f (restrict (B.group x) t.val)

end Transfers

namespace GLComparison
variable (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)
    {rows : D.PrincipalRows x} {old : D.PrincipalRows s.original}

/-- Every equation at the original key is transported from one at the swapped key. -/
def CoversRows (rows : D.PrincipalRows x) (old : D.PrincipalRows s.original) : Prop :=
  ∀ S ∈ old, ∃ R ∈ rows, Nonempty (R.Change Y.transport.changeGL Y.transport.changeGL_twist
    (connectedMap (B := B) s.packetGroup_eq.symm) S)

theorem matching_of_rows (hr : D.PresentsRows x rows) (ho : D.PresentsRows s.original old)
    (h : Y.CoversRows rows old) (ha : Y.transport.SameHaar) : Y.SameMatching := by
  intro f t m
  apply (ho _ _).mpr
  intro S hS
  obtain ⟨R,hR,⟨c⟩⟩ := h S hS
  refine c.matches ha (connectedMap_haar (B := B) s.packetGroup_eq.symm) ?_
    (connectedMap_test (B := B) s.packetGroup_eq.symm t) ((hr f t).mp m R hR)
  intro z
  exact (congrArg f.val (Y.transport.changeGL.symm_apply_apply z)).symm

theorem principalKeys_of_rows [SecondCountableTopology (D.gl s.original).glGroup.X]
    (hr : D.PresentsRows x rows) (ho : D.PresentsRows s.original old)
    (h : Y.CoversRows rows old)
    (vol : Calibrated Y.transport.changeGL (D.gl x).glGroup.haar (D.gl s.original).glGroup.haar) :
    ∀ f t, (D.L x).matching (D.L x).principal f t →
      ∃ f', (D.L s.original).matching (D.L s.original).principal f' (s.connected t) ∧
        Y.transport.inputTrace f = (D.L s.original).extendedTheta f' := by
  have ha := Y.transport.sameHaar vol
  exact Y.principalKeys ha (Y.matching_of_rows hr ho h ha)

end GLComparison
end PacketTable
end Langlands.Endoscopy.Classification
