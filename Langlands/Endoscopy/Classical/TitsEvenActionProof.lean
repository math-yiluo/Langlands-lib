import Langlands.Endoscopy.Classical.TitsEvenActionWing
import Langlands.Endoscopy.Classical.TitsEvenActionRelative

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining Tempered
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open EvenOrthogonal.MatrixModel.Comparison (specialEquiv)
open Matrix.GeneralLinearGroup (map)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

attribute [local instance] SplitBC.padic_charZero

namespace Chart

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
  {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}
  (hr : r ^ 2 = algebraMap F.Carrier K d)
  {s t : StandardFlag m d}
  {e : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d) ≃ₜ* (standardParabolic F s).M}
  {f : (t.cuts.Blocks F.Carrier × points (m - t.cuts.last) d) ≃ₜ* (standardParabolic F t).M}

theorem block_full (he : IsEvenBlockChart F s e) (hf : IsEvenBlockChart F t f)
    {B : BlockMap s.cuts t.cuts} {z : ZMod 2} {a : Signed (m+1)} (ha : Corresponds B z a)
    (hd : ∃ b, BC.Corresponds (widen B) b ∧ a = changeLast z b)
    (hp : (a.flips.card : ZMod 2) = B.parity + z) :
    ∃ g : fullPoints m d, (fullFrame m d r hr).read g = matrix .even K a ∧
      (g ∈ special m d ↔ B.parity + z = 0) ∧ BlockConjugates F e f B z ha.1 g.val := by
  obtain ⟨b,hb,rfl⟩ := hd
  have hl := hb.2.2 (Fin.last m) (SplitBC.last_le s.cuts)
  have h : map (algebraMap F.Carrier K) (E m d z * N F.Carrier b) * splitting m d r hr =
      splitting m d r hr * N K (changeLast z b) := by
    rw [map_mul, map_N, mul_assoc]
    unfold splitting
    rw [wing_comm hl.1 hl.2]
    exact E_read hr b z
  obtain ⟨g,hg,hg',hdet⟩ := mem_of_read hr h
  refine ⟨g,hg',by rw [hdet, hp], ?_⟩
  rw [hg]
  exact block_conj F he hf hb z ha.1

variable {c c' : Cuts m} {w w' : {w : F.Carrier // w^2 = d.val}}
  {es : c.finish.Blocks F.Carrier ≃ₜ* (standardParabolic F (⟨c,some w⟩ : StandardFlag m d)).M}
  {et : c'.finish.Blocks F.Carrier ≃ₜ* (standardParabolic F (⟨c',some w'⟩ : StandardFlag m d)).M}

theorem wing_full (o : ZMod 2) (hw : algebraMap F.Carrier K w.val = r)
    (hw' : w'.val = if o = 0 then w.val else -w.val)
    (he : IsEvenWingChart F c w es) (hf : IsEvenWingChart F c' w' et)
    {B : BlockMap c.finish c'.finish} {a : Signed (m+1)} (ha : Corresponds B 0 a)
    (hp : (a.flips.card : ZMod 2) = B.parity + 0) :
    ∃ g : fullPoints m d, (fullFrame m d r hr).read g = matrix .even K (changeLast o a) ∧
      (g ∈ special m d ↔ B.parity + o = 0) ∧ WingConjugates F es et B g.val := by
  have hb : BC.Corresponds B a := by
    refine ⟨ha.1,ha.2.2.1,?_⟩
    intro i hi
    rw [Cuts.last_finish] at hi
    exact (not_le.mpr i.isLt hi).elim
  have hv : W w' m = E m d o * W w m := by
    by_cases ho : o = 0
    · rw [ite_eq_left ho] at hw'
      rw [Subtype.ext hw', ho, E_zero, one_mul]
    · rw [ite_eq_right ho] at hw'
      unfold W
      rw [wing_flip _ ho]
      congr 1
  have hu : map (algebraMap F.Carrier K) (W w m) = splitting m d r hr :=
    map_wing m K (EvenOrthogonal.Wing.root_ne w) (root_ne_zero hr) hw
  have h : map (algebraMap F.Carrier K) (W w' m * N F.Carrier a * (W w m)⁻¹) * splitting m d r hr =
      splitting m d r hr * N K (changeLast o a) := by
    rw [hv, map_mul, map_mul, map_mul, map_inv, hu, map_N, mul_assoc, inv_mul_cancel, mul_one,
      mul_assoc, E_read hr]
  obtain ⟨g,hg,hg',hdet⟩ := mem_of_read hr h
  refine ⟨g,hg',by rw [hdet, changeLast_parity, hp, add_zero], ?_⟩
  rw [hg]
  exact wing_conj F he hf hb

theorem lift_chart {X : Type u} (u : X → (standardParabolic F s).M) (hu : Function.Surjective u)
    (σ : X → X) (hs : Function.Surjective σ) (g : fullPoints m d) (hg : g ∈ special m d)
    (hc : ∀ x, g.val * (u x).val.val * g.val⁻¹ = (u (σ x)).val.val) :
    ∃ v : Lift (standardParabolic F s) (standardParabolic F s),
      v.rep.val = g.val ∧ ∀ x, v.levi (u x) = u (σ x) := by
  let v : points m d := ⟨g.val,hg⟩
  have h (x : X) : v * (u x).val * v⁻¹ = (u (σ x)).val := Subtype.ext (hc x)
  refine ⟨⟨v, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩, rfl, fun x => Subtype.ext (h x)⟩
  · obtain ⟨x,hx⟩ := hu ⟨z,hz⟩
    have hz' : z = (u x).val := by rw [hx]
    rw [hz', h]
    exact (u (σ x)).property
  · obtain ⟨y,hy⟩ := hu ⟨v * z * v⁻¹,hz⟩
    obtain ⟨x,rfl⟩ := hs y
    have heq : v * z * v⁻¹ = v * (u x).val * v⁻¹ := by rw [h, hy]
    rw [mul_left_inj, mul_right_inj] at heq
    rw [heq]
    exact (u x).property

theorem read_lift {g : fullPoints m d} {v : Lift (standardParabolic F s) (standardParabolic F s)}
    (hv : v.rep.val = g.val) : (frame m d r hr).read v.rep = (fullFrame m d r hr).read g := by
  simp only [frame, fullFrame, hv]
  rfl

end Chart

open Chart

theorem actionStatement : ActionStatement.{u,v} := by
  intro p _ F m d K _ _ _ r hr
  refine ⟨?_,?_,?_,?_⟩
  · intro s t _ _ e he f hf B z a ha
    exact block_full F hr he hf ha (decompose ha) (block_parity ha)
  · intro c c' w w' o hw hw' e he f hf B a ha
    exact wing_full F hr o hw hw' he hf ha (parity_succ ha)
  · intro s hs e he D
    obtain ⟨a,ha,hrel⟩ := block_exists s hs r D
    have hp := block_parity ha
    obtain ⟨g,hread,hdet,hc⟩ := block_full F hr he he ha (decompose ha) hp
    have hz : (BlockMap.ofSelf D).parity + D.parity = 0 := by
      change D.parity + D.parity = 0
      exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
    let u := fun x : s.cuts.Blocks F.Carrier × EvenOrthogonal.special (m-s.cuts.last) d =>
      e (x.1, specialEquiv _ d x.2)
    have hu : Function.Surjective u := by
      intro y
      obtain ⟨⟨x,h⟩,rfl⟩ := e.surjective y
      obtain ⟨h,rfl⟩ := (specialEquiv _ d).surjective h
      exact ⟨(x,h),rfl⟩
    let σ := Prod.map (D.act (F := F.Carrier))
      (evenResidualAction (m := m-s.cuts.last) (d := d) D.parity)
    have hσ : Function.Surjective σ := by
      rintro ⟨x,h⟩
      obtain ⟨x,rfl⟩ := SplitBCSignedLift.act_surjective D x
      obtain ⟨h,rfl⟩ := (evenResidualAction D.parity).surjective h
      exact ⟨(x,h),rfl⟩
    obtain ⟨v,hv,hact⟩ := lift_chart F u hu σ hσ g (hdet.mpr hz) (fun x => hc x.1 x.2)
    exact ⟨a,v,ha,hrel,ZMod.natCast_eq_zero_iff_even.mp (hp.trans hz),
      (read_lift F hr hv).trans hread,fun x h => hact (x,h)⟩
  · intro c w hw e he D hD
    obtain ⟨a,ha,hrel⟩ := wing_exists c w hw D
    have hp := parity_succ ha
    obtain ⟨g,hread,hdet,hc⟩ := wing_full F hr 0 hw (by simp) he he ha hp
    have hz : (BlockMap.ofSelf D).parity + 0 = 0 := (add_zero _).trans hD
    obtain ⟨v,hv,hact⟩ := lift_chart F e e.surjective D.act
      (SplitBCSignedLift.act_surjective D) g (hdet.mpr hz) hc
    rw [show changeLast 0 a = a by simp [changeLast]] at hread
    exact ⟨a,v,ha,hrel,ZMod.natCast_eq_zero_iff_even.mp (hp.trans hz),
      (read_lift F hr hv).trans hread,hact⟩

end Langlands.Endoscopy.ClassicalTits.Even
