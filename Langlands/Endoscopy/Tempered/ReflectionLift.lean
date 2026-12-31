import Langlands.Endoscopy.Tempered.ReflectionLiftStatement
import Langlands.Endoscopy.Tempered.EvenCentralizer
import Langlands.Endoscopy.Classical.TitsEvenActionProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits InducedLabels
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open EvenOrthogonal.MatrixModel.Comparison (specialEquiv)
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w i g r o a f l
attribute [local instance] SplitBC.padic_charZero
namespace ReflectionLift

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p) {m : ℕ} {d : F.Carrierˣ}

/-- Equal conjugation on the connected Levi puts the left correction in the special group. -/
private theorem compare (s : StandardFlag m d) (g h : Even.fullPoints m d)
    (hc : ∀ z : (standardParabolic F s).M,
      g.val * z.val.val * g.val⁻¹ = h.val * z.val.val * h.val⁻¹) :
    h * g⁻¹ ∈ Even.special m d := by
  have he : g⁻¹ * h ∈ Even.special m d := by
    apply evenCentralizer F s
    intro z
    change g.val⁻¹ * h.val * z.val.val = z.val.val * (g.val⁻¹ * h.val)
    calc
      _ = g.val⁻¹ * (h.val * z.val.val * h.val⁻¹) * h.val := by group
      _ = _ := by rw [← hc]; group
  rw [Even.mem_special_iff] at he ⊢
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.det_mul] at he ⊢
  exact (mul_comm _ _).trans he

private theorem block_signed {c : Cuts m} (C : BlockMap c c) :
    ∃ a : Signed (m + 1), Even.Corresponds C 0 a := by
  obtain ⟨b, hb, -⟩ := BC.Coordinates.unique_signed (Even.Chart.widen C)
  exact ⟨_, Even.Chart.corresponds_of_bc (B := Even.Chart.widen C) (z := 0) hb
    (fun h => (h rfl).elim)⟩

private theorem wing_signed {c : Cuts (m + 1)} (C : BlockMap c c) :
    ∃ a : Signed (m + 1), Even.Corresponds C 0 a := by
  obtain ⟨b, hb, -⟩ := BC.Coordinates.unique_signed C
  exact ⟨_, Even.Chart.corresponds_of_bc (B := C) (z := 0) hb (fun h => (h rfl).elim)⟩

/-- Change the sign of just one block, keeping the block permutation trivial. -/
private def flip {k : ℕ} {c : Cuts k} (i : ↥c.ends) : BlockMap c c :=
  ⟨Equiv.refl _, fun _ => rfl, Pi.single i 1⟩

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u, v, w, i, g, r, o} K} {D : B.Transfers.{u, v, w, i, g, r, o, a}}
    {R : D.Operators} {x : Key K} {q : B.Presentation x} {Y : R.linear.Twists q}

/-- Transport the action on a single occurrence across the GL coordinates. -/
private theorem reflected {k : ℕ} {c : Cuts k}
    (β : Fin q.t ≃ ↥c.ends)
    (φ : ∀ j, GeneralLinear (c.width (β j)) F.Carrier ≃* R.linear.points (q.gl j))
    (j : Fin q.t) (ht : ∀ z,
      φ j (glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) _ (one_mul 1) z) =
        Y.θ (q.gl j) (φ j z))
    (a : c.Blocks F.Carrier) (h : (B.group q.residual).X) :
    Y.conjugate (q.reflGen j).2 ((fun i => φ i (a (β i))), h) =
      ((fun i => φ i (((flip (c := c) (β j)).act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
        (one_mul 1) a) (β i))), h) := by
  refine Prod.ext ?_ rfl
  funext i
  change flipBy (Y.θ (q.gl i)) ((Pi.single j 1 : Fin q.t → ZMod 2) i) (φ i (a (β i))) =
    φ i (flipBy (glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) _ (one_mul 1))
      ((Pi.single (β j) 1 : ↥c.ends → ZMod 2) (β i)) (a (β i)))
  by_cases hi : i = j
  · subst i
    simp only [Pi.single_eq_same, flipBy, one_ne_zero, ite_false, ht]
  · simp [flipBy, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (β.injective.ne hi)]

/-- Conjugation by the chosen representative on the image of the Levi section. -/
private theorem acts (hs : R.SignedLifts q Y) (e : (B.group x).X ≃* Even.fullPoints m d)
    {k : ℕ} {c : Cuts k} (β : Fin q.t ≃ ↥c.ends)
    (φ : ∀ j, GeneralLinear (c.width (β j)) F.Carrier ≃* R.linear.points (q.gl j))
    (j : Fin q.t) (ht : ∀ z,
      φ j (glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) _ (one_mul 1) z) =
        Y.θ (q.gl j) (φ j z))
    (a : c.Blocks F.Carrier) (h : (B.group q.residual).X) :
    let g := (e (R.lift q (q.reflGen j).2).rep).val
    let lift := fun b : c.Blocks F.Carrier =>
      (e ((R.model q).lift ((fun i => φ i (b (β i))), h)).val).val
    g * lift a * g⁻¹ =
      lift ((flip (c := c) (β j)).act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
        (one_mul 1) a) := by
  have he := (R.lift q (q.reflGen j).2).acts ((fun i => φ i (a (β i))), h)
  rw [hs, reflected F β φ j ht] at he
  have he' := congrArg e he.symm
  rw [map_mul, map_mul, map_inv] at he'
  exact congrArg Subtype.val he'

private theorem shift (e : (B.group x).X ≃* Even.fullPoints m d)
    (he : ∀ t, t ∈ (B.group x).identity ↔ e t ∈ Even.special m d)
    (g : (B.group x).X) (h : Even.fullPoints m d) (hc : h * (e g)⁻¹ ∈ Even.special m d) :
    ∃ y : (B.group x).X, y ∈ (B.group x).identity ∧ e (y * g) = h := by
  refine ⟨e.symm (h * (e g)⁻¹), (he _).mpr ?_, ?_⟩
  · rwa [e.apply_symm_apply]
  · rw [map_mul, e.apply_symm_apply, inv_mul_cancel_right]

end ReflectionLift
open ReflectionLift

set_option maxHeartbeats 1600000 in
/-- A common orthogonal frame reads every good reflection after a left correction
in the identity component. -/
theorem reflectionLift : ReflectionLiftStatement.{u, v, w, i, g, r, o, a, f, l} := by
  intro W _ _ K B D R x q Y hs p _ F m d L _ _ _ e he hc
  rcases hc with ⟨b, hb, s, hs', es, hes, ι, β, φ, hwidth, ht, hcoord⟩ |
    ⟨c, w, es, hes, β, φ, hwidth, ht, hcoord⟩
  · refine ⟨F.Carrier, inferInstance, inferInstance, L, inferInstance, inferInstance,
      inferInstance, m, d, b, hb, e, he, ?_⟩
    intro j hj
    let C := flip (c := s.cuts) (β j)
    obtain ⟨a, ha⟩ := block_signed C
    obtain ⟨h, hread, -, hact⟩ :=
      (Even.actionStatement F m d L b hb).1 s s hs' hs' es hes es hes C 0 a ha
    refine ⟨a, ⟨m, Or.inl rfl, s.cuts, C, β j, hwidth j, rfl, Or.inl ha⟩, ?_⟩
    let g := (R.lift q (q.reflGen j).2).rep
    have hc : h * (e g)⁻¹ ∈ Even.special m d := by
      apply ReflectionLift.compare F s
      intro z
      obtain ⟨⟨u, v⟩, rfl⟩ := es.surjective z
      obtain ⟨v, rfl⟩ := (specialEquiv _ d).surjective v
      rw [hact]
      have had := acts F hs e β φ j (ht j hj) u (ι (specialEquiv _ d v))
      dsimp only at had
      rw [hcoord, hcoord] at had
      simpa only [evenResidualAction, ite_true, map_one, MulAut.one_apply, cast_eq] using had
    obtain ⟨y, hy, hy'⟩ := shift F e he g h hc
    exact ⟨y, hy, Or.inl ((congrArg (Even.fullFrame m d b hb).read hy').trans hread)⟩
  · let b := algebraMap F.Carrier L w.val
    have hb : b ^ 2 = algebraMap F.Carrier L d := by
      rw [← w.property, map_pow]
    refine ⟨F.Carrier, inferInstance, inferInstance, L, inferInstance, inferInstance,
      inferInstance, m, d, b, hb, e, he, ?_⟩
    intro j hj
    let C := flip (c := c.finish) (β j)
    obtain ⟨a, ha⟩ := wing_signed C
    obtain ⟨h, hread, -, hact⟩ := (Even.actionStatement F m d L b hb).2.1
      c c w w 0 rfl (by simp) es hes es hes C a ha
    rw [ite_eq_left rfl] at hread
    refine ⟨a, ⟨m + 1, Or.inr rfl, c.finish, C, β j, hwidth j, rfl, Or.inl ha⟩, ?_⟩
    let g := (R.lift q (q.reflGen j).2).rep
    have hc : h * (e g)⁻¹ ∈ Even.special m d := by
      apply ReflectionLift.compare F (⟨c, some w⟩ : StandardFlag m d)
      intro z
      obtain ⟨u, rfl⟩ := es.surjective z
      rw [hact]
      have had := acts F hs e β φ j (ht j hj) u 1
      dsimp only at had
      rw [hcoord, hcoord] at had
      exact had
    obtain ⟨y, hy, hy'⟩ := shift F e he g h hc
    exact ⟨y, hy, Or.inl ((congrArg (Even.fullFrame m d b hb).read hy').trans hread)⟩

end Langlands.Endoscopy.Tempered
