import Langlands.Endoscopy.TwistedAubert.GLTerminal

/-! # The ordinary pinned twist in the two-dimensional cut complex -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Aubert Aubert.ActualCutComplex Aubert.Twisted GeneralLinear
open Shimura.KottwitzDual
universe u v

theorem twist_two_parabolic {K : Type u} [Field K] (g : GeneralLinear 2 K)
    (B : BlockShape 2) : Shimura.KottwitzDual.twist 2 K g * g⁻¹ ∈ B.parabolic K := by
  have h (i j : Fin 2) (hij : i ≠ j) : (Shimura.KottwitzDual.twist 2 K g * g⁻¹) i j = 0 := by
    change (signedAntidiagonal 2 K * (g⁻¹).val.transpose *
      (signedAntidiagonal 2 K).transpose * (g⁻¹).val) i j = 0
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        signedAntidiagonal, show Fin.rev (0 : Fin 2) = 1 by rfl,
        show Fin.rev (1 : Fin 2) = 0 by rfl]
      ring
  rw [B.mem_parabolic_iff]
  intro i j x y hji
  apply h
  intro he
  exact hji.ne' (Sigma.mk.inj_iff.mp (B.indexEquiv.injective he)).1

theorem reflect_two (s : Cuts 2) : reflect s = s := by
  let : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hr : roots 2 = Equiv.refl _ := Equiv.ext fun i => Subsingleton.elim _ _
  simp [reflect, hr]

theorem orientation_two (s : Cuts 2) : orientationSign (roots 2) s = 1 := by
  let : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hn (i j : Fin (2 - 1)) : ¬ i < j := by rw [Subsingleton.elim i j]; exact lt_irrefl _
  simp [orientationSign, inversionCount, hn]

namespace GLComplex
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    (X : GLComplex.{u,v} D 2)

/-- Ordinary pinned twist, with the identity extension on the input model. -/
def PlaneAction : Prop :=
  (∀ g, X.θ g = Shimura.KottwitzDual.twist 2 E.Carrier g) ∧ ∀ v, X.T v = v

set_option maxHeartbeats 1000000 in
private theorem eval_twist (h : X.PlaneAction) (s : Cuts 2)
    (f : Term D (action D X.A) s) (g : GeneralLinear 2 E.Carrier) :
    letI := D.topology
    Induction.eval _ _ f (X.θ g) = Induction.eval _ _ f g := by
  let := D.topology
  let := D.generalLinearTopologicalGroup 2
  let ρ := action D X.A
  let B := shape s
  let b : B.parabolic E.Carrier :=
    ⟨X.θ g * g⁻¹, by rw [h.1]; exact twist_two_parabolic g B⟩
  have hb : X.θ g = b.val * g := (inv_mul_cancel_right _ _).symm
  obtain ⟨v, hv⟩ := B.jacquetMk_surjective ρ (Induction.eval _ _ f g)
  let t := Transition.augmentation D B ρ X.A.isSmooth (ρ g⁻¹ v)
  have ht : Induction.eval _ _ f g = Induction.eval _ _ t g := by
    rw [← hv]
    unfold t
    rw [Transition.augmentation_eval, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  have hc (u : Term D ρ s) : Induction.eval _ _ u (X.θ g) =
      Transition.inducing D B ρ b (Induction.eval _ _ u g) := by
    rw [hb]
    exact u.1.2 b g
  have ht' : Induction.eval _ _ f (X.θ g) = Induction.eval _ _ t (X.θ g) := by
    rw [hc f, ht, hc t]
  rw [ht', ht]
  unfold t
  rw [Transition.augmentation_eval, Transition.augmentation_eval]
  have haq := X.ht g (ρ g⁻¹ v)
  rw [h.2, h.2] at haq
  exact congrArg (B.jacquetMk ρ) haq.symm

set_option maxHeartbeats 1000000 in
private theorem signed_eval (k : ℕ) (x : (diagram D (action D X.A)).Degree k)
    (s t : {s : Cuts 2 // s.card = k}) (hst : reflect s.1 = t.1)
    (g : GeneralLinear 2 E.Carrier) (v : X.A) :
    letI := D.topology
    Induction.eval _ _ (x t) (X.θ.symm g) = (shape t.1).jacquetMk (action D X.A) v →
    Induction.eval _ _ (signed D X.θ X.A X.T X.ht X.m X.c k x s) g =
      (shape s.1).jacquetMk (action D X.A) (X.T v) := by
  let := D.topology
  rcases t with ⟨t, ht⟩
  change reflect s.1 = t at hst
  subst t
  intro hv
  change orientationSign (roots 2) (reflect s.1) • coefficient D X.θ X.A X.T X.ht X.m s.1
      (Induction.eval _ _ (x ⟨reflect s.1, ht⟩) (X.θ.symm g)) = _
  rw [orientation_two, one_smul, hv]
  rfl

set_option maxHeartbeats 1000000 in
theorem plane_op (h : X.PlaneAction) (k : ℕ) :
    letI := D.topology
    ∀ x : X.traceDiagram.V k, X.traceDiagram.op k x = x := by
  let := D.topology
  intro x
  funext s
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨v,hv⟩ := (shape s.1).jacquetMk_surjective (action D X.A)
    (Induction.eval _ _ (x s) (X.θ.symm g))
  have he := X.signed_eval k x s s (reflect_two _) g v hv.symm
  rw [h.2, hv, ← X.eval_twist h s.1 (x s) (X.θ.symm g), X.θ.apply_symm_apply] at he
  exact he

end GLComplex
end Langlands.Endoscopy.TwistedAubert
