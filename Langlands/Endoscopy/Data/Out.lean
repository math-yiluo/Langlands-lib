import Langlands.Endoscopy.Data.Basic
import Langlands.Endoscopy.Generic.Semisimple

/-! # The kernel of `Aut(G') → Out(G')`

For an endoscopic datum `G'` the group `Out(G')` of `Langlands.Endoscopy.Data` is the quotient of
`Aut(G')` by the automorphisms acting on `Ĝ'` by inner automorphisms. Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §2.1, pp. 18–19, show that this kernel is `Ĝ' · C` with
`C = Z(Ĝ) ∩ Aut(G')`, which gives the exact sequence of Mœglin–Waldspurger I.1.5
`1 → (Z(Ĝ)/(Z(Ĝ) ∩ Ĝ'))^Γ → Aut(G')/Ĝ' → Out(G') → 1`. For standard data `Z(Ĝ) ⊆ Ĝ'`, so
`Out(G') = Aut(G')/Ĝ'`. This file states both facts for reductive matrix
models and proves the inclusions `Ĝ' ⊆ Aut(G')` and `Ĝ' ⊆ ker`, which hold in general.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic

universe u

/-- The matrix model has a reductive dual group: `Ĝ` is Zariski closed in `GL_n(ℂ)` and stable
under conjugate transpose. A Zariski closed subgroup of `GL_n(ℂ)` stable under conjugate
transpose is reductive, and every complex reductive group has such a faithful representation;
connectedness of `Ĝ` is part of `MatrixLGroup`. -/
def _root_.Langlands.Endoscopy.Generic.MatrixLGroup.IsReductiveModel {W : Type u} [Group W]
    (L : MatrixLGroup W) : Prop :=
  L.Algebraic ∧ ∀ g ∈ L.dual, ∃ h ∈ L.dual, h.val = g.val.conjTranspose

namespace EndoscopicDatum

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

theorem mem_dual_iff {g : ComplexGL L.n} :
    g ∈ D.dual ↔ g ∈ connectedComponentIn {g | g ∈ L.dual ∧ D.s * g = g * D.s} 1 := by
  change g ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group} ↔ _
  rw [D.dual_eq]

theorem dual_le : D.dual ≤ L.dual := fun _ hg =>
  (connectedComponentIn_subset _ _ ((D.mem_dual_iff).1 hg)).1

theorem commute_s_of_mem_dual {g : ComplexGL L.n} (hg : g ∈ D.dual) : D.s * g = g * D.s :=
  (connectedComponentIn_subset _ _ ((D.mem_dual_iff).1 hg)).2

/-- `Ĝ' ⊆ Aut(G')`. -/
theorem dual_le_aut : D.dual ≤ D.aut := by
  intro g hg
  refine ⟨D.dual_le hg, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg), 1,
    (center L.toMatrixLGroup).one_mem, ?_⟩
  rw [one_mul, ← D.commute_s_of_mem_dual hg, mul_inv_cancel_right]

/-- `Ĝ'` lies in the kernel of `Aut(G') → Out(G')`. -/
theorem dual_le_outKernel : D.dual ≤ D.outKernel := fun g hg =>
  ⟨D.dual_le_aut hg, g, hg, fun _ _ => rfl⟩

instance dual_normal : (D.dual.subgroupOf D.aut).Normal where
  conj_mem := by
    rintro ⟨n, hn⟩ hnD ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hnD ⊢
    exact conj_mem_dual hg hnD

/-- The group `Aut(G')/Ĝ'`, the middle term of the exact sequence of Mœglin–Waldspurger
I.1.5. -/
abbrev AutModDual : Type := D.aut ⧸ D.dual.subgroupOf D.aut

/-- If the kernel of `Aut(G') → Out(G')` is `Ĝ'`, then `|Out(G')| = |Aut(G')/Ĝ'|`. -/
theorem card_out_eq_of_outKernel_eq (h : D.outKernel = D.dual) :
    Nat.card D.Out = Nat.card D.AutModDual := by
  unfold Out AutModDual
  rw [h]

end EndoscopicDatum

/-- Kottwitz–Shelstad §2.1, pp. 18–19: for a reductive matrix model, the kernel of
`Aut(G') → Out(G')` is `Ĝ' · (Z(Ĝ) ∩ Aut(G'))`. With the identification of
`(Z(Ĝ) ∩ Aut(G'))/(Z(Ĝ) ∩ Ĝ')` with `(Z(Ĝ)/(Z(Ĝ) ∩ Ĝ'))^Γ` this is the exactness of
Mœglin–Waldspurger I.1.5 at `Aut(G')/Ĝ'`. -/
def OutKernelStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (a : W → ComplexGL L.n) (D : EndoscopicDatum L a), L.toMatrixLGroup.IsReductiveModel →
    D.outKernel = D.dual ⊔ (center L.toMatrixLGroup ⊓ D.aut)

/-- For standard endoscopic data and a reductive matrix model the kernel of
`Aut(G') → Out(G')` is `Ĝ'`, so that `Out(G') = Aut(G')/Ĝ'`. -/
def StandardOutKernelStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : MatrixLGroup W)
    (D : StandardEndoscopicDatum L), L.IsReductiveModel → D.outKernel = D.dual

end Langlands.Endoscopy.Data
