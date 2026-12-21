import Langlands.Endoscopy.Data.Out
import Langlands.Endoscopy.DualTorus
import Langlands.Endoscopy.LocalDuality.Components

/-! # The element of the complex dual torus in ordinary transfer -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Parameter Multiplicative LocalDuality
universe u v w t

attribute [local instance] evaluationTopology

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {Y : Type v} [AddCommGroup Y]

/-- Matrix conditions used to recover the torus element from an ordinary datum.
The image centralizes only itself inside the endoscopic dual group. -/
structure DualTorusEmbedding (D : EndoscopicDatum L a) (Y : Type v) [AddCommGroup Y] where
  hom : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n
  continuous : Continuous hom
  injective : Function.Injective hom
  le_dual : hom.range ≤ D.dual
  centralizer_le : ∀ g ∈ D.dual, (∀ z, g * hom z = hom z * g) → g ∈ hom.range
  s_mem_dual : D.s ∈ D.dual

namespace DualTorusEmbedding

variable (e : DualTorusEmbedding D Y)

theorem s_mem_range : D.s ∈ e.hom.range :=
  e.centralizer_le D.s e.s_mem_dual fun z =>
    D.commute_s_of_mem_dual (e.le_dual ⟨z, rfl⟩)

/-- The point of the complex dual torus mapping to the endoscopic element. -/
def sT : Multiplicative Y →* ℂˣ := Classical.choose e.s_mem_range

theorem hom_sT : e.hom e.sT = D.s := Classical.choose_spec e.s_mem_range

theorem eq_sT_iff (z : Multiplicative Y →* ℂˣ) : z = e.sT ↔ e.hom z = D.s :=
  ⟨fun h => h ▸ e.hom_sT, fun h => e.injective (h.trans e.hom_sT.symm)⟩

theorem sT_eq_of_conj (e' : DualTorusEmbedding D Y) {g : ComplexGL L.n} (hg : g ∈ D.dual)
    (he : ∀ z, e'.hom z = g * e.hom z * g⁻¹) : e.sT = e'.sT := by
  rw [e'.eq_sT_iff, he, e.hom_sT, ← D.commute_s_of_mem_dual hg, mul_inv_cancel_right]

/-- A lift of a Weil element acts on torus points by precomposition with `b`.
In the Galois application `b` is the inverse action on cocharacters. -/
def Realizes (w : W) (b : Y →+ Y) : Prop :=
  ∃ g : ComplexGL L.n, (g, w) ∈ D.group ∧ ∀ z,
    e.hom (z.comp b.toMultiplicative) = g * e.hom z * g⁻¹

theorem hom_sT_comp {w : W} {b : Y →+ Y} (h : e.Realizes w b) :
    e.hom (e.sT.comp b.toMultiplicative) = (D.cocycle w)⁻¹ * D.s := by
  obtain ⟨g, hg, he⟩ := h
  have hc : D.s * g * D.s⁻¹ = D.cocycle w * g := congrArg Prod.fst (D.conj (g, w) hg)
  rw [he, e.hom_sT]
  calc g * D.s * g⁻¹ = (D.cocycle w)⁻¹ * (D.cocycle w * g) * D.s * g⁻¹ := by group
    _ = _ := by rw [← hc]; group

theorem sT_comp_eq_iff {w : W} {b : Y →+ Y} (h : e.Realizes w b) :
    e.sT.comp b.toMultiplicative = e.sT ↔ D.cocycle w = 1 := by
  rw [e.eq_sT_iff, e.hom_sT_comp h, mul_eq_right, inv_eq_one]

/-- Cocharacters on which the pullback of the ambient centre is trivial. -/
def KillsCenter (y : Y) : Prop :=
  ∀ z, e.hom z ∈ center L.toMatrixLGroup → z (ofAdd y) = 1

theorem sT_apply_eq {w : W} {b : Y →+ Y} (h : e.Realizes w b) {y : Y}
    (hy : e.KillsCenter y) : e.sT (ofAdd (b y)) = e.sT (ofAdd y) := by
  have hz : e.hom (e.sT.comp b.toMultiplicative * e.sT⁻¹) ∈ center L.toMatrixLGroup := by
    rw [map_mul, map_inv e.hom, e.hom_sT_comp h, e.hom_sT, mul_inv_cancel_right]
    exact (center L.toMatrixLGroup).inv_mem (D.isCocycle.2.1 w)
  exact mul_inv_eq_one.mp (hy _ hz)

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ] {Y' : Type t} [AddCommGroup Y']

/-- Restrict to a lattice annihilating the ambient centre. A dense Weil projection
suffices when the restricted point has continuous orbit coordinates. -/
def fixedRestriction (ρ : Representation ℤ Γ Y) (ρ' : Representation ℤ Γ Y')
    (r : Y' →+ Y) (hr : ∀ σ y, r (ρ' σ y) = ρ σ (r y))
    (hz : ∀ y, e.KillsCenter (r y)) (q : W →* Γ) (hq : DenseRange q)
    (he : ∀ w, e.Realizes w (ρ (q w)⁻¹).toAddMonoidHom)
    (hc : ∀ y, Continuous fun σ => e.sT (ofAdd (r (ρ' σ y)))) : fixedDual ρ' := by
  refine ⟨e.sT.comp r.toMultiplicative, ?_⟩
  intro σ y
  change e.sT (ofAdd (r (ρ' σ y))) = e.sT (ofAdd (r y))
  refine hq.induction_on σ (isClosed_eq (hc y) continuous_const) fun w => ?_
  rw [hr]
  have h := he w⁻¹
  rw [map_inv q, inv_inv] at h
  exact e.sT_apply_eq h (hz y)

end DualTorusEmbedding
end Langlands.Endoscopy.Data
