import Langlands.Endoscopy.Classification.PresentationResolution
import Langlands.Endoscopy.Classification.InducedSummands

/-! # Resolutions from inducing a residual splitting in stages -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open scoped Classical
open Langlands.Induction.BinaryTensor
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe g r s t u v i o

namespace Summands
variable {G : Type g} [Group G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {U : Type s} [AddCommGroup U] [Module ℂ U]
    {J : Type o} [Fintype J] {Y : J → Type t}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℂ (Y j)]
    {ρ : Representation ℂ G V} {π : Representation ℂ G U}
    {τ : ∀ j, Representation ℂ G (Y j)}

def along (d : Summands ρ τ) (e : ρ.Equiv π) : Summands π τ where
  inc j := e.toIntertwiningMap.comp (d.inc j)
  proj j := (d.proj j).comp e.symm.toIntertwiningMap
  retract j y := by
    change d.proj j (e.toLinearEquiv.symm (e.toLinearEquiv (d.inc j y))) = y
    rw [LinearEquiv.symm_apply_apply,d.retract]
  orthogonal j k h y := by
    change d.proj j (e.toLinearEquiv.symm (e.toLinearEquiv (d.inc k y))) = 0
    rw [LinearEquiv.symm_apply_apply,d.orthogonal j k h]
  total y := by
    change ∑ j, e.toLinearEquiv (d.inc j (d.proj j (e.toLinearEquiv.symm y))) = y
    rw [← map_sum,d.total,LinearEquiv.apply_symm_apply]
end Summands

namespace PacketTable.Transfers.Operators

variable {G : Type g} [Group G] {I : Type i} {J : Type o} [Fintype I] [Fintype J]
    {V : I → Type r} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    {U : J → Type s} [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
    {ρ : ∀ k, Representation ℂ G (V k)} {π : ∀ j, Representation ℂ G (U j)}
    {Y : J → Type t} [∀ j, Fintype (Y j)]
    (e : (Σ j, Y j) ≃ I) (d : ∀ j, Summands (π j) (fun b : Y j => ρ (e ⟨j,b⟩)))

namespace TwoResolutions

private def inclusion : ∀ k j, (ρ k).IntertwiningMap (π j) :=
  Equiv.piCongrLeft (fun k => ∀ j, (ρ k).IntertwiningMap (π j)) e
    (fun a j => if h : j = a.1 then by subst j; exact (d a.1).inc a.2 else 0)

private def projection : ∀ k j, (π j).IntertwiningMap (ρ k) :=
  Equiv.piCongrLeft (fun k => ∀ j, (π j).IntertwiningMap (ρ k)) e
    (fun a j => if h : j = a.1 then by subst j; exact (d a.1).proj a.2 else 0)

omit [Fintype I] [Fintype J] in
private theorem inc_eq (j) (b : Y j) : inclusion e d (e ⟨j,b⟩) j = (d j).inc b := by
  unfold inclusion
  rw [Equiv.piCongrLeft_apply_apply]
  simp

omit [Fintype I] [Fintype J] in
private theorem proj_eq (j) (b : Y j) : projection e d (e ⟨j,b⟩) j = (d j).proj b := by
  unfold projection
  rw [Equiv.piCongrLeft_apply_apply]
  simp

omit [Fintype I] [Fintype J] in
private theorem inc_zero (j) (b : Y j) (k) (h : k ≠ j) : inclusion e d (e ⟨j,b⟩) k = 0 := by
  unfold inclusion
  rw [Equiv.piCongrLeft_apply_apply]
  simp [h]

/-- Place each inclusion and projection in its own column. -/
def ofSplittings : TwoResolutions ρ π where
  forward := inclusion e d
  back := projection e d
  source k := by
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective k
    rw [Finset.sum_eq_single j]
    · rw [inc_eq,proj_eq]
      exact LinearMap.ext fun v => (d j).retract b v
    · intro l _ h
      rw [inc_zero e d j b l h]
      exact LinearMap.ext fun v => (projection e d (e ⟨j,b⟩) l).toLinearMap.map_zero
    · simp
  target j := by
    rw [← Equiv.sum_comp e,Fintype.sum_sigma,Finset.sum_eq_single j]
    · simp only [inc_eq,proj_eq]
      apply LinearMap.ext
      intro v
      rw [LinearMap.sum_apply]
      exact (d j).total v
    · intro l _ h
      apply Finset.sum_eq_zero
      intro b _
      rw [inc_zero e d l b j (Ne.symm h)]
      rfl
    · simp

theorem ofSplittings_forward (j) (b : Y j) :
    (ofSplittings e d).forward (e ⟨j,b⟩) j = (d j).inc b := inc_eq e d j b

theorem ofSplittings_commutes (T : ∀ k, Module.End ℂ (V k)) (S : ∀ j, Module.End ℂ (U j))
    (h : ∀ j (b : Y j) v, (d j).inc b (T (e ⟨j,b⟩) v) = S j ((d j).inc b v)) :
    ∀ k j v, (ofSplittings e d).forward k j (T k v) = S j ((ofSplittings e d).forward k j v) := by
  intro k j v
  obtain ⟨⟨l,b⟩,rfl⟩ := e.surjective k
  by_cases he : j = l
  · subst j
    rw [ofSplittings_forward]
    exact h l b v
  change inclusion e d (e ⟨l,b⟩) j _ = S j (inclusion e d (e ⟨l,b⟩) j v)
  rw [inc_zero e d l b j he]
  exact (S j).map_zero.symm

end TwoResolutions

section Stages
variable [TopologicalSpace G] [IsTopologicalGroup G]
    {H L : Type g} [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]
    (P : ParabolicModel G (L × H)) {Z : Type u} [AddCommGroup Z] [Module ℂ Z]
    (σ : Representation ℂ L Z)
    {A : I → Type v} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    {C : J → Type r} [∀ j, AddCommGroup (C j)] [∀ j, Module ℂ (C j)]
    (α : ∀ k, Representation ℂ H (A k)) (β : ∀ j, Representation ℂ H (C j))
    (split : ∀ j, Summands (β j) (fun b : Y j => α (e ⟨j,b⟩)))
    (stages : ∀ j, (P.ind (external σ (β j))).Equiv (π j))

/-- Change from the outer presentation to the refined presentation. -/
def stageResolution : TwoResolutions (fun k => P.ind (external σ (α k))) π :=
  TwoResolutions.ofSplittings e (fun j => ((split j).induceResidual P σ).along (stages j))

theorem stageResolution_scalar (z : I → ℂ) (T : ∀ j, (β j).IntertwiningMap (β j))
    (S : ∀ j, Module.End ℂ (U j))
    (hs : ∀ j (b : Y j) v, T j ((split j).inc b v) = z (e ⟨j,b⟩) • (split j).inc b v)
    (ht : ∀ j f, stages j (Summands.onSections P (Summands.tensorRight σ (T j)) f) =
      S j (stages j f)) :
    ∀ k j f, (stageResolution e P σ α β split stages).forward k j (z k • f) =
      S j ((stageResolution e P σ α β split stages).forward k j f) := by
  refine TwoResolutions.ofSplittings_commutes (ρ := fun k => P.ind (external σ (α k))) (π := π) e
    (fun j => ((split j).induceResidual P σ).along (stages j))
    (fun k => z k • LinearMap.id) S ?_
  intro j b f
  let a := (split j).induceResidual P σ
  change stages j (a.inc b (z (e ⟨j,b⟩) • f)) = S j (stages j (a.inc b f))
  rw [map_smul,← ht]
  exact congrArg (stages j) ((split j).induceResidual_scalar P σ (T j) b _ (hs j b) f).symm

end Stages
end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
