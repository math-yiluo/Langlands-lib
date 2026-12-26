import Langlands.Stabilization.Global.StandardFourier
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCharactersProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupResolution

/-! # Inverting the standard traces on the full central cover -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder
open Langlands.FiniteRep.VirtualCharacter Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe y z

namespace InducingBlock
variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {Q : Submodule ℂ (H → ℂ)} (B : InducingBlock.{y,z} M Q)

private def evalAt (f : Q) : (B.Label →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lift ℂ ℂ B.Label (fun a => B.standard a f)

private theorem evalSingle (f : Q) (a : B.Label) (c : ℂ) :
    B.evalAt f (Finsupp.single a c) = c * B.standard a f := by
  simp [evalAt, Finsupp.lift_apply]

private theorem evalVirtual (ht : RGroup.TraceStatement.{0,0,y,z}) (r : B.total.extension)
    (f : Q) : B.total.atLift r f = B.evalAt f (RGroup.virtual id r) := by
  let e := Fintype.equivFin B.Label
  have transport (q : B.Label → B.Label) (h : q = id) :
      ∃ d : RGroup.Resolution (id : B.Label → B.Label) B.total.induction.V
        (fun a => (B.part (q a)).V) B.total.R,
        ∀ a i, (B.total.induction.act f).comp (d.inc a i) =
          (d.inc a i).comp ((B.part (q a)).act f) := by
    subst q
    exact ⟨B.resolution,B.compatible f⟩
  obtain ⟨d,hd⟩ := transport (e.symm ∘ e) (funext e.symm_apply_apply)
  let d' : RGroup.Resolution e B.total.induction.V (fun j => (B.part (e.symm j)).V) B.total.R :=
    ⟨d.inc,d.proj,d.retract,d.total,d.action⟩
  have h := ((ht _ B.total.Z B.total.χ _ e B.total.induction.V
    (fun j => (B.part (e.symm j)).V) B.total.R d' (B.total.induction.act f)
    (fun j => (B.part (e.symm j)).act f) hd).2 (B.total.induction.traceClass f) r).2
  refine h.trans ?_
  simp only [RGroup.virtual, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [B.evalSingle]
  simp [Finsupp.lift_apply, standard]
  exact Or.inl (congrArg (fun b => B.standard b f) (e.symm_apply_apply a))

private theorem pickEssential (r : B.Lift) :
    RGroup.Essential B.total.Z B.total.χ (B.pick r.val) := by
  have he := RGroup.essential_iff (id : B.Label → B.Label) B.total.central Function.injective_id
  have hne := (he r.val).mp (Finset.mem_filter.mp r.property).2
  obtain ⟨u,hu⟩ := B.conjugate r.val
  apply (he _).mpr
  intro hz
  apply hne
  rw [← (RGroup.conjugate (id : B.Label → B.Label) id hu).1,
    (RGroup.translate (id : B.Label → B.Label) id u _).1, hz, smul_zero]

private theorem pickTerm (a : B.Label) (r : B.total.extension) :
    RGroup.trace a r • RGroup.virtual (id : B.Label → B.Label) r =
      RGroup.trace a (B.pick r) • RGroup.virtual (id : B.Label → B.Label) (B.pick r) := by
  obtain ⟨u,hu⟩ := B.conjugate r
  rw [← RGroup.trace_conjugate a hu,
    ← (RGroup.conjugate (id : B.Label → B.Label) id hu).1,
    (RGroup.translate (id : B.Label → B.Label) id u _).1, RGroup.trace_translate,
    smul_smul, mul_comm (B.total.χ u : ℂ), mul_assoc, mul_inv_cancel₀ (B.total.χ u).ne_zero,
    mul_one]

private theorem invert (ht : RGroup.TraceStatement.{0,0,y,z}) (a : B.Label) (f : Q) :
    B.standard a f = ∑ r : B.Lift, B.pairing a r * B.total.atLift (B.pick r.val) f := by
  let v (r : B.total.extension) := RGroup.trace a r • RGroup.virtual (id : B.Label → B.Label) r
  have hz : ∑ r, v r = ∑ r ∈ B.total.lifts, v r := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro r hr hn
    have hi : ¬ RGroup.Essential B.total.Z B.total.χ r :=
      fun h => hn (Finset.mem_filter.mpr ⟨hr,h⟩)
    simp only [v, (RGroup.inessential (id : B.Label → B.Label) id hi).1, smul_zero]
  have hinv := congrArg (B.evalAt f) (RGroup.inversion (id : B.Label → B.Label) a)
  rw [hz, ← Finset.sum_attach B.total.lifts v, map_smul, map_sum, smul_eq_mul,
    B.evalSingle, one_mul, Finset.mul_sum] at hinv
  refine hinv.symm.trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [v, pairing]
  rw [B.pickTerm, map_smul, smul_eq_mul, mul_assoc, B.evalVirtual ht]

private theorem positive (a : B.Label) (r : B.Lift) (hr : B.pick r.val = 1) :
    0 < B.pairing a r := by
  rw [pairing, hr, RGroup.trace, character_val, FDRep.char_one]
  have hd : 0 < Module.finrank ℂ (rep a.val) := (RGroup.firstCopy a).pos
  positivity

end InducingBlock

theorem standardFourier : StandardFourierStatement := by
  intro ht H _ _ M Q B
  refine ⟨?_,B.pickEssential,B.invert ht,B.positive,B.normalized _ ?_⟩
  · intro r f
    rw [B.evalVirtual ht, RGroup.virtual, map_sum]
    exact Finset.sum_congr rfl fun a _ => B.evalSingle _ _ _
  · change B.total.lift ∈ B.total.Z
    rw [B.identity]
    exact B.total.Z.one_mem

end Langlands.Stabilization.Global
