import Langlands.Endoscopy.Classification.InducedUnitarity
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Unitary.PositiveFormTensor
import Langlands.Topology.LocallyProfiniteProof

/-! # Invariant forms on proper parabolic presentations -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory
open scoped ComplexConjugate

universe u v w i g r o a

namespace ParabolicModel

theorem Normalized.ind_unitary {H : LocalGroup.{g}} {M : Type g} [Group M]
    [TopologicalSpace M] {P : ParabolicModel H.X M} (h : P.Normalized H)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V}
    (hu : IsUnitarizable ρ) : IsUnitarizable (P.ind ρ) := by
  let : NonarchimedeanGroup H.X := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨J, -, hJ⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig H.X).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨J, hJ⟩
  let : LocallyCompactSpace P.P := P.closed.locallyCompactSpace
  obtain ⟨hcomp, hG, hδ⟩ := h
  obtain ⟨b⟩ := hu
  obtain ⟨μ, hpos, hscalar⟩ := Induction.exists_compactQuotient_measure hG P.P P.closed
  let σ := Langlands.twist P.half.toMonoidHom (ρ.comp P.project)
  constructor
  apply Induction.integralInvariantPositiveForm_of_pos P.P σ b.toInnerProductCore ⊤ μ hpos
  intro f j
  apply hscalar (fun x => b.inner (Induction.eval P.P σ f x) (Induction.eval P.P σ j x))
    (Induction.pairing_isLocallyConstant P.P σ b.toInnerProductCore f j)
  intro q x
  rw [Induction.eval_covariant, Induction.eval_covariant]
  change b.inner ((P.half.toMonoidHom q : ℂ) • ρ (P.project q) (Induction.eval P.P σ f x))
    ((P.half.toMonoidHom q : ℂ) • ρ (P.project q) (Induction.eval P.P σ j x)) = _
  rw [b.smul_left, FiniteTensor.InvariantPositiveFormProof.core_inner_smul_right,
    b.invariant, ← mul_assoc, hδ q]

end ParabolicModel

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable
variable {B : PacketTable.{u,v,w,i,g,r,o} K}

theorem GeneralLinear.inductionPreservesForms (T : B.GeneralLinear) :
    T.InductionPreservesForms := by
  intro x y t gl P hP hgl hy c
  apply hP.ind_unitary
  obtain ⟨b, -⟩ := FiniteTensor.invariantPositiveForm (Fin t) _ _
    (fun j => ((T.group (B.C.dim (gl j))).model (T.rep (gl j))).representation)
    (fun j => (hgl j).some)
  obtain ⟨j, hj⟩ := c.property
  have hc : (B.group y).Unitary c.val := hj ▸ hy j
  exact ⟨b.tensorProduct hc.some⟩

theorem Presentation.smaller {x : Key K} (p : B.Presentation x) (ht : 0 < p.t) :
    p.residual.G.Smaller x.G := by
  have hs : 0 < ∑ j, B.C.dim (p.gl j) := by
    apply Finset.sum_pos _ ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    intro j _
    exact Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
  unfold Index.Smaller
  rw [p.balance, List.sum_ofFn]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hs)

theorem Transfers.Operators.unitaryMembers_of_ind {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (h : R.Compatible x)
    (hu : ∀ c, IsUnitarizable (R.ind p c)) : B.UnitaryMembers x := by
  obtain ⟨N, ⟨s⟩, -⟩ := h p
  intro j
  obtain ⟨k, rfl⟩ := N.matchOcc.surjective j
  rw [N.preserves]
  let c := (B.packet p.residual).toSupport k.1
  exact (hu c).of_injective ((s c).inc k.2)
    (Function.LeftInverse.injective (g := (s c).proj k.2) ((s c).retract k.2))

end PacketTable

theorem LocalSystem.unitaryMembers_below (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {C : Comparisons W} {G} (h : (L.claims C).Below G) (y : Key K)
    (hy : y.G.Smaller G) : (L.table K).UnitaryMembers y := by
  obtain ⟨H, rfl, ψ⟩ := y
  obtain ⟨-, -, -, -, -, -, -, -, -, hu, -⟩ := h H hy
  exact hu ψ

theorem inducedUnitarity : InducedUnitarityStatement.{u,v,w,i,g,r,o,a} := by
  refine ⟨fun _ _ _ _ _ h _ _ _ _ hu => h.ind_unitary hu,
    fun _ _ _ _ _ T => T.inductionPreservesForms, ?_⟩
  intro W _ _ L C G hBelow hAll ψ B R x p ht hn hg
  have hy := L.unitaryMembers_below hBelow p.residual (p.smaller ht)
  have hu : ∀ c, IsUnitarizable (R.ind p c) :=
    R.linear.inductionPreservesForms x p.residual p.t p.gl (R.model p) hn hg hy
  exact ⟨hu, R.unitaryMembers_of_ind p (hAll ψ).2.1 hu⟩

end Langlands.Endoscopy.Classification
