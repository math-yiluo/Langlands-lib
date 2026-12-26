import Langlands.Endoscopy.Weighted.DeformationGerms
import Langlands.Endoscopy.Weighted.UnitRealizationProof

/-! # Reduction of the ordinary unit germs from the two deformations to the deformed sum -/

noncomputable section
open Classical Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v t s e m x y z

namespace WeightedDescent

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {A : Tests.{u,v}} {W : WeightedDescent A S}

/-- On the first center the sum over the original orbit and the terms of the
diagram is the deformation, and its limit is the unshifted value. -/
theorem compactValue_of_originalOrbits (hU : UnitSumStatement.{t,m,e,x,y,z}) [CharZero F]
    (hS : SeparatesConstants F S) {shift : Torus F I → Module.End ℂ (Dist A)} {γ : Dist A}
    {H : W.diagram.Ambient} (h : W.OriginalOrbits.{u,v,t,e,m,x,y,z} shift γ H) :
    CompactValue.{t,m} S (W.deformation shift γ H) ((W.form H).r γ) := by
  obtain ⟨hJ, hlim⟩ := h
  have key := (hU F I S hS _ _ _ hJ).1
  have hf : W.deformation shift γ H = fun a => ∑ o : Option (W.diagram.Term H),
      (match o with
        | none => fun _ => (1 : ℂ)
        | some l => (W.coefficient γ (W.diagram.larger H l)).value) a *
      (match o with
        | none => fun a => (W.form H).r (shift a γ)
        | some l => fun a => (W.inducedForm H l).r
            (W.induce (W.diagram.larger H l) (shift a γ))) a := by
    funext a
    simp [deformation, Fintype.sum_option]
  rw [hlim, hf]
  exact key

variable [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient]
  [Fintype W.diagram.Ambient]

/-- On the second center the sum over the interval `L ≤ R ≤ H`, as a
subtype, is the filtered sum of `FlatData.OrbitCharts`; its limit is the
value on the induced generator. -/
theorem FlatData.orbitCharts_of_inducedOrbits (hU : UnitSumStatement.{t,m,e,x,y,z})
    [CharZero F] (P : W.FlatData.{u,v,e}) {shift : Torus F I → Module.End ℂ (Dist A)}
    {γ : Dist A} {H L : W.diagram.Ambient}
    (h : P.InducedOrbits.{u,v,t,s,e,m,x,y,z} shift γ H L) :
    P.OrbitCharts.{u,v,t,s,e,m} shift γ H L := by
  obtain ⟨hrows, Q, k, hbases, hroots, hslices, hval⟩ := h
  refine ⟨hrows, Q, k, hbases, hroots, hslices, fun i => ?_⟩
  obtain ⟨hJ, hlim⟩ := hval i
  have key := (hU F Q.K Q.roots Q.separates _ _ _ hJ).1
  rw [hlim]
  convert key using 2
  · exact Finset.sum_subtype _ (fun _ => Iff.rfl) _
  · funext b
    exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

end WeightedDescent

/-- `DeformationGermsStatement` follows from `UnitSumStatement`, the second
conjunct of `UnitDeformationStatement`. -/
theorem deformationGerms_of (hU : UnitSumStatement.{t,m,e,x,y,z}) :
    DeformationGermsStatement.{u,v,t,s,e,m,x,y,z} := by
  intro F _ _ _ _ _ I _ S hS A W _ _ _ P shift ⟨horig, hind, hspace⟩
  have hc : ∀ γ ∈ W.generators, ∀ H,
      CompactValue.{t,m} S (W.deformation shift γ H) ((W.form H).r γ) :=
    fun γ _ H => WeightedDescent.compactValue_of_originalOrbits hU hS (horig γ ‹_› H)
  have ho : ∀ γ ∈ W.generators, ∀ H l,
      P.OrbitCharts.{u,v,t,s,e,m} shift γ H (W.diagram.larger H l) :=
    fun γ hγ H l => P.orbitCharts_of_inducedOrbits hU (hind γ hγ H l)
  obtain ⟨-, hR, hE⟩ := unitRealization.{u,v,t,s,e,m}.2.2.2 F I S hS A W P shift hc ho hspace
  exact ⟨hc, ho, hR, hE⟩

end Langlands.Endoscopy.Weighted.Unramified
