import Langlands.Endoscopy.CoTempered.ArthurRowInputs
import Langlands.Endoscopy.CoTempered.MixedTraceSum
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Reduction of `ArthurRowStatement` to its two inputs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

namespace ArthurRowReduction

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The direct sum of the L-parameters `associatedArtinRep (Y j)`, moved to the Weil group
of `E`. -/
theorem exists_sumParameter {n : ℕ} {d : Fin n → ℕ}
    (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) :
    ∃ φ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) (∑ j, d j),
      ∀ w b, Matrix.trace (φ.val (w, b)).val =
        ∑ j, Matrix.trace ((associatedArtinRep (Y j)).val (standaloneWeilEquiv F E w, b)).val := by
  let e : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) := Fintype.equivOfCardEq (by simp)
  obtain ⟨ρ, hρ⟩ := directSumL
    (fun j => MixedOperators.changeWeil (standaloneWeilEquiv F E) (associatedArtinRep (Y j))) e
  refine ⟨ρ, fun w b => ?_⟩
  rw [hρ]
  rw [← Matrix.trace_blockDiagonal']
  exact Equiv.sum_comp e.symm (fun z => (Matrix.blockDiagonal' fun j =>
    ((associatedArtinRep (Y j)).val (standaloneWeilEquiv F E w, b)).val) z z)

/-- A representation with L-parameter `⊕ Y j`: a representative of the class attached by the
Artin normalization of `c` to the direct sum parameter. -/
theorem exists_rep {n : ℕ} {d : Fin n → ℕ}
    (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (pos : 0 < ∑ j, d j)
    (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))) :
    ∃ rep : MixedSign.Space.{u, max u l} F E (∑ j, d j),
      (letI := (fieldData F E).topology; rep.representation.IsIrreducible) ∧
      MixedOperators.HasParameter c Y rep pos := by
  obtain ⟨φ, hφ⟩ := exists_sumParameter Y
  let _ : TopologicalSpace (E.asPadicField (p := p)).Carrier :=
    (E.asPadicField (p := p)).canonicalTopologicalData.topology
  let _ : TopologicalSpace (GeneralLinear (∑ j, d j) (E.asPadicField (p := p)).Carrier) :=
    (E.asPadicField (p := p)).canonicalGeneralLinearTopology _
  have := (E.asPadicField (p := p)).canonicalGeneralLinearTopologicalGroup (∑ j, d j)
  obtain ⟨A, hA⟩ := Correspondence.automorphicClass_has_representative
    (E.asPadicField (p := p))
    (GLNormalization.onLClasses (E.asPadicField (p := p))
      (GLNormalization.artinMap (E.asPadicField (p := p)) c) ⟨_, pos⟩ (lClassOf φ))
  refine ⟨A.obj, A.property.1, φ, hφ, A, hA.symm, ⟨?_⟩⟩
  exact Representation.Equiv.refl _

end ArthurRowReduction

open ArthurRowReduction in
/-- `ConjugateSelfDualTwistStatement` and `TwistStableNormalizationStatement` give
`ArthurRowStatement`. -/
theorem arthurRowReduction : ArthurRowReductionStatement.{u,t,l} := by
  intro hTwist hNorm p _ F E lift base n d Y hY pos σ hσ hc hσl ψW hψ c hfull
  obtain ⟨rep, hirr, hpar⟩ := exists_rep Y pos c
  obtain ⟨S, hS⟩ := hTwist lift base Y hY pos σ hσ hc hσl c hfull rep hpar
  obtain ⟨action, htw, ⟨hn⟩⟩ := hNorm σ hσ hc ψW hψ pos rep hirr ⟨S, hS⟩
  have hfin : letI := (fieldData F E).topology; rep.HasFiniteLength :=
    letI := (fieldData F E).topology
    SmoothRep.hasFiniteLength_of_isIrreducible hirr
  exact ⟨⟨rep, action, htw, hfin, hirr, pos, hpar, hn⟩⟩

end Langlands.Endoscopy.CoTempered
