import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Correspondence.AutomorphicRelations
import Langlands.Global.CompletionPadic
import Langlands.Representation.Classification.Supercuspidal

/-! # Supercuspidal local components through their original action

`LocalRealization.IsSupercuspidal` asks that the canonical `p`-adic class of an
irreducible admissible local component be supercuspidal. This module shows that
this is equivalent to irreducibility together with the Jacquet-vanishing
condition `GeneralLinear.IsSupercuspidal` on the original action over the
completion.
-/

noncomputable section

universe uF

set_option autoImplicit false

namespace Langlands.Automorphic

open Langlands.Global

section LocalRealization

variable {K : Type uF} [Field K] [NumberField K] {r : ℕ} {v : FinitePlace K}

local instance supercuspidalRepresentationRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance supercuspidalRepresentationContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance supercuspidalRepresentationSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance supercuspidalRepresentationFormAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance supercuspidalRepresentationLocalAddCommGroup (A : LocalRealization K (r + 1) v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

namespace LocalRealization

private theorem padicClass_isSupercuspidal_iff
    (A : LocalRealization K (r + 1) v) (hI : A.IsIrreducible) (hA : A.IsAdmissible) :
    Correspondence.IsSupercuspidalClass (CompletionPadic.padicField v) (A.padicClass hI hA) ↔
      GeneralLinear.IsSupercuspidal (F := FiniteCompletion K v) (n := r + 1) A.representation := by
  let Kv := CompletionPadic.padicField v
  let : TopologicalSpace Kv.Carrier := Kv.canonicalTopologicalData.topology
  let B := A.padicObject hI hA
  have ht := congrArg (fun t : TopologicalSpace (FiniteCompletion K v) =>
    @GeneralLinear.IsSupercuspidal (FiniteCompletion K v) _ t (r + 1) _ _ _ A.representation)
    (CompletionPadic.completion_topology_eq v)
  refine Iff.trans ?_ (iff_of_eq ht.symm)
  constructor
  · rintro ⟨c, hc⟩
    revert hc
    refine Quotient.inductionOn c ?_
    intro C hC
    change Correspondence.automorphicClassOf Kv C.toIrreducibleAdmissible =
      Correspondence.automorphicClassOf Kv B at hC
    obtain ⟨e⟩ := (Correspondence.automorphicClassOf_eq_iff Kv _ _).mp hC
    exact GeneralLinear.isSupercuspidal_of_equiv e C.property.2
  · intro h
    let C : GeneralLinear.SupercuspidalRep (F := Kv.Carrier) (n := r + 1) := ⟨B.obj, hI, h⟩
    exact ⟨C.isoClass, rfl⟩

/-- The supercuspidal class condition on a local factor is the irreducibility
and Jacquet-vanishing condition on its original representation. -/
theorem isSupercuspidal_iff_representation (A : LocalRealization K (r + 1) v) :
    A.IsSupercuspidal ↔ A.IsIrreducible ∧
      GeneralLinear.IsSupercuspidal (F := FiniteCompletion K v) (n := r + 1) A.representation := by
  constructor
  · rintro ⟨hI, hA, h⟩
    exact ⟨hI, (A.padicClass_isSupercuspidal_iff hI hA).mp h⟩
  · rintro ⟨hI, h⟩
    exact ⟨hI, h.1, (A.padicClass_isSupercuspidal_iff hI h.1).mpr h⟩

end LocalRealization

end LocalRealization

end Langlands.Automorphic
