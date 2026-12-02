import Langlands.AlgebraicGeometry.FieldSmoothTopologicalKrullDimProof
import Langlands.AlgebraicGeometry.SchemeLocalFiberDimension
import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreBaseIso
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreDimensionSpecialization
import WeilConjectures.Mathlib.AlgebraicGeometry.Properties

/-! # Dimension of a flat model from its specified generic fibre -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Langlands.AlgebraicGeometry

section Fibre

variable {X S C T : Scheme.{u}} {p : X ⟶ S} {c : C ⟶ T} {i : C ⟶ X} {b : T ⟶ S}

/-- The underlying space of a specified pullback over a one-point scheme, when
its map to the total space is a preimmersion, is the actual fibre over that point. -/
def specifiedFibreHomeomorph [Subsingleton T] [IsPreimmersion i]
    (hi : IsPullback i c p b) (t : T) : C ≃ₜ p.fiber (b t) := by
  have hr : Set.range i = p ⁻¹' {b t} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change p (i z) = b t
      exact (congrArg (fun f : C ⟶ S => f z) hi.w).trans (congrArg b (Subsingleton.elim _ _))
    · intro hx
      obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback hi x t hx
      exact ⟨z, hz⟩
  exact i.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hr).trans (p.fiberHomeo (b t)).symm)

private theorem localDim_asFiber_eq (p : X ⟶ S) (x : X) (s : S) (hxs : p x = s)
    (y : p.fiber s) (hy : p.fiberι s y = x) :
    stacksTopologicalKrullDimAt (p.fiber (p x)) (p.asFiber x) =
      stacksTopologicalKrullDimAt (p.fiber s) y := by
  subst s
  have hey : p.asFiber x = y := (p.fiberι (p x)).isEmbedding.injective (by simpa using hy.symm)
  rw [hey]

/-- All fibres of a flat, locally finitely presented map with irreducible total space
have dimension at most that of the fibre through the generic point of the total space. -/
theorem topologicalKrullDim_fiber_le_genericPoint [IrreducibleSpace X] (p : X ⟶ S)
    [Flat p] [LocallyOfFinitePresentation p] (s : S) :
    topologicalKrullDim (p.fiber s) ≤ topologicalKrullDim (p.fiber (p (genericPoint X))) := by
  rw [SchemeFiberGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents (X := p.fiber s)]
  refine iSup_le fun Z => ?_
  let z := genericPoints.ofComponent Z
  let x := p.fiberι s z.1
  have hxs : p x = s := (p.fiberHomeo s z.1).2
  have hdim := topologicalKrullDimAt_fiber_eq_of_specialization_of_mem_genericPoints p
    (genericPoint_specializes x) (mem_genericPoints_asFiber_fiberι p s z.1 z.2)
  have : LocallyOfFiniteType (p.fiberToSpecResidueField s) := by
    change LocallyOfFiniteType (pullback.snd p (S.fromSpecResidueField s))
    infer_instance
  calc topologicalKrullDim Z.1
      ≤ stacksTopologicalKrullDimAt (p.fiber s) z.1 := by
        rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents
          (S.residueField s) _ (p.fiberToSpecResidueField s)]
        exact le_iSup₂_of_le Z.1 ⟨Z.2, (genericPoints.isGenericPoint_ofComponent Z).mem⟩ le_rfl
    _ = stacksTopologicalKrullDimAt (p.fiber (p x)) (p.asFiber x) :=
      (localDim_asFiber_eq p x s hxs z.1 rfl).symm
    _ = stacksTopologicalKrullDimAt (p.fiber (p (genericPoint X))) (p.asFiber (genericPoint X)) :=
      hdim.symm
    _ ≤ _ := topologicalKrullDimAt_le_topologicalKrullDim _

end Fibre

/-- A quasi-compact irreducible flat model over a DVR with specified nonempty generic fibre
of dimension at most `d` has dimension at most `d + 1`. -/
theorem topologicalKrullDim_le_succ_of_flat_dvr_model
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X C : Scheme.{u}} [IrreducibleSpace X] [Nonempty C]
    [CompactSpace X] (p : X ⟶ Spec (.of R)) [Flat p] [LocallyOfFiniteType p]
    {c : C ⟶ Spec (.of K)} {i : C ⟶ X} (hi : IsPullback i c p (Spec.algebraMap R K))
    (d : ℕ) (hd : topologicalKrullDim C ≤ d) : topologicalKrullDim X ≤ d + 1 := by
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hi.flip ‹_›
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range i :=
    ((genericPoint_spec X).mem_open_set_iff i.isOpenEmbedding.isOpen_range).mpr
      ⟨_, trivial, Classical.arbitrary C, rfl⟩
  have hη : p (genericPoint X) = (Spec.algebraMap R K) (c z) := by
    rw [← hz]
    exact congrArg (fun f : C ⟶ Spec (.of R) => f z) hi.w
  have hgen : topologicalKrullDim (p.fiber (p (genericPoint X))) ≤ d := by
    rw [hη, ← (specifiedFibreHomeomorph hi (c z)).isHomeomorph.topologicalKrullDim_eq]
    exact hd
  have hbase : topologicalKrullDim (Spec (.of R)) = 1 := by
    change topologicalKrullDim (PrimeSpectrum R) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, IsDiscreteValuationRing.ringKrullDim_eq_one]
  apply FieldSmoothTopologicalKrullDim.topologicalKrullDim_le_of_stalk X (d + 1)
  intro x _
  rw [ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat p x]
  have hs := ringKrullDim_stalk_le_topologicalKrullDim (p x)
  rw [hbase] at hs
  have hf := (ringKrullDim_stalk_le_topologicalKrullDim (p.asFiber x)).trans
    ((topologicalKrullDim_fiber_le_genericPoint p (p x)).trans hgen)
  simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : WithBot ℕ∞)] using add_le_add hs hf

end Langlands.AlgebraicGeometry
