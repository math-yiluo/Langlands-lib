import Langlands.AbelianScheme.RegularModel.NumericalDataStatement
import Langlands.AbelianScheme.RegularModel.MulticrossAlgebraProof

/-! # Multicross points on the geometric closed fibre with smooth components -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  (x : X ⟶ Spec (.of R))

local notation "k" => IsLocalRing.ResidueField R
local notation "p" => modelClosedFibreHom x
local notation "α" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Ybar" => (pullback p α : Scheme)
local notation "pbar" => pullback.snd p α

/-- On the geometric closed fibre with smooth reduced components, a multicross point
lies on a smooth subcurve cut out by one local equation and is therefore a node. -/
theorem isOrdinaryDoublePoint_of_modelClosedFibre_multicross
    [IsProper x] (D : RegularModelNumericalData x)
    (hs : ∀ i, Smooth (modelComponentHom x (D.components i)))
    (hdim : topologicalKrullDim Ybar ≤ 1) {y : Ybar} (hy : IsMulticrossPoint pbar y) :
    IsOrdinaryDoublePoint pbar y := by
  let f := pullback.fst p α
  obtain ⟨S, hS, hmem⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {f y} isIrreducible_singleton
  let s : ModelComponentIndex x := ⟨S, hS⟩
  let i := (modelComponentIdeal x s).subschemeι
  have hrange : f y ∈ Set.range i := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    let Z : Closeds (modelClosedFibre x) := ⟨S, isClosed_of_mem_irreducibleComponents S hS⟩
    change f y ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support
    have hZ : Z ≤ (Scheme.IdealSheafData.vanishingIdeal Z).support :=
      Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl
    exact hZ (hmem (Set.mem_singleton (f y)))
  let j := pullback.fst f i
  let a := pullback.snd f i
  have hyj : y ∈ Set.range j := by
    rw [show j = pullback.fst f i from rfl, Scheme.Pullback.range_fst]
    exact hrange
  obtain ⟨z, rfl⟩ := hyj
  have hbase : IsPullback a (j ≫ pbar) (modelComponentHom x s) α :=
    (IsPullback.of_hasPullback f i).flip.paste_vert (IsPullback.of_hasPullback p α)
  have hps : Smooth (modelComponentHom x s) := by
    obtain ⟨t, ht⟩ := D.components.surjective s
    rw [← ht]
    exact hs t
  let : Smooth (j ≫ pbar) := MorphismProperty.of_isPullback hbase hps
  have : IsClosedImmersion (Spec.algebraMap R k) := by
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R k)))
    exact IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : IsClosedImmersion (modelClosedFibreι x) := inferInstance
  let I := (modelComponentι x s).ker
  have htotal : IsPullback i (𝟙 _) (modelClosedFibreι x) (modelComponentι x s) :=
    IsPullback.of_vert_isIso_mono ⟨by simp [i, modelComponentι]⟩
  have hpb : IsPullback j a (f ≫ modelClosedFibreι x) (modelComponentι x s) := by
    simpa only [Category.comp_id] using (IsPullback.of_hasPullback f i).paste_vert htotal
  have hker : j.ker = I.comap (f ≫ modelClosedFibreι x) := by
    rw [← hpb.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _
  have hI : I.IsInvertible := by
    obtain ⟨t, ht⟩ := D.components.surjective s
    change (modelComponentι x s).ker.IsInvertible
    rw [← ht]
    exact D.ideal_invertible t
  have hprin : j.ker.IsLocallyPrincipal :=
    hker.symm ▸ hI.isLocallyPrincipal.comap (f ≫ modelClosedFibreι x)
  exact isOrdinaryDoublePoint_of_isMulticross_of_smoothSubcurve pbar j hdim hprin hy

end Langlands.AbelianScheme
