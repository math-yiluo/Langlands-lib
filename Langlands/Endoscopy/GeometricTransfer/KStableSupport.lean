import Langlands.Endoscopy.GeometricTransfer.KSupport
import Langlands.Endoscopy.MW.KStableProof

/-! # Stable and geometric semisimple support in real K-spaces -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {K : MW.KSpace} (C : Data K)

/-- Semisimple points geometrically conjugate to `s` across the K-space. -/
abbrev geometricSemisimpleClass (K : MW.KSpace) (s : K.points) : Set K.points :=
  stableClass K s

/-- The semisimple members of the stable class through `s`, using (st1). -/
def stableSemisimpleClass (K : MW.KSpace) (s : K.points) : Set K.points :=
  {t | K.Semisimple t ∧ K.Stable s t}

theorem stableSemisimpleClass_subset_geometric (s : K.points) :
    stableSemisimpleClass K s ⊆ geometricSemisimpleClass K s :=
  fun t ht => ⟨ht.1, (MW.kStable K).2.2.1 s t ht.2⟩

theorem stableSemisimpleClass_eq {s t : K.points} (h : K.Stable s t) :
    stableSemisimpleClass K s = stableSemisimpleClass K t := by
  have e := (MW.kStable K).2.1
  exact Set.ext fun _ => and_congr_right fun _ =>
    ⟨e.trans (e.symm h), e.trans h⟩

/-- Rational twisted conjugation within one component satisfies (st1). -/
theorem stable_conj (i : K.family.Index) (p x : (K.family.component i).points) :
    K.Stable ⟨i, p⟩ ⟨i, (rationalTwist (K.θ i)).conj x p⟩ := by
  let H := (K.family.component i).G
  apply (MW.kStable K).2.1.symm
  apply ((MW.kStable K).2.2.2.1 i _ _).mpr
  refine ⟨H.constantPoint x⁻¹ _, ?_, fun σ => ?_⟩
  · change H.constantPoint (x⁻¹ * p * (x ≫ (K.θ i).hom.hom.hom)) _ = _
    rw [MW.twistedAction, constantPoint_mul, constantPoint_mul, constantPoint_inv,
      ← constantPoint_comp, GrpObj.inv_comp, inv_inv]
  · rw [H.constantPoint_naturality, mul_inv_cancel]
    exact Subgroup.one_mem _

/-- In a component meeting the class, one can test membership inside that chart. -/
theorem part_stableSemisimpleClass {s : K.points} {i : K.family.Index}
    {x : (K.family.component i).points} (hx : x ∈ part (stableSemisimpleClass K s) i) :
    part (stableSemisimpleClass K s) i =
      {z | K.Semisimple ⟨i, z⟩ ∧ MW.StableInChart (K.θ i) x z} := by
  rw [stableSemisimpleClass_eq (K := K) (t := ⟨i, x⟩) hx.2]
  exact Set.ext fun z => and_congr_right fun _ => (MW.kStable K).2.2.2.1 i x z

/-- The space for the stable semisimple class of `s`. -/
abbrev atStableClass (s : K.points) := geomOver C (stableSemisimpleClass K s)

/-- The space over the entire geometric semisimple class of `s`. -/
abbrev atGeometricClass (s : K.points) := atClass C s

theorem geomOver_mono {O P : Set K.points} (h : O ⊆ P) : geomOver C O ≤ geomOver C P := by
  apply inf_le_inf_left
  apply (invariant C).supported_mono
  rintro x ⟨s, hs, hx⟩
  exact ⟨s, h hs, hx⟩

theorem atStableClass_le_atGeometricClass (s : K.points) : atStableClass C s ≤ atGeometricClass C s :=
  geomOver_mono C (stableSemisimpleClass_subset_geometric s)

end Langlands.Endoscopy.GeometricTransfer.KOrbital
