import Langlands.Ngo.Counting.CompletedSections
import Langlands.Ngo.Counting.CompletedPointsProof
import Langlands.AlgebraicGeometry.PointTopology.FixedCoefficientDescentProof

/-! # Descent of the two sets of fixed sections to the base field -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle Endoscopy.StableOrbit MulAction
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function ValuativeRel

universe u

open Langlands.AlgebraicGeometry.PointTopology

namespace CompletedSections

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {Z : Over (Spec (.of F))}

private theorem epi (F K : Type u) [Field F] [Field K] [Algebra F K] :
    Epi (sectionProjection K F) := by
  have := FieldPoints.effectiveEpi_specMap F K
  have : Epi (sectionProjection K F).left :=
    inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap F K))))
  exact Over.epi_of_epi_left _

private theorem descends {D : Type u} (σ : D → Gal(K/F))
    (hs : ∀ z : K, z ∈ Set.range (algebraMap F K) ↔ ∀ i, σ i z = z)
    (p : cover F K ⟶ Z) (hp : ∀ i, arrow F K (σ i) ≫ p = p) :
    ∃ x : RationalPoint F Z, (fixedSection K x).val = p := by
  have hd := (fixedCoefficientDescent (Algebra.ofId F K) (algebraMap F K).injective
    (fun i => (σ i).toAlgHom) hs Z).1
  obtain ⟨q, hq⟩ := (hd p).mpr hp
  obtain ⟨x, rfl⟩ := (rationalPointEquiv F Z).surjective q
  refine ⟨x, ?_⟩
  apply Over.OverMorphism.ext
  have h := congrArg (fun t : RingPoint F Z K => t.left) hq
  change baseMap F K ≫ (rationalPointEquiv F Z x).left = p.left at h
  rw [rationalPointEquiv_left] at h
  exact h

private theorem bijective [IsGalois F K] :
    Bijective (fun x : RationalPoint F Z => fixedSection K x) := by
  constructor
  · intro x y h
    have := epi F K
    exact (cancel_epi (sectionProjection K F)).mp (congrArg Subtype.val h)
  · intro p
    obtain ⟨x, hx⟩ := descends (id : Gal(K/F) → Gal(K/F))
      (fun z => InfiniteGalois.mem_range_algebraMap_iff_fixed z) p.val p.property
    exact ⟨x, Subtype.ext hx⟩

private theorem bijective_single (τ : Gal(K/F))
    (hτ : ∀ z : K, τ z = z ↔ ∃ a, algebraMap F K a = z) :
    letI := galoisOnSections K Z
    Bijective (fun x : RationalPoint F Z => (⟨(fixedSection K x).val,
      (fixedSection K x).property τ⟩ : {p : cover F K ⟶ Z // τ • p = p})) := by
  let := galoisOnSections K Z
  constructor
  · intro x y h
    have := epi F K
    exact (cancel_epi (sectionProjection K F)).mp (congrArg Subtype.val h)
  · intro p
    obtain ⟨x, hx⟩ := descends (fun _ : PUnit.{u+1} => τ)
      (fun z => (hτ z).symm.trans ⟨fun h _ => h, fun h => h PUnit.unit⟩)
      p.val (fun _ => p.property)
    exact ⟨x, Subtype.ext hx⟩

private theorem act_iff (K : Type u) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (.of F))} (b : SchemeAction G Z) (g : rationalPoints G)
    (x y : RationalPoint F Z) :
    b.act (baseChangeCoeffEquiv F K G (rationalExtend F K G g)) (fixedSection K x).val =
      (fixedSection K y).val ↔ b.act g x = y := by
  have := epi F K
  have he : baseChangeCoeffEquiv F K G (rationalExtend F K G g) = sectionProjection K F ≫ g := by
    rw [baseChangeCoeffEquiv_rationalExtend]
    apply Over.OverMorphism.ext
    change baseMap F K ≫ (rationalCoeffEquiv F G g).left = baseMap F K ≫ g.left
    rw [rationalCoeffEquiv_left]
  change b.act _ (sectionProjection K F ≫ x) = sectionProjection K F ≫ y ↔ _
  rw [he, ← b.naturality, cancel_epi]

end CompletedSections

set_option maxHeartbeats 1100000 in
/-- Both sets of fixed sections consist exactly of extensions of rational
points. Transport by a rational group element can be checked over the base. -/
theorem completedSections : CompletedSectionsStatement.{u} := by
  intro F _ _ _ _ Fr hFr K _ _ _ Z L τ
  let := galoisOnSections K Z
  let := galoisOnSections L Z
  have hlift := ((completedPoints F).2 Fr hFr).1
  obtain ⟨_, ⟨_, hj⟩, _⟩ := completedFixed F
  have hK := CompletedSections.bijective (F := F) (K := K) (Z := Z)
  have hL := CompletedSections.bijective_single (Z := Z) τ (hj Fr hlift).2
  let e := Equiv.ofBijective _ hK
  let f := e.symm.trans (Equiv.ofBijective _ hL)
  have hf (x : RationalPoint F Z) : (f (fixedSection K x)).val = (fixedSection L x).val := by
    change ((Equiv.ofBijective _ hL) (e.symm (e x))).val = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨hK, f, ⟨hf, ?_⟩, ?_⟩
  · intro G b g p q
    obtain ⟨x, rfl⟩ := hK.2 p
    obtain ⟨y, rfl⟩ := hK.2 q
    rw [hf, hf]
    exact (CompletedSections.act_iff K b g x y).trans (CompletedSections.act_iff L b g x y).symm
  · intro f' hf'
    apply Equiv.ext
    intro p
    obtain ⟨x, rfl⟩ := hK.2 p
    exact Subtype.ext ((hf'.1 x).trans (hf x).symm)

end Langlands.Ngo.Counting
