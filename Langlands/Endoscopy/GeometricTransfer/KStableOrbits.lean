import Langlands.Endoscopy.GeometricTransfer.ArchStableOrbits
import Langlands.Endoscopy.GeometricTransfer.KStableSupport
import Langlands.Endoscopy.GeometricTransfer.KJet

/-! # Geometric distributions over stable semisimple classes on real K-spaces -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {K : MW.KSpace} (C : Data K)

/-- Rational orbit representatives over the part of a stable class in each
component. The part may be empty. -/
def stablePartRepresentatives (s : K.points) (i : K.family.Index) :
    OrbitRepresentatives (K.θ i) (part (stableSemisimpleClass K s) i) := by
  classical
  letI := (C i).affine
  letI := (C i).affineHom
  letI := (C i).finiteType
  apply Classical.choice
  rcases (part (stableSemisimpleClass K s) i).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact OrbitRepresentatives.ofSemisimple (C i).D.reductive
      (C i).D.finiteOrder (fun _ hs => hs.elim) finite_empty (Subset.refl _) (fun _ hs => hs.elim)
  · rw [part_stableSemisimpleClass hx]
    exact ⟨stableChartRepresentatives (C i).D.reductive (C i).D.finiteOrder x hx.1⟩

/-- A union indexed by points, allowing several representatives of a class. -/
def stableUnion (B : Set K.points) : Set K.points := ⋃ s ∈ B, stableSemisimpleClass K s

variable {B : Set K.points}

def stableUnionRepresentatives (hB : B.Finite) (i : K.family.Index) :
    OrbitRepresentatives (K.θ i) (part (stableUnion B) i) := by
  letI := (C i).affine
  letI := (C i).affineHom
  letI := (C i).finiteType
  let R (s : K.points) := stablePartRepresentatives C s i
  have hm (x : (K.family.component i).points) : x ∈ part (stableUnion B) i ↔
      ∃ s ∈ B, x ∈ part (stableSemisimpleClass K s) i := by
    simp [part, stableUnion]
  refine Classical.choice (OrbitRepresentatives.ofSemisimple (C i).D.reductive
    (C i).D.finiteOrder ?_ (hB.biUnion fun s _ => (R s).finite) ?_ ?_)
  · intro x hx
    obtain ⟨s, _, hs⟩ := (hm x).mp hx
    exact hs.1
  · intro r hr
    obtain ⟨s, hs, he⟩ := mem_iUnion₂.mp hr
    exact (hm r).mpr ⟨s, hs, (R s).inside he⟩
  · intro x hx
    obtain ⟨s, hs, he⟩ := (hm x).mp hx
    obtain ⟨r, hr, hc⟩ := (R s).covers x he
    exact ⟨r, mem_iUnion₂.mpr ⟨s, hs, hr⟩, hc⟩

theorem atStableClass_eq (s : K.points) :
    atStableClass C s = (invariant C).supported (locus (stableSemisimpleClass K s)) :=
  geomOver_eq C _ (stablePartRepresentatives C s)

theorem geomOver_stableUnion (hB : B.Finite) :
    geomOver C (stableUnion B) = (invariant C).supported (locus (stableUnion B)) :=
  geomOver_eq C _ (stableUnionRepresentatives C hB)

/-- The continuous dual of the localized test quotient at a stable class. -/
def stableLocalDual (s : K.points) :
    ((invariant C).Local (locus (stableSemisimpleClass K s)) →L[ℂ] ℂ) ≃ₗ[ℂ] atStableClass C s :=
  ((invariant C).supportedEquiv _).trans (LinearEquiv.ofEq _ _ (atStableClass_eq C s).symm)

theorem stableLocalDual_apply (s : K.points)
    (d : (invariant C).Local (locus (stableSemisimpleClass K s)) →L[ℂ] ℂ) (f : I C) :
    (stableLocalDual C s d).val f = d ((invariant C).localize _ f) := rfl

include C in
private theorem reductive (i : K.family.Index) : IsConnectedReductive (K.family.component i).G := by
  let _ := (C i).affine
  let _ := (C i).affineHom
  let _ := (C i).finiteType
  exact (C i).D.reductive

/-- The rational semisimple part in each component. -/
def jordan (x : K.points) : K.points :=
  ⟨x.1, jordanBase (reductive C x.1) (K.θ x.1) x.2⟩

theorem jordan_semisimple (x : K.points) : K.Semisimple (jordan C x) :=
  (jordanBase_spec (reductive C x.1) (K.θ x.1) x.2).1

theorem locus_eq_preimage (O : Set K.points) : locus O = jordan C ⁻¹' O := by
  ext x
  change x.2 ∈ overSemisimple (K.θ x.1) (part O x.1) ↔ _
  rw [overSemisimple_eq_preimage (reductive C x.1)]
  rfl

/-- Finite rational orbit support is equivalent to support over a finite union
of stable semisimple classes, for continuous functionals on the invariant quotient. -/
theorem mem_geometric_stable_iff (d : I C →L[ℂ] ℂ) :
    d ∈ geometric C ↔ ∃ B : Set K.points, B.Finite ∧ (∀ s ∈ B, K.Semisimple s) ∧
      d ∈ (invariant C).supported (locus (stableUnion B)) := by
  constructor
  · rintro ⟨A, hA, hd⟩
    refine ⟨jordan C '' A, hA.image _, ?_, (invariant C).supported_mono ?_ hd⟩
    · rintro _ ⟨x, _, rfl⟩
      exact jordan_semisimple C x
    · rw [locus_eq_preimage C]
      intro x hx
      obtain ⟨⟨i, p⟩, hp, y, hy, rfl⟩ := mem_iUnion₂.mp hx
      obtain ⟨g, _, rfl⟩ := hy
      refine mem_iUnion₂.mpr ⟨jordan C ⟨i, p⟩, mem_image_of_mem _ hp, jordan_semisimple C _, ?_⟩
      change K.Stable ⟨i, jordanBase (reductive C i) (K.θ i) p⟩
        ⟨i, jordanBase (reductive C i) (K.θ i) ((rationalTwist (K.θ i)).conj g p)⟩
      rw [jordanBase_conj]
      exact stable_conj i _ g
  · rintro ⟨B, hB, _, hd⟩
    rw [← geomOver_stableUnion C hB] at hd
    exact hd.1

end Langlands.Endoscopy.GeometricTransfer.KOrbital
