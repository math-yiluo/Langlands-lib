import Langlands.Endoscopy.ConnectedCentreBoundary
import Langlands.Ngo.Local.CyclicLeadingTerm
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The centre in cyclic cocharacter coinvariants -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LinearAlgebra.DominantTriangular Representation Multiplicative

universe u v t z

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup)

/-- The action on the character lattice through the inertia map. -/
abbrev characterRep : Representation ℤ I D.X := D.datum.weylGroupRootRep.comp w

/-- Restriction from the fixed torus to the centre on character groups. -/
def restrictCentre : (characterRep D w).Coinvariants →ₗ[ℤ] D.X ⧸ Q D :=
  Coinvariants.lift (characterRep D w) (Q D).mkQ (by
    intro i
    apply LinearMap.ext
    intro x
    apply (Submodule.Quotient.eq (Q D)).mpr
    apply sub_mem_rootSpan_of_mem_reflectionGroup (P := D.datum)
      (w := (w i).val.weightEquiv)
    unfold reflectionGroup
    rw [← RootPairing.range_weylGroup_weightHom]
    exact ⟨w i, rfl⟩)

/-- The same restriction on torsion characters, dual to the centre map on components. -/
def restrictCentreTorsion : Submodule.torsion ℤ (characterRep D w).Coinvariants →+
    Submodule.torsion ℤ (D.X ⧸ Q D) :=
  ((restrictCentre D w).comp (Submodule.torsion ℤ _).subtype).toAddMonoidHom.codRestrict
    (Submodule.torsion ℤ _).toAddSubgroup (by
      intro x
      obtain ⟨a, ha⟩ := x.property
      refine ⟨a, ?_⟩
      change (a.val : ℤ) • restrictCentre D w x.val = 0
      rw [← map_smul, show a.val • x.val = 0 from ha, map_zero])

/-- Leading-term evaluation identifies torsion cocharacter coinvariants with the
characters of torsion character coinvariants. Under this identification the
centre has image the kernel of the map to the auxiliary coinvariants. -/
def CyclicCentreImageStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup)
    (s : D.datum.weylGroup) (_ : Subgroup.zpowers s = w.range),
    let A := (cocharacterRep D w).Coinvariants
    let B := (characterRep D w).Coinvariants
    let f := coinvariantMap D w
    LinearMap.ker f = LinearMap.range (boundary D w s) ∧
    (∃ e : (A ⧸ LinearMap.range (boundary D w s)) ≃ₗ[ℤ] LinearMap.range f,
      ∀ y : A, (e (Submodule.Quotient.mk y)).val = f y) ∧
    ∀ (n : ℕ) [NeZero n] (_ : s ^ n = 1) {K : Type z} [Field K] [IsAlgClosed K]
      (ζ : Kˣ) (_ : IsPrimitiveRoot (ζ : K) n),
      ∃! e : Multiplicative (Submodule.torsion ℤ A) ≃*
          (Multiplicative (Submodule.torsion ℤ B) →* Kˣ),
        (∀ (y : D.Y) (x : D.X) (hy : Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ A)
          (hx : Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ B),
          e (ofAdd ⟨_, hy⟩) (ofAdd ⟨_, hx⟩) = ζ ^ D.datum.toLinearMap
            (cyclicWeight s.val.weightMap n x) y) ∧
        ∀ y : A, f y = 0 ↔ ∃ hy : y ∈ Submodule.torsion ℤ A,
          ∃ χ : Multiplicative (Submodule.torsion ℤ (D.X ⧸ Q D)) →* Kˣ,
            χ.comp (restrictCentreTorsion D w).toMultiplicative = e (ofAdd ⟨y, hy⟩)

end Langlands.Ngo.Local
