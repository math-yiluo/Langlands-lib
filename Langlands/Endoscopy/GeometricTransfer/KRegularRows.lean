import Langlands.Endoscopy.GeometricTransfer.KImage
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.GeometricTransfer.RegularRows

/-! # Matching matrices on rational representatives of a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace KOrbital.Component
variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  (Y : RealStable) (c : Component α) (r : c.Rows Y.E)

def transversal (δ : c.regular r) : Finset (Regular α) :=
  letI := c.affineHom
  (r.R δ).reps

def factorAt (δ : c.regular r) (p : Regular α) : ℂ :=
  letI := c.affineHom
  r.N.extend Y.E r.b δ.val p.val

def determinantRoot : ℂ :=
  letI := c.affineHom
  ArchIntegrals.twistRoot r.N

def centralizerIndex (p : Regular α) : ℕ :=
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  ArchIntegrals.index c.D c.M p

theorem factorAt_ne_zero (δ : c.regular r) {p : Regular α}
    (hp : p ∈ transversal Y c r δ) : factorAt Y c r δ p ≠ 0 := by
  let := c.affineHom
  exact (NormData.extend_ne_zero_iff r.b δ.val p.val).mpr ((r.R δ).classes.mem ⟨p, hp⟩)

theorem centralizerIndex_pos (p : Regular α) : 0 < c.centralizerIndex p := by
  let := c.affine
  let := c.affineHom
  let := c.finiteType
  exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (ArchIntegrals.index_ne_zero c.D c.M p))

private theorem single_sum {X : Type} [DecidableEq X] (s : Finset X) (f : X → ℂ) (p : X) :
    (∑ q ∈ s, Finsupp.single q (f q)) p = if p ∈ s then f p else 0 := by
  rw [Finsupp.finsetSum_apply]
  by_cases h : p ∈ s
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem p h, Finsupp.single_eq_same]
    exact fun q _ hq => Finsupp.single_eq_of_ne hq.symm
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun q hq => Finsupp.single_eq_of_ne (by rintro rfl; exact h hq)

theorem coefficient (δ : c.regular r) (p : Regular α) :
    (matching Y.S Y.W Y.k Y.T c r).coeff δ p =
      if p ∈ transversal Y c r δ then
        determinantRoot Y c r * factorAt Y c r δ p * (c.centralizerIndex p : ℂ)⁻¹ else 0 := by
  exact single_sum (transversal Y c r δ)
    (fun q => determinantRoot Y c r * factorAt Y c r δ q * (c.centralizerIndex q : ℂ)⁻¹) p

end KOrbital.Component

namespace KDiagram
open KOrbital
variable {K : MW.KSpace} {C : Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E)

abbrev RegularRow := Z.diagram.Regular (Z.rows R)
abbrev Column (K : MW.KSpace) := Σ i, Regular (K.θ i)

def inRow (δ : Z.RegularRow R) (p : Column K) : Prop :=
  p.2 ∈ Component.transversal (Z.upper δ.1) (C p.1) (R δ.1 p.1) ⟨δ.2.val, δ.2.property p.1⟩

def rowFactor (δ : Z.RegularRow R) (p : Column K) : ℂ :=
  Component.factorAt (Z.upper δ.1) (C p.1) (R δ.1 p.1) ⟨δ.2.val, δ.2.property p.1⟩ p.2

def rowRoot (δ : Z.RegularRow R) (p : Column K) : ℂ :=
  Component.determinantRoot (Z.upper δ.1) (C p.1) (R δ.1 p.1)

def columnIndex (C : Data K) (p : Column K) : ℕ := (C p.1).centralizerIndex p.2

attribute [local instance] KOrbital.indexFintype

set_option maxHeartbeats 1000000 in
theorem row_coefficient (δ : Z.RegularRow R) (p : Column K) :
    (Z.rows R δ.1).coeff δ.2 p = if Z.inRow R δ p then
      Z.rowRoot R δ p * Z.rowFactor R δ p * (columnIndex C p : ℂ)⁻¹ else 0 := by
  have h := ArchOrbital.Family.coeff_apply (fun i => (C i).orbital) measureFrame
    (fun i => Component.matching (Z.upper δ.1).S (Z.upper δ.1).W (Z.upper δ.1).k
      (Z.upper δ.1).T (C i) (R δ.1 i)) δ.2 p.1 p.2
  have hm := h.trans (Component.coefficient (Z.upper δ.1) (C p.1) (R δ.1 p.1)
    ⟨δ.2.val, δ.2.property p.1⟩ p.2)
  refine hm.trans ?_
  by_cases hq : Z.inRow R δ p
  · exact (ite_eq_left hq).trans (ite_eq_left hq).symm
  · exact (ite_eq_right hq).trans (ite_eq_right hq).symm

universe t
variable {I J : Type t} [Fintype I] [Fintype J]

/-- A common list of the rational representatives of all components, with the
three entries of the MW normalization specified separately. -/
def Presents (δ : Z.RegularRow R) (p : I → Column K) (M : FiniteBlock I J) (j : J) : Prop :=
  Function.Injective p ∧ (∀ q, Z.inRow R δ q ↔ q ∈ Set.range p) ∧
    ∀ i, M.root j = Z.rowRoot R δ (p i) ∧ M.delta j i = Z.rowFactor R δ (p i) ∧
      M.index i = columnIndex C (p i)

/-- Build the block directly from the chosen transversals. The translation
condition concerns only ratios of transfer factors. -/
theorem exists_block (δ : J → Z.RegularRow R) (p : I → Column K) (hp : Function.Injective p)
    (hrep : ∀ j q, Z.inRow R (δ j) q ↔ q ∈ Set.range p)
    (root : J → ℂˣ) (hr : ∀ j i, (root j : ℂ) = Z.rowRoot R (δ j) (p i))
    (hs : Fintype.card I = Fintype.card J)
    (hsep : ∀ i k, i ≠ k → ∃ (σ : Equiv.Perm J) (a : ℂ), a ≠ 1 ∧ ∀ j,
      (Z.rowFactor R (δ (σ j)) (p i))⁻¹ * Z.rowFactor R (δ (σ j)) (p k) =
        a * ((Z.rowFactor R (δ j) (p i))⁻¹ * Z.rowFactor R (δ j) (p k))) :
    ∃ M : FiniteBlock I J, ∀ j, Z.Presents R (δ j) p M j := by
  have hn (j : J) (i : I) : Z.rowFactor R (δ j) (p i) ≠ 0 := by
    have hm := (hrep j (p i)).mpr ⟨i, rfl⟩
    exact Component.factorAt_ne_zero (Z.upper (δ j).1) (C (p i).1)
      (R (δ j).1 (p i).1) ⟨(δ j).2.val, (δ j).2.property (p i).1⟩ hm
  let M : FiniteBlock I J := {
    index := fun i => columnIndex C (p i)
    pos := fun i => (C (p i).1).centralizerIndex_pos (p i).2
    root := fun j => root j
    root_ne := fun j => (root j).ne_zero
    delta := fun j i => Z.rowFactor R (δ j) (p i)
    nonzero := hn
    size := hs
    separate := hsep }
  exact ⟨M, fun j => ⟨hp, hrep j, fun i => ⟨hr j i, rfl, rfl⟩⟩⟩

theorem enumerates {δ : Z.RegularRow R} {p : I → Column K} {M : FiniteBlock I J} {j : J}
    (h : Z.Presents R δ p M j) : (Z.rows R δ.1).Enumerates δ.2 p M j := by
  refine ⟨h.1, ?_, ?_⟩
  · intro q hq
    apply (h.2.1 q).mp
    by_contra hn
    apply Finsupp.mem_support_iff.mp hq
    exact (Z.row_coefficient R δ q).trans (ite_eq_right hn)
  · intro i
    obtain ⟨hr, hd, hi⟩ := h.2.2 i
    have hm := (h.2.1 (p i)).mpr ⟨i, rfl⟩
    exact (Z.row_coefficient R δ (p i)).trans ((ite_eq_left hm).trans (by
      rw [FiniteBlock.coeff, hr, hd, hi]))

theorem rows_of_presents (A : RealCusp.Coordinates.{0,0,0,t} Z.diagram (Z.rows R))
    (h : ∀ a j, Z.Presents R (A.row a j) (fun i => A.orbit (A.rep ⟨a, i⟩)) (A.matrix a) j) :
    A.Rows := A.rows_of_enumerated fun a j => Z.enumerates R (h a j)

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
