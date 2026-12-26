import Langlands.Stabilization.Geometric.Descent.CentralQuotientProduct
import Langlands.Stabilization.Geometric.Descent.DescendantProjection

/-! # Independence of the presentation of the central projection -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q R : GlobalKGroup F}
    {S : Finset (Place F)} {K : ∀ i, Levels (G.component i).G}
    {q : GlobalCentralExtension G Q} {p : GlobalCentralExtension G R}

/-- Equivalence of pairs by simultaneous conjugation and translation by a
central unit depends only on the embedded central torus. -/
theorem SameRationalClass.of_kernel_eq {a b : RationalPairs G}
    (h : SameRationalClass q S K a b) (he : q.kernel = p.kernel) :
    SameRationalClass p S K a b := by
  cases h with
  | @of_conj i s s' a a' z hz g hg t ht hu =>
    have h' : ∃ z' ∈ centralUnits S (p.kernel.embed i) (K i),
        g⁻¹ * s' * g = rationalPoints.map (p.kernel.embed i) z' * s := by
      rw [← he]
      exact ⟨z, hz, hg⟩
    obtain ⟨z', hz', hg'⟩ := h'
    exact .of_conj z' hz' g hg' t ht hu

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.Γ}

local notation "q₀" => QuotientFrame.globalExtension q.globalKernel

namespace InvariantRow

/-- Retain the representative, measure, ratio and raw coefficient on passing
from a given quotient to the quotient constructed from its kernel. -/
def toKernel (y : InvariantRow A) : InvariantRow (q := q₀) A :=
  ⟨y.rep, y.measure, y.ratio, y.realizes, y.raw⟩

/-- Read the same row in the original presentation. -/
def ofKernel (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    (y : InvariantRow (q := QuotientFrame.globalExtension q.globalKernel) A) : InvariantRow A :=
  ⟨y.rep, y.measure, y.ratio, y.realizes, y.raw⟩

theorem mass_toKernel (y : InvariantRow A) (K : ∀ i, Levels (G.component i).G) :
    y.toKernel.mass K = y.mass K := by
  unfold mass
  rw [← q.kernel_eq]
  rfl

end InvariantRow

namespace InvariantExpansion

/-- Change the presentation, preserving even the indexing type of the sum. -/
def toKernel (Y : InvariantExpansion A e K) : InvariantExpansion (q := q₀) A e K where
  I := Y.I
  row j := (Y.row j).toKernel
  label := Y.label
  meets := Y.meets
  unique j k h := Y.unique j k (h.of_kernel_eq q.kernel_eq)
  covers a ha hm := by
    obtain ⟨j, hj⟩ := Y.covers a ha hm
    exact ⟨j, hj.of_kernel_eq q.kernel_eq.symm⟩

/-- Transport representatives from the constructed quotient back to the given one. -/
def ofKernel (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    (Y : InvariantExpansion (q := QuotientFrame.globalExtension q.globalKernel) A e K) :
    InvariantExpansion A e K where
  I := Y.I
  row j := InvariantRow.ofKernel q (Y.row j)
  label := Y.label
  meets := Y.meets
  unique j k h := Y.unique j k (h.of_kernel_eq q.kernel_eq.symm)
  covers a ha hm := by
    obtain ⟨j, hj⟩ := Y.covers a ha hm
    exact ⟨j, hj.of_kernel_eq q.kernel_eq⟩

theorem projects_toKernel_iff (Y : InvariantExpansion A e K) (C : CoefficientFamilies.{u,v,w,r} A) :
    Y.toKernel.Projects C ↔ Y.Projects C := by
  unfold Projects
  apply iff_of_eq
  apply congrArg (C.aEll e = ·)
  change (∑ j : Y.I, (Y.row j).toKernel.mass K) = _
  exact Finset.sum_congr rfl fun j _ => (Y.row j).mass_toKernel K

end InvariantExpansion

namespace RawInvariant

/-- The full projection input, including support and the quantifier over all
choices of representatives, is invariant under passage to the constructed
quotient by the same torus. -/
theorem projection_toKernel_iff (a : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} A)
    (e : A.Γ) (K : ∀ i, Levels (G.component i).G) :
    a.Projection (q := q₀) C e K ↔ a.Projection (q := q) C e K := by
  constructor
  · intro ha
    constructor
    · obtain ⟨Y, hY⟩ := ha.finite
      exact ⟨InvariantExpansion.ofKernel q Y, hY⟩
    · exact fun y => ha.support y.toKernel
    · exact fun Y hY => (Y.projects_toKernel_iff C).mp (ha.projects Y.toKernel hY)
  · intro ha
    constructor
    · obtain ⟨Y, hY⟩ := ha.finite
      exact ⟨Y.toKernel, hY⟩
    · exact fun y => ha.support (InvariantRow.ofKernel q y)
    · intro Y hY
      exact ((InvariantExpansion.ofKernel q Y).projects_toKernel_iff C).mpr
        (ha.projects (InvariantExpansion.ofKernel q Y) hY)

/-- The projection on the unipotent block can be checked using just the
quotient constructed from the given central data. -/
theorem throughQuotient_iff {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {U : GeometricTests ζ S} {D : DistributionBasis ζ S U} (a : RawInvariant ζ S)
    (C : CoefficientFamilies.{u,v,w,r} D) (l : G.Index) (L : ∀ i, Levels (G.component i).G) :
    a.ThroughQuotient C l L ↔
      ∀ e : ↥(D.ΓunipAt (G.indices S l)), e.val ∈ D.Γell → D.admissibleΓ e.val →
        a.Projection (q := QuotientFrame.globalExtension Z) C e.val L := by
  constructor
  · rintro ⟨P, r, h, ha⟩
    subst Z
    intro e he hadm
    exact (projection_toKernel_iff (q := r) a C e.val L).mpr (ha e he hadm)
  · intro ha
    exact ⟨QuotientFrame.global Z, QuotientFrame.globalExtension Z, rfl, ha⟩

end RawInvariant

end Langlands.Stabilization.Geometric.Descent
