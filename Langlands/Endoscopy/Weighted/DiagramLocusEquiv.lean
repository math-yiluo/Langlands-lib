import Langlands.Endoscopy.Weighted.GeometricMatchingLocus
import Langlands.Endoscopy.Weighted.DiagramPinnedDirection
import Langlands.Endoscopy.Weighted.DiagramLeviRealizationProof
import Langlands.Endoscopy.Weighted.DiagramRemovalProof
import Langlands.Endoscopy.Weighted.DiagramExistenceProof

/-! # Rational diagram points and the ambient matching locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramLeviModel
open GroupScheme Langlands.Endoscopy.Weighted.Unramified CentralProjection LeviRealization
attribute [local instance] diagramTopology

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  (M : DiagramLeviModel C) (j : P.L.rows.regular)

local notation "γ₀" => C.target (P.L.q j.val)
local notation "L₀" => GeometricLevi.matchingLocus (C.geometric diagramRemoval) j

/-- The chart takes rational conjugation to conjugation by the corresponding
point of the Levi. -/
theorem geometric_conj (u : rationalPoints D.G) (x : P.L.X) :
    C.coordinates.geometric (P.L.P.conj (M.f u) x) =
      B.conj (twistRationalMap F D.G u) (C.coordinates.geometric x) := by
  rw [TwistedSpace.conj, C.coordinates.right, C.coordinates.left, map_inv, M.geometric]
  rfl

include M in
theorem conjugate_iff (x y : P.L.X) :
    B.IsConjugate (twistRationalMap F D.G).range (C.coordinates.geometric x)
      (C.coordinates.geometric y) ↔ P.R.space.IsConjugate P.M (P.L.incl x) (P.L.incl y) := by
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, hu⟩
    rw [← M.geometric_conj] at hu
    exact ⟨_, (M.f u).property, (P.L.conj (M.f u) x).symm.trans
      (congrArg P.L.incl (geometric_injective M hu))⟩
  · rintro ⟨a, ha, he⟩
    obtain ⟨u, hu⟩ := M.f.surjective ⟨a, ha⟩
    refine ⟨_, ⟨u, rfl⟩, ?_⟩
    rw [← M.geometric_conj, hu]
    exact congrArg _ (P.L.injective ((P.L.conj ⟨a, ha⟩ x).trans he))

include M in
theorem diagram_preimage {δ : X} (h : δ ∈ O.diagramLocus γ₀) :
    ∃ x, C.coordinates.geometric x = δ ∧ P.L.incl x ∈ L₀ := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨x, rfl⟩ := (mem_coset_iff_exists M δ).mp ((rational_iff_mem_coset O δ).mp hQ.2.1)
  exact ⟨x, rfl, x, (diagramRemoval O _).1 Q _ hQ, rfl⟩

/-- Forward map from a rational point admitting a frame, without any
choice of the frame at which to evaluate it. -/
def diagramPoint (δ : O.diagramLocus γ₀) : L₀ :=
  ⟨levelPoint M δ.val, by
    obtain ⟨x, hx, h⟩ := M.diagram_preimage j δ.property
    rwa [← hx, levelPoint_geometric]⟩

theorem diagramPoint_conjugate_iff (δ δ' : O.diagramLocus γ₀) :
    B.IsConjugate (twistRationalMap F D.G).range δ.val δ'.val ↔
      P.R.space.IsConjugate P.M (M.diagramPoint j δ).val (M.diagramPoint j δ').val := by
  obtain ⟨x, hx, -⟩ := M.diagram_preimage j δ.property
  obtain ⟨y, hy, -⟩ := M.diagram_preimage j δ'.property
  change _ ↔ P.R.space.IsConjugate P.M (levelPoint M δ.val) (levelPoint M δ'.val)
  rw [← hx, ← hy, levelPoint_geometric, levelPoint_geometric, M.conjugate_iff]

variable (hp : D.HasPinning) (T : RegularDiagramFibre O (C.target (P.L.q j.val)))

include hp T in
theorem mem_diagram_iff (x : P.L.X) :
    C.coordinates.geometric x ∈ O.diagramLocus γ₀ ↔ P.L.incl x ∈ L₀ := by
  rw [(C.geometric diagramRemoval).mem_matchingLocus]
  exact ⟨fun ⟨Q, hQ⟩ => (diagramRemoval O _).1 Q _ hQ,
    T.joins diagramExistence diagramGeometricClass hp hp.fixedRegularDirection
      (C.target_rational _) (C.source_rational x)⟩

/-- Bijection at a regular argument, allowing both loci to be empty. -/
def diagramEquiv (hp : D.HasPinning) (T : RegularDiagramFibre O (C.target (P.L.q j.val))) :
    O.diagramLocus γ₀ ≃ L₀ :=
  Equiv.ofBijective (M.diagramPoint j) (by
    constructor
    · intro δ δ' he
      obtain ⟨x, hx, -⟩ := M.diagram_preimage j δ.property
      obtain ⟨y, hy, -⟩ := M.diagram_preimage j δ'.property
      have h : levelPoint M δ.val = levelPoint M δ'.val := congrArg Subtype.val he
      rw [← hx, ← hy, levelPoint_geometric, levelPoint_geometric] at h
      exact Subtype.ext (hx.symm.trans ((congrArg _ (P.L.injective h)).trans hy))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨_, (mem_diagram_iff (C := C) j hp T x).mpr ⟨x, hx, rfl⟩⟩,
        Subtype.ext (levelPoint_geometric M x)⟩)

include M hp T in
theorem diagram_empty_iff : O.diagramLocus γ₀ = ∅ ↔ L₀ = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    ← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact not_congr (M.diagramEquiv j hp T).nonempty_congr

include M in
/-- The given representatives label all rational diagram classes once
the ambient row contains the matching locus. -/
theorem diagram_representatives (h : L₀ ⊆ P.locus j) :
    MatchingRepresentatives B (twistRationalMap F D.G).range (O.diagramLocus γ₀)
      (fun k => C.coordinates.geometric (P.L.p (P.index j k))) where
  mem k := by
    obtain ⟨-, -, i, hi, -⟩ := (P.diagrams j).2 k
    exact C.frame i _ _ hi
  covers δ hδ := by
    obtain ⟨x, rfl, hx⟩ := M.diagram_preimage j hδ
    obtain ⟨k, hk⟩ := (P.sums j).reps.covers _ (h hx)
    rw [((P.diagrams j).2 k).1] at hk
    exact ⟨k, (M.conjugate_iff _ _).mpr hk⟩
  separates k l he := by
    apply (P.sums j).reps.separates
    rw [((P.diagrams j).2 k).1, ((P.diagrams j).2 l).1]
    exact (M.conjugate_iff _ _).mp he

end Langlands.Endoscopy.Weighted.DiagramLeviModel
