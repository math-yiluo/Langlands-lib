import Langlands.Endoscopy.Weighted.DiagramMatchingRow
import Langlands.Endoscopy.Weighted.TransportedTwistProof
import Langlands.Endoscopy.Weighted.DiagramLeviRealizationProof
import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof

/-! # Rational diagram coordinates for a regular matching row: the proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison
open Langlands.Endoscopy.Weighted.Unramified
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup

universe a b d e m v

namespace DiagramMatchingRow

/-- Continuous homomorphisms preserve topological unipotence. -/
theorem isTopUnipotent_map {G K : Type*} [Group G] [Group K] [TopologicalSpace G]
    [TopologicalSpace K] (f : G →* K) (hf : Continuous f) {p : ℕ} {u : G}
    (hu : IsTopUnipotent p u) : IsTopUnipotent p (f u) := by
  unfold IsTopUnipotent at hu ⊢
  have h := (hf.tendsto 1).comp hu
  rw [map_one] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, map_pow]

/-- Conjugation in the twisted space preserves finite order of the
semidirect coordinate at any base point. -/
theorem isOfFinOrder_coordinate_conj {G : Type*} [Group G] {X : Type*} (B : TwistedSpace G X)
    (o : X) (g : G) {x : X} (h : IsOfFinOrder (diagramTwistedCoordinate B o x)) :
    IsOfFinOrder (diagramTwistedCoordinate B o (B.conj g x)) := by
  have hc := diagramCoordinate_chart B o
  rw [TwistedSpace.conj, hc.right, hc.left]
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  have hk := conj_pow (a := (SemidirectProduct.inl g)⁻¹)
    (b := diagramTwistedCoordinate B o x) (i := n)
  rw [inv_inv] at hk
  rw [map_inv, hk, hpow, mul_one, inv_mul_cancel]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : InducedRegular.{a,b,d,0,e,0} F}

/-- The diagram predicate of the coefficient row is invariant under
rational Levi conjugation of the source point. -/
theorem diagram_conj_iff (j : P.L.rows.regular) (a : P.M) (x : P.L.X) :
    (∃ k, P.L.U.diagram k (P.L.q j.val) (P.L.P.conj a x)) ↔
      ∃ k, P.L.U.diagram k (P.L.q j.val) x := by
  rw [← P.L.U.value_ne_zero_iff, ← P.L.U.value_ne_zero_iff, P.L.U.conjugate]
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (Units.ne_zero _) h⟩

variable [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}

/-- The row locus is the image of the diagram locus at the target
point, for any chart of the twisted Levi which agrees with the inclusion
and inverts the geometric coordinates on rational points. -/
theorem locus_eq (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O) (M : DiagramLeviModel C)
    {j : P.L.rows.regular} (row : DiagramRowModel C M j) (point : X → P.R.X)
    (hpt : ∀ x, point (C.coordinates.geometric x) = P.L.incl x)
    (hpre : ∀ δ, Z.Rational ((B.chart O.δ).symm δ) → ∃ x, C.coordinates.geometric x = δ) :
    P.locus j = point '' O.diagramLocus (C.target (P.L.q j.val)) := by
  ext δ
  constructor
  · intro hδ
    obtain ⟨k, g, hg, hk⟩ := (P.sums j).reps.covers δ hδ
    obtain ⟨hδk, -, l, hl, -⟩ := (P.diagrams j).2 k
    obtain ⟨l', hl'⟩ := (diagram_conj_iff j ⟨g, hg⟩ _).mpr ⟨l, hl⟩
    obtain ⟨T, hT⟩ := C.frame l' _ _ hl'
    refine ⟨_, ⟨T, hT⟩, ?_⟩
    rw [hpt, P.L.conj, ← hδk]
    exact hk
  · rintro ⟨_, ⟨T, hT⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hpre _ hT.2.1
    obtain ⟨k, hk⟩ := row.converse x T hT
    obtain ⟨i, a, rfl⟩ := row.indexed x k hk
    obtain ⟨k', hk'⟩ := (diagram_conj_iff j a _).mp ⟨k, hk⟩
    rw [hpt, P.L.conj]
    exact row.closed _ ((P.diagrams j).1 i k' hk') a.val a.property

/-- Every summand of the row has a rational representative in the chart,
whose geometric torus part gives the connected subgroup of the summand. -/
theorem connected_eq (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O) (M : DiagramLeviModel C)
    {j : P.L.rows.regular} (row : DiagramRowModel C M j) (S : Set X) (point : X → P.R.X)
    (f : rationalPoints D.G →* P.R.G) (hf : ∀ u, f u = (M.f u).val)
    (hpt : ∀ x, point (C.coordinates.geometric x) = P.L.incl x)
    (hS : ∀ x, C.coordinates.geometric x ∈ S) (k : P.Rep j) :
    ∃ δ ∈ S, ∃ W, point δ = (P.sums j).δ k ∧ IsGeometricTorusPart B δ W ∧
      (P.sums j).connected k = (W.comap (twistRationalMap F D.G)).map f := by
  obtain ⟨hδk, hconn, l, hl, -⟩ := (P.diagrams j).2 k
  obtain ⟨W, hW, hN⟩ := row.neutral _ l hl
  refine ⟨C.coordinates.geometric (P.L.p (P.index j k)), hS _, W, ?_, hW, ?_⟩
  · rw [hpt, hδk]
  · rw [hconn, hN, Subgroup.map_map]
    congr 1
    ext u
    exact (hf u).symm

/-- The realization of each transported tame point `y η y⁻¹` has order
prime to the residue characteristic. -/
theorem torsion_of (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
    {T : HyperspecialTwistData D.M B} (point : X → P.R.X)
    (hpt : ∀ x, point (C.coordinates.geometric x) = P.L.incl x)
    (hpre : ∀ δ, Z.Rational ((B.chart O.δ).symm δ) → ∃ x, C.coordinates.geometric x = δ)
    (hcoset : ∀ δ, Z.Rational ((B.chart O.δ).symm δ) ↔
      δ ∈ twistedCoset B (twistRationalMap F D.G).range T.origin)
    (htor : ∀ x, IsOfFinOrder (diagramTwistedCoordinate B O.δ (C.coordinates.geometric x)) →
      DiagramTorsion (residueChar F) (R.x (P.L.incl x)))
    (hbase : DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ T.base))
    {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hy : B.conj y⁻¹ T.base ∈ twistedCoset B (twistRationalMap F D.G).range T.origin) :
    DiagramTorsion (residueChar F) (R.x (point (B.conj y⁻¹ T.base))) := by
  obtain ⟨x, hx⟩ := hpre _ ((hcoset _).mpr hy)
  rw [← hx, hpt]
  apply htor x
  rw [hx]
  obtain ⟨n, hn, -, hpow⟩ := hbase
  exact isOfFinOrder_coordinate_conj B O.δ y⁻¹ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)

end DiagramMatchingRow

open DiagramMatchingRow

/-- The row realization, assuming the rational Levi chart and the
geometric exponential. -/
theorem diagramMatchingRow_of (realize : DiagramLeviRealizationStatement.{a,b,d,e,m,v})
    (geo : DiagramGeometricExpStatement.{0}) : DiagramMatchingRowStatement.{a,b,d,e,m,v} := by
  intro F _ _ _ _ _ D Z X K 𝕂 B O P H _ _ _ _ R C M j hbound hpos row ε u₀ Q _ _ _ _ _ _ _
    L V W U I S A r J
  obtain ⟨-, hreal⟩ := realize hbound
  obtain ⟨hbij, htor, ℓ, hf, hpt, hcoset⟩ := hreal C M Q.point.twist Q.point.origin hpos
  -- the chart inverts on rational points
  have hpre : ∀ δ, Z.Rational ((B.chart O.δ).symm δ) → ∃ x, C.coordinates.geometric x = δ := by
    intro δ hδ
    obtain ⟨x, hx⟩ := hbij.2 ⟨δ, hδ⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  refine ⟨ℓ, ⟨hf, hpt, ?_, ?_, ?_, ?_⟩⟩
  · -- the locus
    exact (locus_eq C M row ℓ.point hpt hpre).trans (congrArg (ℓ.point '' ·) J.locus)
  · -- the connected subgroups
    exact connected_eq C M row _ ℓ.point ℓ.f hf hpt
      (fun x => (hcoset _).mp (C.source_rational x))
  · -- prime-to-p order of the transported tame points
    intro y hy
    exact torsion_of C ℓ.point hpt hpre hcoset htor Q.point.torsion
      (transportedTwist F D.G D.redG D.M D.redM hbound Q.point.twist y hy).1
  · -- topological unipotence
    intro u hu
    have : Smooth D.G.X.hom := D.redG.smooth
    have hut := (((geo D.G inferInstance).2.2 D.redG hbound).2 J.E u).mp hu
    rw [hf u]
    exact isTopUnipotent_map (P.M.subtype.comp M.f.toMonoidHom)
      (continuous_subtype_val.comp M.continuous) hut

/-- Rational diagram coordinates for a regular matching row. -/
theorem diagramMatchingRow : DiagramMatchingRowStatement.{a,b,d,e,m,v} :=
  diagramMatchingRow_of diagramLeviRealization diagramGeometricExp

end Langlands.Endoscopy.Weighted
