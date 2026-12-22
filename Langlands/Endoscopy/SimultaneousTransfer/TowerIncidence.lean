import Langlands.Endoscopy.SimultaneousTransfer.TowerDegree
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.GroupScheme.Rational.PointContainmentFromDensity

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace LeviCoordinates
variable {G M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  {α : G ≅ G} {β : M ≅ M} {δ : N ≅ N}
  (L : LeviCoordinates α β) (W : LeviCoordinates α δ)

/-- Properness of the ordinary Levi inside the ambient group scheme. -/
def IsProper : Prop := SubgroupFunctor.range (L.levi ≫ L.incl) ≠ ⊤

/-- Conjugacy of twisted charts as sets of rational points. -/
def Conjugate : Prop := ∃ g, L.mapsInto W g ∧ W.mapsInto L g⁻¹

omit [CharZero F] in
theorem not_surjective_of_proper (h : L.IsProper) : ¬ Function.Surjective L.chart.j := by
  intro hs
  have : Smooth G.X.hom := L.reductive.smooth
  have : ConnectedSpace G.X.left := L.reductive.connectedSpace
  have le : SubgroupFunctor.range (𝟙 G) ≤ SubgroupFunctor.range (L.levi ≫ L.incl) := by
    apply SubgroupFunctor.range_le_of_localField_points L.leviClosed
    intro x _
    obtain ⟨y, hy⟩ := hs (x * L.z)
    rw [L.origin, mul_left_inj, L.points, rationalPoints.map_apply] at hy
    exact SubgroupFunctor.mem_range.mpr ⟨y, hy⟩
  apply h
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ⟨fun _ => trivial, fun _ => ?_⟩
  exact le T (SubgroupFunctor.mem_range.mpr ⟨x, by rw [Grp.id_hom_hom, Category.comp_id]⟩)

variable {L W} [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem Conjugate.degree (h : L.Conjugate W) : W.fixedDegree = L.fixedDegree := by
  obtain ⟨g, hg, hi⟩ := h
  exact le_antisymm (L.fixedDegree_antitone W g hg) (W.fixedDegree_antitone L g⁻¹ hi)

theorem Nested.degree_lt {D : LeviCoordinates α δ} {B : LeviCoordinates β δ}
    (h : L.Nested B D) (hp : B.IsProper) : L.fixedDegree < D.fixedDegree := by
  apply D.fixedDegree_lt L 1
  · intro x
    rw [ParabolicChart.conj_one]
    exact ⟨_, (h.point x).symm⟩
  · intro hrev
    apply B.not_surjective_of_proper hp
    intro x
    obtain ⟨y, hy⟩ := hrev x
    rw [h.point, inv_one, ParabolicChart.conj_one] at hy
    exact ⟨y, L.j_injective hy⟩

theorem Conjugate.regular [LocallyOfFiniteType N.X.hom] (h : L.Conjugate W)
    (ss : LeviSemisimpleDescentStatement.{u}) (q : L.regular) :
    ∃ (s : W.regular) (g : rationalPoints G),
      (rationalTwist α).conj g (W.ambient s).val = (L.ambient q).val := by
  obtain ⟨g, hg, _⟩ := h
  obtain ⟨y, hy⟩ := hg q.val.val
  have hr : Nonempty (RegularModel α (W.chart.j y)) := by
    rw [hy]
    obtain ⟨R⟩ := q.property
    exact ⟨R.transport (G.innerIso g) (adjointAt_conj _ _ _)⟩
  have hs := W.regular_of_ambient y (ss _ _ _ _ W y hr) hr
  refine ⟨⟨⟨y, hs⟩, hr⟩, g⁻¹, ?_⟩
  change (rationalTwist α).conj g⁻¹ (W.chart.j y) = L.chart.j q.val.val
  rw [hy, ParabolicChart.conj_inv_conj]

end LeviCoordinates

/-- A direct auxiliary chart meets any occurrence to which it is rationally
conjugate, at every point of its common regular locus. -/
theorem TargetLevi.not_avoids_of_conjugate {Y V U : StableSpace F}
    (W : TargetLevi Y V) (D : AuxiliaryLevi Y.E U.E)
    (ss : LeviSemisimpleDescentStatement.{u}) (h : D.up.Conjugate W.W.up)
    (q : D.up.regular) : ¬ W.avoids (D.up.ambient q) := by
  obtain ⟨s, g, hg⟩ := h.regular ss q
  intro hv
  apply hv s 1
  rw [map_one, one_mul, ← hg]
  apply geometricConjugate_conj
  exact ⟨1, ParabolicChart.conj_one _ _⟩

namespace LocalFamily.LeviTowers
variable {Z : LocalFamily.{u,w} F} (A : Z.LeviTowers)

/-- Geometric conditions on the source list and its further Levis. -/
structure SourceCharts : Prop where
  finite : A.reps.Finite
  cover : ∀ r, ∃ p ∈ A.reps, (Z.sourceLevi r).L.Conjugate (Z.sourceLevi p).L
  distinct : ∀ p ∈ A.reps, A.DistinctAt p
  complete : ∀ p ∈ A.reps, A.CompleteAt p
  proper : ∀ p ∈ A.reps, ∀ k, (A.embedding p k).L.IsProper
  nested : ∀ p ∈ A.reps, ∀ k, ∃ D : LeviCoordinates Z.X.α (A.source p k).α,
    (Z.sourceLevi p).L.Nested (A.embedding p k).L D ∧
    ∃ r, D.Conjugate (Z.sourceLevi r).L

variable {A} (C : A.SourceCharts) (ss : LeviSemisimpleDescentStatement.{u})
  (coh : Z.X.D.Coherent)
include C ss

theorem SourceCharts.incidence : (A.withDegree.withWeyl coh).SourceIncidence where
  finite := C.finite
  coherent := coh
  cover r q := by
    obtain ⟨p, hp, h⟩ := C.cover r
    exact ⟨p, hp, h.degree, h.regular ss q⟩
  successive p hp k := by
    obtain ⟨D, hd, r, hr⟩ := C.nested p hp k
    refine ⟨D, hd, fun q => ⟨r, ?_, hr.regular ss q⟩⟩
    exact lt_of_lt_of_eq (hd.degree_lt (C.proper p hp k)) hr.degree.symm
  action p _ := A.withDegree.normalizes_withWeyl p coh

theorem SourceCharts.separation (p : Z.Proper) (hp : p ∈ A.reps) :
    A.withDegree.Separated p :=
  A.separated_withDegree p ss (C.complete p hp) (C.distinct p hp)

omit C ss
variable (A)

/-- Each composite auxiliary chart occurs up to conjugacy, either at an
irrelevant restriction or at one labelled by a strictly smaller source. -/
def TargetCharts : Prop :=
  ∀ e r p, Z.label (Z.pair e r) = some p → ∀ k,
    ∃ D : AuxiliaryLevi (Z.upper e).E (A.target (Z.pair e r) k).E,
      (Z.targetLevi e r).W.up.Nested (A.stable (Z.pair e r) k).W.up D.up ∧
      ((∃ i, D.up.Conjugate (Z.other e i).W.up) ∨
        ∃ i t, Z.label (Z.pair e i) = some t ∧ D.up.Conjugate (Z.targetLevi e i).W.up ∧
          ∃ g, (Z.sourceLevi t).L.mapsInto (Z.sourceLevi p).L g ∧
            ¬ (Z.sourceLevi p).L.mapsInto (Z.sourceLevi t).L g⁻¹)

variable {A}

theorem TargetCharts.incidence (h : A.TargetCharts) (ss : LeviSemisimpleDescentStatement.{u})
    (coh : Z.X.D.Coherent) (d : DescentLaws.{u}) :
    (A.withDegree.withWeyl coh).TargetIncidence d := by
  intro e r p hp k
  obtain ⟨D, hn, hm⟩ := h e r p hp k
  refine ⟨D, hn, ?_⟩
  intro q hv
  rcases hm with ⟨i, hi⟩ | ⟨i, t, ht, hi, g, hg, hs⟩
  · exact (Z.other e i).not_avoids_of_conjugate D ss hi q (hv.1 i)
  · exact (Z.targetLevi e i).not_avoids_of_conjugate D ss hi q
      (hv.2 i t ht ((Z.sourceLevi t).L.fixedDegree_lt _ g hg hs))

end LocalFamily.LeviTowers
end Langlands.Endoscopy.SimultaneousTransfer
