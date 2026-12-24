import Langlands.Endoscopy.SimultaneousTransfer.FiniteChanges
import Langlands.Endoscopy.SimultaneousTransfer.PermutationTorus
import Langlands.Endoscopy.SimultaneousTransfer.FixedFactors
import Langlands.Endoscopy.SimultaneousTransfer.NormParameters

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LocalDuality Weighted
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-- A power witnessing finite outer order may first be taken over the base. -/
theorem FiniteGeometricOuterOrder.inner_power {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
    (h : FiniteGeometricOuterOrder α) :
    ∃ n : ℕ, 0 < n ∧ GeometricallyInner ((fun e : G ≅ G => e ≪≫ α)^[n] (Iso.refl _)) := by
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  obtain ⟨n, hn, t, ht⟩ := h
  refine ⟨n, hn, t, Eq.trans ?_ ht⟩
  change b.mapIso ((fun e : G ≅ G => e ≪≫ α)^[n] (Iso.refl _)) =
    (fun e : b.obj G ≅ b.obj G => e ≪≫ b.mapIso α)^[n] (Iso.refl _)
  clear ht hn t
  induction n with
  | zero => exact Iso.ext (b.map_id _)
  | succ n ih => rw [Function.iterate_succ_apply', Functor.mapIso_trans, ih,
      Function.iterate_succ_apply']

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "K" => AlgebraicClosure F

namespace RegularModel.EnclosingTorus
variable {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
  {p : rationalPoints G} {m : RegularModel α p} (E : m.EnclosingTorus)

/-- Trivial cohomology of the enclosing torus and injectivity from the full centralizer. -/
def TrivialTests : Prop :=
  Subsingleton (TorusH1 F K E.T) ∧ Function.Injective (torusH1Map F K E.j)

theorem trivialTests_of_inner (hG : IsConnectedReductive G) (hi : GeometricallyInner α)
    (ht : IsPermutationSummand (torusAction F K E.T)) : E.TrivialTests :=
  ⟨torusH1_subsingleton E.T E.maximal.1 ht.torsionFree, E.injective_of_inner hG hi⟩

theorem trivialTests_of_factors (R : E.Restriction) (hr : R.PreservesFactors)
    (ht : IsPermutationSummand (torusAction F K E.T)) : E.TrivialTests :=
  ⟨torusH1_subsingleton E.T E.maximal.1 ht.torsionFree, hr.injective⟩

theorem trivialTests_of_split (R : E.Restriction) {I : Type u} [Finite I]
    (e : E.T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I)
    (h : ∀ i, ∃ k, R.f ≫ e.hom ≫ splitTorus.proj _ I i = e.hom ≫ splitTorus.proj _ I k) :
    E.TrivialTests :=
  E.trivialTests_of_factors R (R.preservesFactors_of_split e h)
    (permutationSummand_split E.T ⟨I, inferInstance, ⟨CartanConjugacyDensity.groupIso e⟩⟩)

end RegularModel.EnclosingTorus

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F} {p : Regular Z.X.α}

/-- A rational regular lift at some elliptic datum whose projection matches the source. -/
def Covered (Z : LocalFamily.{u,w} F) (p : Regular Z.X.α) : Prop :=
  ∃ (e : Z.Ell) (δ : Regular (Z.Y (Z.top e)).φ),
    (Z.main e).N.Related ((Z.Y (Z.top e)).E.project δ.val) p.val

omit [CharZero F] in
theorem covered_iff : Z.Covered p ↔ Nonempty (Z.RowAt p) := by
  constructor
  · rintro ⟨e, δ, h⟩
    have hs := NormData.strong_of_related (p := p) h
    exact ⟨⟨⟨e, δ, hs⟩, hs, p.property, h⟩⟩
  · rintro ⟨r⟩
    exact ⟨r.index.1, r.index.2.val, r.mem.2.2⟩

omit [CharZero F] in
theorem covered_of_aligns (e : Z.Ell) {f : Z.X.G ⟶ (Z.Y (Z.top e)).H}
    (h : (Z.main e).N.Aligns f)
    (hr : ∀ y, (Z.Y (Z.top e)).E.project y = rationalPoints.map f p.val →
      Nonempty (RegularModel (Z.Y (Z.top e)).φ y)) : Z.Covered p := by
  obtain ⟨y, hy⟩ := (Z.Y (Z.top e)).S.action.surjective (rationalPoints.map f p.val)
  refine ⟨e, ⟨y, hr y hy⟩, ?_⟩
  change (Z.main e).N.Related ((Z.Y (Z.top e)).E.project y) p.val
  rw [hy]
  exact h.related (Z.X.D.model p).semisimple

namespace RowSet
variable {E : (Z.X.D.model p).EnclosingTorus}

theorem primeLines_empty (hi : Function.Injective (torusH1Map F K E.j)) (n : ℕ) :
    primeLines E n = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha, _⟩ := x.trans.represents
  obtain ⟨hne, l, _, _, ht⟩ := x.mem
  exact hne (ha.iff_neutral.mp (hi ((E.trivial_of_mem ha (E.powerOrbit_subset l ht)).trans
    (map_one _).symm)))

theorem changes_of_trivial (ht : E.TrivialTests) (U : Z.RowSet p) (n : ℕ) :
    U.ComponentChanges E ∧ U.LineChanges E n := by
  constructor
  · intro s hs
    rw [(dualTests_empty_iff E.T E.maximal.1).mpr ht.1] at hs
    exact False.elim hs
  · rintro ⟨i, hi⟩
    rw [primeLines_empty ht.2] at hi
    exact False.elim hi

end RowSet

theorem CycleTests.covered (h : Z.CycleTests) (hp : p ∈ Z.essential) : Z.Covered p := by
  obtain ⟨_, U, _⟩ := h p hp
  exact covered_iff.mpr ⟨U.nonempty.choose⟩

theorem cycleTests_iff_covered (ht : ∀ p ∈ Z.essential,
    ∃ E : (Z.X.D.model p).EnclosingTorus, E.TrivialTests) :
    Z.CycleTests ↔ ∀ p ∈ Z.essential, Z.Covered p := by
  refine ⟨fun h _ hp => h.covered hp, ?_⟩
  obtain ⟨n, hn, hα⟩ := Z.X.D.finiteOrder.inner_power
  intro h p hp
  obtain ⟨E, hE⟩ := ht p hp
  obtain ⟨r⟩ := covered_iff.mp (h p hp)
  let U : Z.RowSet p := ⟨{r}, Set.singleton_nonempty _⟩
  obtain ⟨hc, hl⟩ := RowSet.changes_of_trivial hE U n
  exact ⟨E, U, hc, n, hn, hα, hl⟩

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
