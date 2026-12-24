import Langlands.Endoscopy.SimultaneousTransfer.StableNeighborhood
import Langlands.Endoscopy.SimultaneousTransfer.ReversePatches
import Langlands.Endoscopy.SimultaneousTransfer.RowOrbits
import Langlands.Endoscopy.SimultaneousTransfer.RowVariation

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart

open Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)

/-- Interpolation data and a covering of just one fiber by lifts of regular rows. -/
structure RegularFiber (a : T) where
  block : Z.RegularBlock
  domain : Set (rationalPoints Z.X.G)
  isOpen : IsOpen domain
  inside : ∀ i : ↥(Z.representatives block.base).reps, i.val.val ∈ domain
  avoids : ∀ p (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
    (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ∉ domain
  cover : ∀ e z, C.target e z = a → ∃ p : (Z.main e).N.rows (Z.upper e).E,
    (Z.upper e).E.project p.val.val = z ∧
      ∃ j : ↥block.chosen, Z.rowOrbit j.val = Z.rowOrbit ⟨e, p⟩

/-- The parameter closure to exclude for support away from proper Levi orbits. -/
def properClosure : Set T :=
  closure {t | ∃ r, ∃ q : (Z.sourceLevi r).L.regular,
    C.source ((Z.sourceLevi r).L.ambient q).val = t}

/-- Derive a regular fiber from variation at a single source point, avoiding
proper parameters, and an upper bound on the number of target orbits. -/
theorem regularFiber_of_count (R : RowLaws.{u}) (compat : Z.Compatible) (top : Z.TopExists)
    (p : Regular Z.X.α) (variation : Z.FullVariation p)
    (avoid : C.source p.val ∉ C.properClosure)
    (lifts : ∀ e z, C.target e z = C.source p.val →
      ∃ q : (Z.main e).N.rows (Z.upper e).E, (Z.upper e).E.project q.val.val = z)
    (count : (C.rowOrbits (C.source p.val)).encard ≤ ↑(Nat.card (Z.X.D.model p).ClassKernel)) :
    Nonempty (C.RegularFiber (C.source p.val)) := by
  obtain ⟨A, hp⟩ := variation.characters
  let B := A.block
  have hb : p.val ∈ Z.fiber B.base := hp
  have card : Nat.card (Z.X.D.model p).ClassKernel = (Z.representatives B.base).reps.card := by
    rw [← Nat.card_congr ((Z.representatives B.base).classEquiv (Z.X.D.model p) hb)]
    simp
  rw [card] at count
  have all := (C.rowOrbits_eq_iff R compat top B hb).mpr count
  refine ⟨⟨B, C.source ⁻¹' C.properClosureᶜ,
    isClosed_closure.isOpen_compl.preimage C.continuous, ?_, ?_, ?_⟩⟩
  · intro i
    have hi := (C.matching B.base.1 B.base.2 i.val ((Z.representatives B.base).classes.mem i)).1
    change C.source i.val.val ∉ C.properClosure
    rw [hi, ← (C.matching B.base.1 B.base.2 p hb).1]
    exact avoid
  · intro r q g h
    apply h
    exact subset_closure ⟨r, q, (C.invariant g _).symm⟩
  · intro e z hz
    obtain ⟨q, hq⟩ := lifts e z hz
    have hm : Z.rowOrbit ⟨e, q⟩ ∈ C.rowOrbits (C.source p.val) :=
      ⟨⟨e, q⟩, (congrArg (C.target e) hq).trans hz, rfl⟩
    rw [← all] at hm
    obtain ⟨j, hj, he⟩ := hm
    exact ⟨q, hq, ⟨j, hj⟩, he⟩

namespace RegularFiber
variable {C} {a : T} (S : C.RegularFiber a) (laws : DescentLaws.{u})

/-- Use the source part of a regular region alone. -/
def region : RegularRegion C laws where
  domain := S.domain
  regular := S.domain
  inside := Set.Subset.rfl
  isOpen := S.isOpen
  avoids := S.avoids
  parameters := ∅
  sections _ h := False.elim h

theorem agree [T2Space T] (x y : (Z.diagram laws).Elliptic) (hx : Z.topFixed laws x)
    (hy : Z.topFixed laws y)
    (matchAt : ∀ j : ↥S.block.chosen, (Z.diagram laws).regularEval (Z.rows laws) j.val x =
      (Z.diagram laws).regularEval (Z.rows laws) j.val y) :
    ∀ᶠ t in 𝓝 a, ∀ k : Z.RowIndex, C.value laws k = t →
      (Z.diagram laws).regularEval (Z.rows laws) k x =
        (Z.diagram laws).regularEval (Z.rows laws) k y := by
  have near (e : Z.Ell) : ∀ᶠ t in 𝓝 a, ∀ p : Regular (Z.upper e).φ,
      C.target e ((Z.upper e).E.project p.val) = t →
        (Z.upper e).tests.eval p (x e - y e) = 0 := by
    apply (Z.upper e).zero_near (x e - y e) (C.parameters e).target a
    intro z hz
    obtain ⟨p, hp, j, hj⟩ := S.cover e z hz
    refine ⟨p.val, hp, ?_⟩
    exact (map_sub ((Z.upper e).tests.eval p.val) (x e) (y e)).trans
      (sub_eq_zero.mpr (Z.orbit_agree laws hj x y hx hy (matchAt j)))
  filter_upwards [eventually_all.mpr near] with t ht
  rintro ⟨e, p⟩ hp
  exact sub_eq_zero.mp ((map_sub ((Z.upper e).tests.eval p.val) (x e) (y e)).symm.trans
    (ht e p.val hp))

include S in
theorem match_near [T2Space T] (R : RowLaws.{u}) (compat : Z.Compatible) (top : Z.TopExists)
    (y : (Z.diagram R.toDescentLaws).Elliptic) (hy : y ∈ (Z.diagram R.toDescentLaws).cuspidalTarget) :
    ∃ x ∈ (Z.diagram R.toDescentLaws).cuspidal, ∀ᶠ t in 𝓝 a,
      ∀ k : Z.RowIndex, C.value R.toDescentLaws k = t →
        (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) k
          (Z.transfer R.toDescentLaws top x) =
        (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) k y := by
  let D := Z.diagram R.toDescentLaws
  let m := Z.rows R.toDescentLaws
  have I : RegularLaws.{u} := ⟨matchingSum, semisimpleOrbitProper, orbitalInterpolation⟩
  obtain ⟨f, hf, val⟩ := S.block.prescribe I S.domain S.isOpen S.inside
    (fun j => D.regularEval m j.val y)
  let P := S.region R.toDescentLaws
  refine ⟨Z.X.tests.classOf f, P.cusp (P.of_regular f hf), S.agree _ _ y
    (Z.transfer_fixed R compat top _) (fun e => (hy e (Set.mem_univ _)).2) ?_⟩
  exact fun j => (Z.transfers R.toDescentLaws top j.val.1 f j.val.2).trans (val j)

end RegularFiber

variable (R : RowLaws.{u}) (top : Z.TopExists)

/-- At a possible limit of contributing rows use a calculation on one regular
fiber or a descent calculation for a neighborhood of a singular fiber. -/
def FiberPatches : Prop :=
  ∀ a : C.locus, a.val ∈ C.essentialClosure →
    Nonempty (C.RegularFiber a.val) ∨
      ∃ P : RegularRegion C R.toDescentLaws,
        ∃ L : OrbitalDescent (R := R) P top, Nonempty (L.Rows a)

variable [T2Space T] [ZeroDimensionalSpace T]

theorem FiberPatches.germs {C : Z.ClassChart T} {R : RowLaws.{u}} {top : Z.TopExists}
    (h : C.FiberPatches R top) (compat : Z.Compatible) : C.Germs R.toDescentLaws := by
  intro y hy a
  by_cases ha : a.val ∈ C.essentialClosure
  · have sol : ∃ x ∈ (Z.diagram R.toDescentLaws).cuspidal, ∀ᶠ t in 𝓝 a.val, t ∈ C.locus →
        ∀ j, C.value R.toDescentLaws j = t →
          (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) j
            (Z.transfer R.toDescentLaws top x) =
          (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) j y := by
      rcases h a ha with hs | ⟨P, L, ⟨U⟩⟩
      · obtain ⟨S⟩ := hs
        obtain ⟨x, hx, he⟩ := S.match_near R compat top y hy
        exact ⟨x, hx, he.mono fun _ ht _ => ht⟩
      · have I : RegularLaws.{u} := ⟨matchingSum, semisimpleOrbitProper, orbitalInterpolation⟩
        obtain ⟨x, hx⟩ := (L.toFourier I compat).solve y hy
        exact ⟨x.val, (L.toFourier I compat).cusp x.property,
          (U.toCover I compat).detect y hy x hx⟩
    obtain ⟨x, hx, he⟩ := sol
    obtain ⟨V, hv, ho, hV⟩ := mem_nhds_iff.mp he
    obtain ⟨f, hf⟩ := Z.X.tests.kernel.mkQ_surjective x
    change Z.X.tests.classOf f = x at hf
    subst x
    exact ⟨V, hV, ho, f, fun p q _ => (Z.cuspidal_iff _ _).mp hx p q,
      fun j hl hj => (Z.transfers R.toDescentLaws top j.1 f j.2).symm.trans (hv hj hl j rfl)⟩
  · refine ⟨C.essentialClosureᶜ, ha, isClosed_closure.isOpen_compl, 0, fun _ _ _ => map_zero _,
      fun j _ hj => (map_zero _).trans ?_⟩
    exact (not_ne_iff.mp fun ne => hj (subset_closure
      ⟨j, Z.stableEssential_of_ne R.toDescentLaws hy _ _ ne, rfl⟩)).symm

/-- Use the fiber criterion at either level of Levi induction. -/
def ofFiberPatches [LocallyCompactSpace T] (compat : Z.Compatible) (blocks : Z.Blocks)
    (forward : ∀ e, (C.parameters e).Germs)
    (h : C.FiberPatches R (C.topExists forward)) : Z.EllipticData.{u,w,z} R where
  T := T
  chart := C
  forward := forward
  reverse := h.germs compat
  blocks := blocks

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
