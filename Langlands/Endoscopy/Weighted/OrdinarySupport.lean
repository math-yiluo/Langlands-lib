import Langlands.Endoscopy.Weighted.OrdinaryUnitCells
import Langlands.Endoscopy.Weighted.OrdinaryUnitLevel
import Langlands.Endoscopy.Weighted.ExceptionalOrbitPlaces
import Langlands.Endoscopy.Weighted.OrdinaryOrbitMass

/-! # A single finite set of ordinary places for every twist -/

noncomputable section
universe u v w a b c r
open CategoryTheory AlgebraicGeometry Filter
open Langlands.GroupScheme Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj ValuativeRel Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted.OrdinaryPlace
open LangSubgroup LangSubgroup.IndexedOrbits GroupoidCardinality Ngo.Nonstandard
open BaseChange.Unitary Nonstandard LocalField
open scoped RationalLie

section Local
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : OrdinaryPlace.{u,v,w,a,b,c} F)

/-- The identity in every branch passes the test of an integral base vector. -/
theorem identity_test (m : ℕ) (hx : P.U.ambientBaseVector P.b ∈ RationalLie.lattice P.C.B) :
    (P.orbits.cycle m).orbits.test (QuotientGroup.mk 1) := by
  let R := P.U.completedTransport P.b P.chart.ambient P.chart.ambient_represents
  intro i
  change (R.chart P.Fr P.geometric).test (QuotientGroup.mk 1)
  rw [LangSubgroup.RationalChart.test_mk, inv_one, one_smul]
  exact (CompletedLie.extend_lattice_iff (CompletedField F) P.C.B _).mpr hx

end Local

variable {V : Type u} {F : V → Type u} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)]
  (P : ∀ i, OrdinaryPlace.{u,v,w,a,b,c} (F i)) (n : V → ℕ)

/-- A common exceptional set for restriction of the orbit list and comparison
of the rational compact levels. -/
structure Support where
  exceptional : ExceptionalSet (cyclic P n)
  bound : ∀ i ∉ exceptional.places, (P i).compact ≤ (P i).level

namespace Support

def ofCofinite (hs : ∀ᶠ i in cofinite, Nat.card (P i).cell = 1)
    (hx : ∀ᶠ i in cofinite, (P i).U.ambientBaseVector (P i).b ∈ RationalLie.lattice (P i).C.B)
    (hk : ∀ᶠ i in cofinite, (P i).compact ≤ (P i).level) : Support P n := by
  let Z := ExceptionalSet.ofCofinite (cyclic P n)
    (hs.mono fun _ hi => (Nat.card_eq_one_iff_unique.mp hi).1)
    (hx.mono fun i hi => (P i).identity_test (n i) hi)
  let W := (eventually_cofinite.mp hk).toFinset
  refine ⟨Z.enlarge (Z.places ∪ W) Finset.subset_union_left, fun i hi => ?_⟩
  by_contra h
  exact hi (Finset.mem_union_right _ ((eventually_cofinite.mp hk).mem_toFinset.mpr h))

/-- Unit roots, integral parameter and integral base vector off finite sets
supply support independent of the twist and the degree cut. -/
def ofUnits (p : ℕ) [Fact p.Prime] [∀ i, CharP (F i) p]
    (hw : ∀ i, ¬ p ∣ Nat.card (P i).D.datum.weylGroup) (h : ∀ i, (P i).U.Normalized)
    (he : ∀ i, InvariantFrame (P i).ρ (P i).e) (hl : ∀ i, IsLevi (P i).D (P i).ρ (P i).S)
    (hb : ∀ᶠ i in cofinite, (P i).b.Integral)
    (hu : ∀ᶠ i in cofinite, ∀ j, algebraicExtensionAddValuation (F i) (SeparableClosure (F i))
      ((P i).X ((P i).D.datum.root j)) = 0)
    (hx : ∀ᶠ i in cofinite, (P i).U.ambientBaseVector (P i).b ∈ RationalLie.lattice (P i).C.B) :
    Support P n :=
  ofCofinite P n ((hb.and hu).mono fun i hi =>
    ((P i).card_one p (hw i) (h i) (he i) (hl i) hi.1 hi.2).2) hx
    (cofinite_level P p hw (fun i => (h i).integral)
      (fun i => (PairedChamber.levi_closed (hl i)).reflect)
      ((hb.and hu).mono fun i hi => ((P i).U.mem_unitBaseLocus_iff (P i).chart.hx).mpr
        ⟨hi.1, fun j _ => hi.2 j⟩) hx)

variable {P n} (Z : Support P n)

abbrev places := Z.exceptional.places

def enlarge (W : Finset V) (hle : Z.places ⊆ W) : Support P n where
  exceptional := Z.exceptional.enlarge W hle
  bound i hi := Z.bound i (mt (@hle i) hi)

variable (hs : ∀ i, (P i).U.Standard)
  (A : FrobeniusCentralizer (family (cyclic P n)).center) (j : (family (cyclic P n)).center)

include hs in
theorem levels : OrbitFamily.DegreeCut.Levels (family (cyclic P n)) A j (cycleLevel P n) Z.places where
  le _ i := level_le P n hs i _
  outside c i hi := (level_fixed P n i (Z.bound i hi)).trans
    ((family (cyclic P n)).fixed_le_level i _ (Z.exceptional.outside i hi (c.val.val i)).2)
  index _ i _ := index_ne_zero P n hs i _

include Z in
theorem finite : Finite ((family (cyclic P n)).Index A j) := by
  let : ∀ i : Z.places, Finite (P i.val).cell := fun i => (P i.val).finite_cell
  let := Finite.of_equiv _ Z.exceptional.restrict.symm
  exact Finite.of_injective (fun c : (family (cyclic P n)).Index A j => c.val) Subtype.val_injective

end Support

/-- Matching the adelic Frobenius suffices to identify its boundary kernel. -/
theorem boundary_kernel (A : FrobeniusCentralizer (family (cyclic P n)).center)
    (ha : A.frob = IndexedOrbits.frobenius (cyclic P n)) : A.boundary.ker = fixed P n := by
  apply Subgroup.ext
  intro x
  change x / A.frob x = 1 ↔ x / IndexedOrbits.frobenius (cyclic P n) x = 1
  rw [ha]

namespace Support
variable {P n} (Z : Support P n) (hs : ∀ i, (P i).U.Standard)
  (A : FrobeniusCentralizer (family (cyclic P n)).center)
  (ha : A.frob = IndexedOrbits.frobenius (cyclic P n))
  {Λ : Type r} (D : (family (cyclic P n)).DegreeCut A Λ)
  (j : (family (cyclic P n)).center) (hp : Function.Bijective A.principalFrob)
  (hj : j ∈ A.zeroDegree) [hker : Finite A.coinvariantMap.ker]
  [hD : Finite (D.truncation j).Index]
local notation "E₀" => presentation P n A (boundary_kernel P n A ha)

/-- The ordinary mass formula at the specified support, common to all twists. -/
theorem mass (hk : compactAdeles P ≤ (E₀).degreeZero)
    (hc : ((E₀).principal ⊔ compactAdeles P).relIndex (E₀).degreeZero ≠ 0)
    (hu : Nat.card ↥((E₀).principal ⊓ compactAdeles P) ≠ 0) :
    Finite (D.LabelledHits j Z.places (fun i => (P i).labels (hs i))) ∧
    ∃ hf : IsFinite (Endofunctor.IsoAlgebra (D.twist j hp (coset_bijective P n) hj).functor),
      stableCard hf = ((E₀).rationalQuotient (compactAdeles P) hk hc hu).factor *
        Nat.card (D.LabelledHits j Z.places (fun i => (P i).labels (hs i))) :=
  @OrbitFamily.DegreeCut.rational_mass V _ _ _ _ _ _ _ A Λ D j (cycleLevel P n) Z.places
    (Z.levels hs A j) (fun i => (P i).labels (hs i)) (label P n hs) hker hD hp
    (coset_bijective P n) hj (adeles P) _ E₀ (compactAdeles P) hk hc hu (compact_image P n)

end Support
end Langlands.Endoscopy.Weighted.OrdinaryPlace
