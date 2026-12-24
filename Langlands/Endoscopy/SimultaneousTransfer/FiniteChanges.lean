import Langlands.Endoscopy.SimultaneousTransfer.CycleDetection
import Langlands.Endoscopy.SimultaneousTransfer.ComponentLifts

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality Weighted
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {p : Regular Z.X.α}
local notation "K" => AlgebraicClosure F
local notation "m" => Z.X.D.model p
local notation "H" => TorusH1 F K (RegularModel.full (m))

namespace RowSet
variable (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus) (n : ℕ)

/-- A point of the prime test together with a torus transporter for it. -/
structure PrimeSample where
  q : Regular Z.X.α
  mem : q ∈ primePoints E n
  c : TwistedConjugacy.Cocycle (GaloisSide F) (affinePoints (m).full.toGrp (CommAlgCat.of F K))
  trans : E.Transporter q.val c

namespace PrimeSample
variable {E n} (x : PrimeSample E n)

def value : H := lcClass x.c x.trans.1

theorem order_prime : (orderOf x.value).Prime ∧ orderOf x.value ∣ n := by
  obtain ⟨a, ha, he⟩ := x.trans.represents
  obtain ⟨hne, l, hl, hd, ht⟩ := x.mem
  let y : H := a.val
  have h1 : y ≠ 1 := mt ha.iff_neutral.mp hne
  have hpow : y ^ l = 1 := ((E.mem_powerOrbit_iff ha l).mp ht).2
  have ho := (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hpow)
  have hh : x.value = y := he
  rw [hh, ho.resolve_left (mt orderOf_eq_one_iff.mp h1)]
  exact ⟨hl, hd⟩

def line : Subgroup H := Subgroup.zpowers x.value

omit [CharZero F] in
theorem detects {y : PrimeSample E n} (he : x.line = y.line) (D : DualChange (m).full)
    (h : D.P.pair (D.j.push x.c) D.z ≠ 1) : D.P.pair (D.j.push y.c) D.z ≠ 1 := by
  rw [← D.j.character_class D.P D.cycle x.c x.trans.1] at h
  rw [← D.j.character_class D.P D.cycle y.c y.trans.1]
  intro hy
  have hk : y.line ≤ D.character.ker := Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr hy)
  have hx : x.line ≤ D.character.ker := he.symm ▸ hk
  exact h (MonoidHom.mem_ker.mp (Subgroup.zpowers_le.mp hx))

end PrimeSample

/-- The finite collection of cyclic subgroups arising in the prime test. -/
def primeLines : Set (Subgroup H) := Set.range (PrimeSample.line (E := E) (n := n))

theorem primeLines_finite : (primeLines E n).Finite := by
  have := (m).finite_full
  have : Finite (Subgroup H) := Finite.of_injective (fun S : Subgroup H => (S : Set H))
    SetLike.coe_injective
  exact Set.toFinite _

/-- Choose one transporter per cyclic subgroup, independently of the rows. -/
def sample (i : ↥(primeLines E n)) : PrimeSample E n := i.property.choose

omit [CharZero F] in
theorem sample_line (i : ↥(primeLines E n)) : (sample E n i).line = i.val := i.property.choose_spec

/-- The Weil condition only at lifts of components of nontrivial prime-power order. -/
def ComponentChanges : Prop :=
  ∀ s ∈ dualTests E.T E.maximal.1, ∀ b ∈ U.rows, ∃ r ∈ U.rows, ∃ (D : DualChange E.T)
    (Q : WeilProjection E.T D.Y), Q.Adjoint E.maximal.1 D.j D.P ∧ Q.q D.z.2 = s.val ∧
      r.ChangesBy b D (torusH1Map F K E.j)

/-- One dual change per prime-order subgroup represented by a test point. -/
def LineChanges : Prop :=
  ∀ i : ↥(primeLines E n), ∃ D : DualChange (m).full,
    D.P.pair (D.j.push (sample E n i).c) D.z ≠ 1 ∧
    ∀ b ∈ U.rows, ∃ r ∈ U.rows, r.ChangesBy b D (MonoidHom.id _)

variable {U E n}

theorem WeilChanges.component (h : U.WeilChanges E) : U.ComponentChanges E := fun s _ => h s

theorem ComponentChanges.shifts (h : U.ComponentChanges E) : U.TorusShifts E := by
  apply U.torusShifts_of_tests E
  intro s hs b hb
  obtain ⟨r, hr, D, Q, ha, hq, hc⟩ := h s hs b hb
  have he : Q.point E.maximal.1 D.cycle = s := Subtype.ext hq
  have hd : D.character = descendedTate F K E.T E.maximal.1 s :=
    (Q.character E.maximal.1 D.j D.P D.cycle ha).trans (congrArg _ he)
  exact ⟨r, hr, hd ▸ hc.byCharacter⟩

theorem PrimeChanges.lines (h : U.PrimeChanges E n) : U.LineChanges E n := by
  intro i
  let x := sample E n i
  obtain ⟨c, D, hc, hd, ht⟩ := h x.q x.mem
  exact ⟨D, (hc.pair_eq x.trans D) ▸ hd, ht⟩

theorem LineChanges.prime (h : U.LineChanges E n) : U.PrimeChanges E n := by
  intro q hq
  obtain ⟨l, _, _, ht⟩ := hq.2
  obtain ⟨c, hc⟩ := RegularModel.EnclosingTorus.exists_transporter (E.powerOrbit_subset l ht)
  let y : PrimeSample E n := ⟨q, hq, c, hc⟩
  let i : ↥(primeLines E n) := ⟨y.line, y, rfl⟩
  obtain ⟨D, hd, hs⟩ := h i
  exact ⟨c, D, hc, (sample E n i).detects (y := y) (sample_line E n i) D hd, hs⟩

end RowSet

/-- For each essential point the changes are indexed by two finite sets
from the enclosing torus. The exponent is allowed to depend on the point. -/
def CycleTests (Z : LocalFamily.{u,w} F) : Prop :=
  ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus) (U : Z.RowSet p),
    U.ComponentChanges E ∧ ∃ n : ℕ, 0 < n ∧
      GeometricallyInner ((fun e : Z.X.G ≅ Z.X.G => e ≪≫ Z.X.α)^[n] (Iso.refl _)) ∧
        U.LineChanges E n

theorem cycleTests_of_inner (hi : GeometricallyInner Z.X.α)
    (h : ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus) (U : Z.RowSet p),
      U.ComponentChanges E) : Z.CycleTests := by
  intro p hp
  obtain ⟨E, U, hc⟩ := h p hp
  refine ⟨E, U, hc, 1, Nat.one_pos, ?_, ?_⟩
  · change GeometricallyInner (Iso.refl _ ≪≫ Z.X.α)
    simpa using hi
  · intro i
    obtain ⟨x, _⟩ := i.property
    obtain ⟨hl, hd⟩ := x.order_prime
    exact (hl.ne_one (Nat.eq_one_of_dvd_one hd)).elim

theorem CycleTests.characters (h : Z.CycleTests) :
    ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) := by
  intro p hp
  obtain ⟨E, U, hc, n, _, hn, hl⟩ := h p hp
  exact ((fullVariation_iff_prime E hn).mpr ⟨U, hc.shifts, hl.prime.separation⟩).characters

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
