import Langlands.AbelianScheme.Tate.PrimeAwaySplit
import Langlands.AbelianScheme.Tate.PrimeTransport
import Langlands.Algebra.PadicLatticeCommensurability

/-! # Replacing the prime component of a full Tate lattice -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

namespace Langlands.AbelianScheme.Tate

open Global

variable {S : Scheme.{u}} (A : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  (h : RationalProfiniteIntegerAdeleComparison)

section Lattice

variable (T : Over S) (L : Submodule ℤ_[p] (PrimeAdic.Rational A T p))

local notation "splitTate" =>
  GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p
local notation "awayImage" =>
  LinearMap.range (GroupScheme.Tate.toRational A.toGrp T (fun k => Nat.Coprime k p))

/-- In the full rational Tate space, replace the integral Tate image at
one prime by a given `ℤ_p`-submodule and retain the actual integral Tate
image away from the prime. -/
def primeReplacementLattice :
    letI := finiteAdeleModule A T (fun _ => True) h
    letI : Module (integralFiniteAdeles ℚ) (RationalFull A T) :=
      Module.compHom _ (integralFiniteAdeles ℚ).subtype
    Submodule (integralFiniteAdeles ℚ) (RationalFull A T) := by
  letI := finiteAdeleModule A T (fun _ => True) h
  letI : Module (integralFiniteAdeles ℚ) (RationalFull A T) :=
    Module.compHom _ (integralFiniteAdeles ℚ).subtype
  refine
    { carrier := {x | (splitTate x).1 ∈ L ∧ (splitTate x).2 ∈ awayImage}
      zero_mem' := by
        change (splitTate 0).1 ∈ L ∧ (splitTate 0).2 ∈ awayImage
        rw [_root_.map_zero]
        exact ⟨L.zero_mem, Submodule.zero_mem awayImage⟩
      add_mem' := ?_
      smul_mem' := ?_ }
  · intro x y hx hy
    change (splitTate (x + y)).1 ∈ L ∧ (splitTate (x + y)).2 ∈ awayImage
    rw [_root_.map_add]
    exact ⟨L.add_mem hx.1 hy.1, Submodule.add_mem awayImage hx.2 hy.2⟩
  · intro a x hx
    let r := (RationalProfiniteIntegerAdeleComparison.integralEquiv h).symm a
    have hr : RationalProfiniteIntegerAdeleComparison.rationalEquiv h ((1 : ℚ) ⊗ₜ[ℤ] r) =
        (a : FiniteAdeles ℚ) := by
      rw [RationalProfiniteIntegerAdeleComparison.rationalEquiv_tmul, map_one, one_mul]
      exact congrArg Subtype.val
        ((RationalProfiniteIntegerAdeleComparison.integralEquiv h).apply_symm_apply a)
    have ha := congrArg (RationalProfiniteIntegerAdeleComparison.rationalEquiv h).symm hr
    rw [AlgEquiv.symm_apply_apply] at ha
    change (splitTate (finiteAdeleAction A T (fun _ => True) h a x)).1 ∈ L ∧
      (splitTate (finiteAdeleAction A T (fun _ => True) h a x)).2 ∈ awayImage
    unfold finiteAdeleAction GroupScheme.Tate.finiteAdeleAction
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← ha,
      GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_scalarAction]
    constructor
    · rw [Global.ProfiniteIntegerRing.rationalToPadic_one_tmul]
      exact L.smul_mem (Global.ProfiniteIntegerRing.toPadic p r) hx.1
    · obtain ⟨y, hy⟩ := hx.2
      rw [← hy, GroupScheme.Tate.rationalScalarRestrictAway_tmul]
      refine ⟨Global.PrimeToProfiniteIntegerRing.restrict p r • y, ?_⟩
      change (1 : ℚ) ⊗ₜ[ℤ] (Global.PrimeToProfiniteIntegerRing.restrict p r • y) =
        TateScalarExtension.action _ _
          ((1 : ℚ) ⊗ₜ[ℤ] Global.PrimeToProfiniteIntegerRing.restrict p r) ((1 : ℚ) ⊗ₜ[ℤ] y)
      rw [TateScalarExtension.action_tmul, one_mul]

@[simp] theorem mem_primeReplacementLattice (x : RationalFull A T) :
    x ∈ primeReplacementLattice A p h T L ↔ (splitTate x).1 ∈ L ∧ (splitTate x).2 ∈ awayImage :=
  Iff.rfl

/-- A commensurability bound for the replacement at the prime gives
the same bound for the full replacement lattice. -/
theorem primeReplacementLattice_integerBounds
    (n : ℕ)
    (h₁ : ∀ x ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p, n • x ∈ L)
    (h₂ : ∀ x ∈ L, n • x ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p) :
    (∀ x : GroupScheme.Tate.Full A.toGrp T,
      n • GroupScheme.Tate.toRational A.toGrp T (fun _ => True) x ∈
        primeReplacementLattice A p h T L) ∧
    (∀ w : RationalFull A T, w ∈ primeReplacementLattice A p h T L →
      ∃ x : GroupScheme.Tate.Full A.toGrp T,
        GroupScheme.Tate.toRational A.toGrp T (fun _ => True) x = n • w) := by
  constructor
  · intro x
    rw [mem_primeReplacementLattice, map_nsmul,
      GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_toRational]
    refine ⟨h₁ _ ⟨GroupScheme.Tate.PrimeComparison.fullToPrime A.toGrp T p x, rfl⟩, ?_⟩
    exact ⟨n • GroupScheme.Tate.restrictAway A.toGrp T p x, map_nsmul _ _ _⟩
  · intro w hw
    have hw' := (mem_primeReplacementLattice A p h T L w).mp hw
    apply (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_mem_integralImage
      A.toGrp T p (n • w)).mpr
    rw [map_nsmul]
    obtain ⟨y, hy⟩ := hw'.2
    exact ⟨h₂ _ hw'.1, ⟨n • y, (map_nsmul _ _ _).trans (congrArg (n • ·) hy)⟩⟩

/-- A common power-of-`p` bound when the replacement and original prime
Tate submodules are both lattices. -/
theorem primeReplacementLattice_exists_integerBounds [Submodule.IsLattice ℚ_[p] L]
    [Submodule.IsLattice ℚ_[p] (GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p)] :
    ∃ n : ℕ, 0 < n ∧
      (∀ x : GroupScheme.Tate.Full A.toGrp T,
        n • GroupScheme.Tate.toRational A.toGrp T (fun _ => True) x ∈
          primeReplacementLattice A p h T L) ∧
      (∀ w : RationalFull A T, w ∈ primeReplacementLattice A p h T L →
        ∃ x : GroupScheme.Tate.Full A.toGrp T,
          GroupScheme.Tate.toRational A.toGrp T (fun _ => True) x = n • w) := by
  let M := GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p
  obtain ⟨k, hk, hk'⟩ := exists_padicLatticeBound p M L
  exact ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos _,
    primeReplacementLattice_integerBounds A p h T L (p ^ k) hk hk'⟩

end Lattice

section Transport

open Langlands.AlgebraicGeometry.FiniteEtale
open GroupScheme.Tate (Index)

variable {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)} {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u})
  (hu : ∀ n : Index (fun _ => True), IsUnit (n.val : Γ(S, ⊤)))
  (e : fiberFunctor s hs ≅ fiberFunctor t ht)

set_option quotPrecheck false in
local notation "awayHu" => fun n : Index (fun k => Nat.Coprime k p) =>
  hu ⟨n.val, n.property.1, trivial⟩

omit [Fact p.Prime] in
private theorem awayIntegralImage_transport (x : RationalAway A (Over.mk s) p) :
    rationalAwayTransport htor A p awayHu e x ∈
        LinearMap.range (GroupScheme.Tate.toRational A.toGrp (Over.mk t) (fun k => Nat.Coprime k p)) ↔
      x ∈ LinearMap.range (GroupScheme.Tate.toRational A.toGrp (Over.mk s) (fun k => Nat.Coprime k p)) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨integralTransport htor A (fun k => Nat.Coprime k p) awayHu e.symm y, ?_⟩
    rw [toRational_transport, hy, ← rationalTransport_symm, LinearEquiv.symm_apply_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨integralTransport htor A (fun k => Nat.Coprime k p) awayHu e y,
      toRational_transport htor A (fun k => Nat.Coprime k p) awayHu e y⟩

/-- A path identifying the prime replacement lattices identifies the
full replacement lattices under rational Tate transport. -/
theorem primeReplacementLattice_transport_iff
    (L : Submodule ℤ_[p] (PrimeAdic.Rational A (Over.mk s) p))
    (L' : Submodule ℤ_[p] (PrimeAdic.Rational A (Over.mk t) p))
    (he : ∀ x : PrimeAdic.Rational A (Over.mk s) p,
      PrimeAdic.rationalTransport htor A p
          (fun n => hu (TateTwist.Divisibility.primePowerIndex (fun _ => True) p (fun _ => trivial) n))
          e x ∈ L' ↔ x ∈ L)
    (x : RationalFull A (Over.mk s)) :
    rationalFullTransport htor A hu e x ∈ primeReplacementLattice A p h (Over.mk t) L' ↔
      x ∈ primeReplacementLattice A p h (Over.mk s) L := by
  rw [mem_primeReplacementLattice, mem_primeReplacementLattice]
  simp only [GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_fst,
    GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_snd]
  change PrimeComparison.rationalFullToPrime A (Over.mk t) p
      (rationalFullTransport htor A hu e x) ∈ L' ∧ _ ↔ _
  rw [PrimeComparison.rationalFullToPrime_transport, rationalRestrictAway_transport,
    he, awayIntegralImage_transport]

end Transport

end Langlands.AbelianScheme.Tate
