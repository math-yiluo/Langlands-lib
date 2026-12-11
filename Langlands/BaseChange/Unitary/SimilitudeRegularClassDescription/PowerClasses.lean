import Langlands.BaseChange.Unitary.RegularUnitClasses
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.LocalField.FiniteExtension

/-! # Power classes, fixed square classes and cyclic coboundaries

Finiteness inputs for counting regular classes. For a finite reduced algebra `A` over a
characteristic-zero nonarchimedean local field, `Aˣ / (Aˣ)^m` and the `m`-torsion of `Aˣ` are
finite; this is the classical finiteness of `Kˣ / (Kˣ)^m` for each residue field `K` of `A`.
In a commutative group with these properties, the subgroup fixed by a finite family of
automorphisms has finitely many square classes, and, for an automorphism `θ`, the elements
of norm `∏_{i<d} θ^i(r) = 1` fall into finitely many classes modulo `θ(u) u⁻¹`: if `r` and `r'`
differ by a `d`-th power `x^d` with `∏ θ^i(x) = 1`, then `x^d` is a coboundary. -/

noncomputable section

set_option autoImplicit false

open Langlands.GaloisCohomology.Local
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

/-- Finitely many `m`-th power classes and finitely many elements of order dividing `m`. -/
def PowerClassFinite (m : ℕ) (A : Type*) [CommGroup A] : Prop :=
  Finite (A ⧸ (powMonoidHom m : A →* A).range) ∧ Finite {a : A // a ^ m = 1}

namespace PowerClassFinite

theorem of_mulEquiv {m : ℕ} {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B)
    (hB : PowerClassFinite m B) : PowerClassFinite m A := by
  let := hB.1
  let := hB.2
  refine ⟨?_, ?_⟩
  · refine Finite.of_injective
      (fun q : A ⧸ (powMonoidHom m : A →* A).range =>
        (e q.out : B ⧸ (powMonoidHom m : B →* B).range)) ?_
    intro a b hab
    obtain ⟨s, hs⟩ := QuotientGroup.eq.mp hab
    change s ^ m = (e a.out)⁻¹ * e b.out at hs
    have hs' : (e.symm s) ^ m = a.out⁻¹ * b.out := by
      apply e.injective
      simpa only [map_pow, map_mul, map_inv, e.apply_symm_apply] using hs
    have heq : (a.out : A ⧸ (powMonoidHom m : A →* A).range) = b.out :=
      QuotientGroup.eq.mpr ⟨e.symm s, hs'⟩
    simpa only [Quotient.out_eq] using heq
  · refine Finite.of_injective (fun a : {a : A // a ^ m = 1} =>
      (⟨e a.val, by rw [← map_pow, a.property, map_one]⟩ : {b : B // b ^ m = 1})) ?_
    exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

theorem pi {m : ℕ} {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommGroup (A i)]
    (h : ∀ i, PowerClassFinite m (A i)) : PowerClassFinite m (∀ i, A i) := by
  classical
  let _ (i : ι) := (h i).1
  let _ (i : ι) := (h i).2
  refine ⟨?_, ?_⟩
  · let code (q : (∀ i, A i) ⧸ (powMonoidHom m : (∀ i, A i) →* (∀ i, A i)).range) :
        ∀ i, A i ⧸ (powMonoidHom m : A i →* A i).range := fun i => q.out i
    refine Finite.of_injective code ?_
    intro a b hab
    have hs (i : ι) : ∃ s : A i, s ^ m = (a.out i)⁻¹ * b.out i :=
      QuotientGroup.eq.mp (congrFun hab i)
    choose s hs using hs
    have heq : (a.out : (∀ i, A i) ⧸ (powMonoidHom m : (∀ i, A i) →* (∀ i, A i)).range) =
        b.out :=
      QuotientGroup.eq.mpr ⟨s, funext hs⟩
    simpa only [Quotient.out_eq] using heq
  · let code (a : {a : (∀ i, A i) // a ^ m = 1}) : ∀ i, {x : A i // x ^ m = 1} :=
      fun i => ⟨a.val i, congrFun a.property i⟩
    refine Finite.of_injective code fun a b hab => Subtype.ext (funext fun i => ?_)
    exact congrArg Subtype.val (congrFun hab i)

theorem field {m : ℕ} (hm : m ≠ 0) (K : Type*) [Field K] [CharZero K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] : PowerClassFinite m Kˣ := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨finite_quotient_range_powMonoidHom hmK, ?_⟩
  classical
  refine Finite.of_injective (fun a : {a : Kˣ // a ^ m = 1} =>
    (⟨a.val.val, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hm),
        ← Units.val_pow_eq_pow_val, a.property, Units.val_one]⟩ :
      (Polynomial.nthRoots m (1 : K)).toFinset)) ?_
  intro a b hab
  exact Subtype.ext (Units.ext (congrArg Subtype.val hab))

theorem finiteAlgebra {m : ℕ} (hm : m ≠ 0)
    (F A : Type*) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [CommRing A] [Algebra F A] [Module.Finite F A] [IsReduced A] : PowerClassFinite m Aˣ := by
  let : IsArtinianRing A := IsArtinianRing.of_finite F A
  let K (I : MaximalSpectrum A) := A ⧸ I.asIdeal
  let _ (I : MaximalSpectrum A) : Field (K I) := Ideal.Quotient.field I.asIdeal
  let _ (I : MaximalSpectrum A) : CharZero (K I) :=
    charZero_of_injective_algebraMap (algebraMap F (K I)).injective
  let _ (I : MaximalSpectrum A) : Module.Finite F (K I) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F A (K I)).toLinearMap
      Ideal.Quotient.mk_surjective
  let e : A ≃+* (∀ I, K I) := IsArtinianRing.equivPi A
  apply of_mulEquiv ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits)
  apply pi
  intro I
  let := LocalField.FiniteExtension.normedField F (K I)
  let := LocalField.FiniteExtension.valuativeRel F (K I)
  let := LocalField.FiniteExtension.isLocalField F (K I)
  exact field hm (K I)

end PowerClassFinite

section FixedSquares

variable {A : Type*} [CommGroup A]

/-- The subgroup fixed by a family of automorphisms. -/
def fixedFamily {J : Type*} (σ : J → MulAut A) : Subgroup A :=
  ⨅ j, fixedSubgroup (σ j)

theorem mem_fixedFamily {J : Type*} (σ : J → MulAut A) (x : A) :
    x ∈ fixedFamily σ ↔ ∀ j, σ j x = x := by
  rw [fixedFamily, Subgroup.mem_iInf]
  rfl

/-- The subgroup fixed by finitely many automorphisms has finitely many square classes. -/
theorem finite_fixedFamily_sqClasses (h : PowerClassFinite 2 A) {J : Type*} [Finite J]
    (σ : J → MulAut A) :
    Finite (fixedFamily σ ⧸ (powMonoidHom 2 : fixedFamily σ →* fixedFamily σ).range) := by
  classical
  let := h.1
  let := h.2
  let B := fixedFamily σ
  let f (a : B) : A ⧸ (powMonoidHom 2 : A →* A).range := a.val
  let i (a : B) : Set.range f := ⟨f a, a, rfl⟩
  let r (j : Set.range f) : B := j.property.choose
  have root_exists (a : B) : ∃ s : A, s ^ 2 = (r (i a)).val⁻¹ * a.val :=
    QuotientGroup.eq.mp (show f (r (i a)) = f a from (i a).property.choose_spec)
  let root (a : B) := (root_exists a).choose
  have root_sq (a : B) : root a ^ 2 = (r (i a)).val⁻¹ * a.val :=
    (root_exists a).choose_spec
  have hfix (a : B) (j : J) : σ j a.val = a.val := (mem_fixedFamily σ _).mp a.property j
  let obstruction (a : B) (j : J) : {t : A // t ^ 2 = 1} := ⟨σ j (root a) * (root a)⁻¹, by
    rw [mul_pow, inv_pow, ← map_pow, root_sq, map_mul, map_inv, hfix (r (i a)) j, hfix a j,
      mul_inv_cancel]⟩
  let code (q : B ⧸ (powMonoidHom 2 : B →* B).range) := (i q.out, obstruction q.out)
  refine Finite.of_injective code ?_
  intro a b hab
  let s := root a.out
  let t := root b.out
  have hrep : r (i a.out) = r (i b.out) := congrArg r (congrArg Prod.fst hab)
  have hfixed : ∀ j, σ j (s⁻¹ * t) = s⁻¹ * t := by
    intro j
    have he : σ j s * s⁻¹ = σ j t * t⁻¹ :=
      congrArg Subtype.val (congrFun (congrArg Prod.snd hab) j)
    have ht : σ j t = σ j s * s⁻¹ * t := by rw [he]; group
    rw [map_mul, map_inv, ht]
    group
  let u : B := ⟨s⁻¹ * t, (mem_fixedFamily σ _).mpr hfixed⟩
  have hu : u ^ 2 = a.out⁻¹ * b.out := by
    apply Subtype.ext
    change (s⁻¹ * t) ^ 2 = a.out.val⁻¹ * b.out.val
    rw [mul_pow, inv_pow, root_sq a.out, root_sq b.out, hrep]
    group
  have hq : (a.out : B ⧸ (powMonoidHom 2 : B →* B).range) = b.out :=
    QuotientGroup.eq.mpr ⟨u, hu⟩
  simpa only [Quotient.out_eq] using hq

end FixedSquares

section CyclicCoboundaries

variable {T : Type*} [CommGroup T] (θ : MulAut T)

/-- The cyclic norm `x ↦ ∏_{i<d} θ^i(x)` on a commutative group. -/
def cyclicNormHom (d : ℕ) : T →* T :=
  ∏ i ∈ Finset.range d, ((θ ^ i : MulAut T) : T →* T)

theorem cyclicNormHom_apply (d : ℕ) (x : T) :
    cyclicNormHom θ d x = ∏ i ∈ Finset.range d, (θ ^ i) x :=
  MonoidHom.finsetProd_apply _ _ _

/-- The coboundary map `u ↦ θ(u) u⁻¹`. -/
def coboundaryHom : T →* T := (θ : T →* T) / MonoidHom.id T

theorem coboundaryHom_apply (u : T) : coboundaryHom θ u = θ u * u⁻¹ := by
  rw [coboundaryHom, MonoidHom.div_apply, div_eq_mul_inv]
  rfl

theorem apply_cyclicNormHom_mul (d : ℕ) (x : T) :
    θ (cyclicNormHom θ d x) * x = cyclicNormHom θ d x * (θ ^ d) x := by
  have h1 := Finset.prod_range_succ' (fun i => (θ ^ i) x) d
  have h2 := Finset.prod_range_succ (fun i => (θ ^ i) x) d
  rw [h2] at h1
  rw [cyclicNormHom_apply, map_prod, h1]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ', MulAut.mul_apply]

/-- `x^d (∏ θ^i(x))⁻¹` is a coboundary. -/
theorem pow_mul_inv_cyclicNorm_mem (d : ℕ) (x : T) :
    x ^ d * (cyclicNormHom θ d x)⁻¹ ∈ (coboundaryHom θ).range := by
  induction d with
  | zero => exact ⟨1, by simp [cyclicNormHom_apply]⟩
  | succ d ih =>
    have hstep : x * ((θ ^ d) x)⁻¹ = coboundaryHom θ (cyclicNormHom θ d x)⁻¹ := by
      rw [coboundaryHom_apply, map_inv, inv_inv, eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc,
        apply_cyclicNormHom_mul, mul_inv_cancel_right]
    have hN : cyclicNormHom θ (d + 1) x = cyclicNormHom θ d x * (θ ^ d) x := by
      rw [cyclicNormHom_apply, cyclicNormHom_apply, Finset.prod_range_succ]
    rw [hN, pow_succ, mul_inv, mul_mul_mul_comm]
    refine Subgroup.mul_mem _ ih ?_
    rw [hstep]
    exact ⟨_, rfl⟩

/-- Elements of cyclic norm one fall into finitely many classes modulo coboundaries. -/
theorem exists_cyclicCode (d : ℕ) :
    ∃ code : {r : T // cyclicNormHom θ d r = 1} →
        (T ⧸ (powMonoidHom d : T →* T).range) × {ζ : T // ζ ^ d = 1},
      ∀ r r', code r = code r' → ∃ u : T, r'.val = r.val * (θ u * u⁻¹) := by
  classical
  let Q := T ⧸ (powMonoidHom d : T →* T).range
  let N := cyclicNormHom θ d
  let q (r : {r : T // N r = 1}) : Q := r.val
  let rep (x : Q) : T := if hx : ∃ r : {r : T // N r = 1}, q r = x then hx.choose.val else 1
  have rep_spec (r : {r : T // N r = 1}) : N (rep (q r)) = 1 ∧ (rep (q r) : Q) = q r := by
    have hx : ∃ r' : {r : T // N r = 1}, q r' = q r := ⟨r, rfl⟩
    have hrep : rep (q r) = hx.choose.val := dite_eq_left hx
    rw [hrep]
    exact ⟨hx.choose.property, hx.choose_spec⟩
  have root_exists (r : {r : T // N r = 1}) : ∃ y : T, y ^ d = (rep (q r))⁻¹ * r.val :=
    QuotientGroup.eq.mp (rep_spec r).2
  let root (r : {r : T // N r = 1}) := (root_exists r).choose
  have root_pow (r : {r : T // N r = 1}) : root r ^ d = (rep (q r))⁻¹ * r.val :=
    (root_exists r).choose_spec
  have hN (r : {r : T // N r = 1}) : N (root r) ^ d = 1 := by
    rw [← map_pow, root_pow, map_mul, map_inv, (rep_spec r).1, r.property, inv_one, one_mul]
  refine ⟨fun r => (q r, ⟨N (root r), hN r⟩), fun r r' hrr => ?_⟩
  have hq : q r = q r' := congrArg Prod.fst hrr
  have hz : N (root r) = N (root r') := congrArg (fun p => p.2.val) hrr
  have hrep : rep (q r) = rep (q r') := by rw [hq]
  let x := (root r)⁻¹ * root r'
  have hx : x ^ d = r.val⁻¹ * r'.val := by
    rw [mul_pow, inv_pow, root_pow, root_pow, hrep]
    group
  have hNx : N x = 1 := by
    rw [map_mul, map_inv, hz, inv_mul_cancel]
  obtain ⟨u, hu⟩ := pow_mul_inv_cyclicNorm_mem θ d x
  refine ⟨u, ?_⟩
  change N x = 1 at hNx
  rw [hNx, inv_one, mul_one, hx, coboundaryHom_apply] at hu
  rw [hu, mul_inv_cancel_left]

end CyclicCoboundaries

end Langlands.BaseChange.Unitary
