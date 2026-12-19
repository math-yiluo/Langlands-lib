import Langlands.Ngo.Counting.LatticeComparison
import Langlands.Ngo.Counting.FiniteQuotientComparison
import Langlands.Ngo.Counting.LatticeChoiceProof
import Langlands.Ngo.Counting.LatticeGroupProof
import Langlands.Ngo.Counting.LatticeActionProof
import Langlands.Ngo.Counting.LatticeOrbitProof
import Langlands.Ngo.Counting.DegreeNeutralProof
import Langlands.Ngo.Counting.ComponentAverage
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Recovering normalized lattice counts by fixed point congruences -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality
  Langlands.AlgebraicGeometry.PointTopology

universe u v

namespace LatticeComparison

section Powers

variable {M : Type*}

private theorem fixed_pow (f : Equiv.Perm M) (x : M) (hx : f x = x) (m : ℕ) :
    (f ^ m) x = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]

/-- On the points fixed by `f ^ p`, the map `f` acts with order dividing `p`. -/
private theorem fixed_congr (f : Equiv.Perm M) (p : ℕ) (hp : p.Prime)
    (hfin : Finite {x // (f ^ p) x = x}) :
    Nat.card {x // (f ^ p) x = x} ≡ Nat.card {x // f x = x} [MOD p] := by
  classical
  let S := {x // (f ^ p) x = x}
  let g : Function.End S := fun x => ⟨f x.val, by
    change (f ^ p * f) x.val = _
    rw [← pow_succ, pow_succ', Equiv.Perm.mul_apply, x.property]⟩
  have hpow (i : ℕ) (x : S) : ((g ^ i) x).val = (f ^ i) x.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ← ih]
      rfl
  have he : g ^ p ^ 1 = 1 := by
    rw [pow_one]
    exact funext fun x => Subtype.ext ((hpow p x).trans x.property)
  let e : Function.fixedPoints g ≃ {x // f x = x} :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
      invFun := fun x => ⟨⟨x.val, fixed_pow f _ x.property p⟩, Subtype.ext x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype S := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Equiv.Perm.card_fixedPoints_modEq (n := 1) he

variable {P : Type*} [Group P] [MulAction P M] {σ : MulAut P} {τ : Equiv.Perm M}

/-- A periodic translation in a torsion group can be removed by a positive power. -/
private theorem common_power (he : ∀ g x, τ (g • x) = σ g • τ x)
    (ht : ∀ g : P, IsOfFinOrder g) (g : P) (hg : ∃ r > 0, (σ ^ r) g = g) :
    ∃ m > 0, (MulAction.toPermHom P M g * τ) ^ m = τ ^ m := by
  let t := MulAction.toPermHom P M
  let f := t g * τ
  obtain ⟨r, hr, hrg⟩ := hg
  have move (a : P) (i : ℕ) : τ ^ i * t a = t ((σ ^ i) a) * τ ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, pow_succ' σ, MulAut.mul_apply]
      rw [show τ * t ((σ ^ i) a) = t (σ ((σ ^ i) a)) * τ from Equiv.ext (he _), mul_assoc]
  have step (i : ℕ) : ∃ a, f ^ i = t a * τ ^ i := by
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨g * σ a, ?_⟩
      rw [pow_succ', ha, pow_succ', map_mul]
      have h : τ * t a = t (σ a) * τ := Equiv.ext (he a)
      change t g * τ * _ = _
      rw [mul_assoc, ← mul_assoc τ, h, mul_assoc, mul_assoc]
  obtain ⟨a, ha⟩ := step r
  obtain ⟨d, hd, had⟩ := (ht a).exists_pow_eq_one
  have comm : Commute (τ ^ r) (t g) := by rw [Commute, SemiconjBy, move, hrg]
  have hc : Commute (τ ^ r) f := comm.mul_right (Commute.self_pow τ r).symm
  have hca : Commute (t a) (τ ^ r) := by
    rw [← mul_inv_eq_of_eq_mul ha]
    exact (hc.symm.pow_left r).mul_left (Commute.refl _).inv_left
  refine ⟨r * d, Nat.mul_pos hr hd, ?_⟩
  change f ^ (r * d) = _
  rw [pow_mul, ha, hca.mul_pow, ← map_pow, had, map_one, one_mul, pow_mul]

/-- The same translation works at all prime multiples in a suitable progression. -/
private theorem twist_counts (he : ∀ g x, τ (g • x) = σ g • τ x)
    (ht : ∀ g : P, IsOfFinOrder g) (g : P) (hg : ∃ r > 0, (σ ^ r) g = g)
    (hfin : ∀ i > 0, Finite {x // (τ ^ i) x = x}) :
    Finite (FixedTwist g τ) ∧ ∃ m > 0, ∀ p : ℕ, p.Prime → p ≡ 1 [MOD m] →
      Nat.card (FixedTwist g (τ ^ p)) ≡ Nat.card (FixedTwist g τ) [MOD p] := by
  let f := MulAction.toPermHom P M g * τ
  obtain ⟨m, hm, heq⟩ := common_power he ht g hg
  have finite (j : ℕ) (hj : 0 < j) : Finite {x // (f ^ j) x = x} := by
    have h := hfin (m * j) (Nat.mul_pos hm hj)
    have incl (x : {x // (f ^ j) x = x}) : (τ ^ (m * j)) x.val = x.val := by
      rw [pow_mul, ← heq, ← pow_mul, Nat.mul_comm, pow_mul]
      exact fixed_pow (f ^ j) _ x.property m
    exact Finite.of_injective (fun x => (⟨x.val, incl x⟩ : {x // (τ ^ (m * j)) x = x}))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  refine ⟨?_, m, hm, ?_⟩
  · have h := finite 1 Nat.one_pos
    rw [pow_one] at h
    exact h
  intro p hp hmod
  have h : f ^ p = MulAction.toPermHom P M g * τ ^ p := by
    obtain ⟨j, hj⟩ := hmod.symm.dvd'
    have hsub : f ^ (p - 1) = τ ^ (p - 1) := by rw [hj, pow_mul, pow_mul, heq]
    conv_lhs => rw [← Nat.add_sub_cancel' hp.pos, pow_add, pow_one, hsub]
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.pos]
  have hc := fixed_congr f p hp (finite p hp.pos)
  rw [h] at hc
  exact hc

end Powers

section Averages

variable {B K : Type*} [Fintype B] [Field K] [CharZero K]

/-- Clear the finitely many rational denominators of a weighted count. -/
private theorem clear_weights (w : B → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ b, ∃ z : ℤ, d * w b = (z : ℚ) := by
  refine ⟨∏ b, (w b).den, Finset.prod_pos fun b _ => (w b).den_pos, ?_⟩
  intro b
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i => (w i).den) (Finset.mem_univ b)
  refine ⟨q * (w b).num, ?_⟩
  rw [hq, Nat.cast_mul, mul_comm _ (q : ℚ), mul_assoc, Rat.den_mul_eq_num, Int.cast_mul,
    Int.cast_natCast]

/-- Apply a rational linear functional to a weighted sum. Congruences for the
counts then give an integral multiple of the prime after clearing denominators. -/
private theorem sum_congr (φ : K →ₗ[ℚ] ℚ) (w : B → K) (c : ℕ → B → ℕ)
    (hc : ∀ b, ∃ m > 0, ∀ p : ℕ, p.Prime → p ≡ 1 [MOD m] → c p b ≡ c 1 b [MOD p]) :
    ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ∀ p : ℕ, p.Prime → p ≡ 1 [MOD m] →
      ∃ z : ℤ, (d : ℚ) * (φ (∑ b, w b * c p b) - φ (∑ b, w b * c 1 b)) = p * (z : ℚ) := by
  choose m hm h using hc
  obtain ⟨d, hd, hdw⟩ := clear_weights (fun b => φ (w b))
  choose a ha using hdw
  refine ⟨d, ∏ b, m b, hd, Finset.prod_pos (fun b _ => hm b), ?_⟩
  intro p hp hmod
  have dvd (b : B) := (h b p hp (hmod.of_dvd (Finset.dvd_prod_of_mem m
    (Finset.mem_univ b)))).symm.dvd
  choose t ht using dvd
  have eval (i : ℕ) (b : B) : φ (w b * c i b) = φ (w b) * c i b := by
    rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
  refine ⟨∑ b, a b * t b, ?_⟩
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have ht' : (c p b : ℚ) - c 1 b = p * (t b : ℚ) := by exact_mod_cast ht b
  rw [eval, eval, ← mul_sub, ← mul_assoc, ha, ht', Int.cast_mul]
  ac_rfl

end Averages

section Quotient

private theorem map_pow_apply {P Q : Type*} [Group P] [Group Q] {σ : MulAut P} {ρ : MulAut Q}
    (f : P →* Q) (h : ∀ x, f (σ x) = ρ (f x)) (n : ℕ) (x : P) :
    f ((σ ^ n) x) = (ρ ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, h, ih]

private theorem inv_pow {P D : Type*} [Group P] [Group D] {σ : MulAut P}
    (χ : P →* D) (h : ∀ x, χ (σ x) = χ x) (n : ℕ) (x : P) : χ ((σ ^ n) x) = χ x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', MulAut.mul_apply, h, ih]

private theorem descend_char {P Q D : Type*} [Group P] [Group Q] [Group D]
    {σ : MulAut P} {ρ : MulAut Q} (f : P →* Q) (hf : Function.Surjective f)
    (he : ∀ x, f (σ x) = ρ (f x)) (χ : P →* D) (hχ : ∀ x, χ (σ x) = χ x)
    (hk : f.ker ≤ χ.ker) : ∃ ξ : Q →* D, ξ.comp f = χ ∧ ∀ x, ξ (ρ x) = ξ x := by
  let ξ : Q →* D := f.liftOfSurjective hf ⟨χ, hk⟩
  have h : ξ.comp f = χ := f.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hf) _
  refine ⟨ξ, h, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← he]
  change (ξ.comp f) (σ x) = (ξ.comp f) x
  rw [h, hχ]

variable (k : Type u) [Field k] [Finite k]
    (Q : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
    (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (b : SchemeAction Q.toGrp Y)

/-- Choose representatives once. Their twisted counts are finite in all degrees,
with congruences along suitable prime multiples of each degree. -/
private theorem quotient_counts :
    letI := geometricAction k Q b
    let τ : Equiv.Perm _ := pointFrobenius k Y
    let σ := geometricFrobeniusOnPoints k Q.toGrp
    ∃ (_ : Fintype (componentGroup k Q)) (s : componentGroup k Q → geometricPoints k Q),
      (∀ n : ℕ, 0 < n → ∀ i, ∃ m > 0, ∀ p : ℕ, p.Prime → p ≡ 1 [MOD m] →
        Nat.card (FixedTwist (s i) (τ ^ (n * p))) ≡ Nat.card (FixedTwist (s i) (τ ^ n)) [MOD p]) ∧
      ∀ n : ℕ, 0 < n → ∃ hf : IsFinite (DegreeTwists k Q b n),
        ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k Q →* Kˣ)
          (hχ : ∀ g, χ (σ g) = χ g),
          degreeMass k Q b χ hχ n hf =
            ∑ i, (χ (s i) : K) / (Nat.card (componentGroup k Q) : K) *
              (Nat.card (FixedTwist (s i) (τ ^ n)) : K) := by
  classical
  let := geometricAction k Q b
  intro τ σ
  let c := componentProjection k Q
  obtain ⟨hc, hB, _, ρ, _, hρ, -⟩ := pointComponents k Q
  let σB := ρ (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  have eqv : ∀ g, c (σ g) = σB (c g) := hρ _
  have := hB ‹QuasiCompact Q.X.hom›
  let ft := Fintype.ofFinite (componentGroup k Q)
  obtain ⟨s, hs⟩ := hc.hasRightInverse
  obtain ⟨-, -, ht, hLang, -⟩ := neutralPoint k Q
  have torsion (g : geometricPoints k Q) : IsOfFinOrder g := by
    obtain ⟨d, hd, he⟩ := (isOfFinOrder_of_finite (c g)).exists_pow_eq_one
    exact (isOfFinOrder_pow.mp (ht (g ^ d) (by rw [map_pow]; exact he))).resolve_right hd.ne'
  have periodic (n : ℕ) (g : geometricPoints k Q) : ∃ r > 0, ((σ ^ n) ^ r) g = g := by
    obtain ⟨r, hr, hg⟩ := ((finiteFieldPoint k Q.X).2.1 g).2
    have hrg : (σ ^ r) g = g := by
      have h (i : ℕ) : (σ ^ i) g = (σ : _ → _)^[i] g := by
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ', MulAut.mul_apply, Function.iterate_succ_apply', ih]
      exact (h r).trans hg
    refine ⟨r, hr, ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hrg]
  have finite (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : 0 < i) :
      Finite {x // ((τ ^ n) ^ i) x = x} := by
    rw [← pow_mul, Equiv.Perm.coe_pow]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hi).ne'
    rw [hj]
    exact (finiteFieldPoint k Y).2.2.2 j
  have counts (n : ℕ) (hn : 0 < n) (i) := twist_counts
    (degreeAction k Q b n) torsion (s i) (periodic n _) (finite n hn)
  refine ⟨ft, s, ?_, ?_⟩
  · intro n hn i
    simpa only [pow_mul] using (counts n hn i).2
  intro n hn
  obtain ⟨hl, hfix, -⟩ := degreeNeutral k Q n hn
  obtain ⟨hf, havg⟩ := componentAverage.{u, u, u, v} _ _ (σ ^ n) (τ ^ n)
    (degreeAction k Q b n) _ (σB ^ n) c (map_pow_apply c eqv n) s hs hl hfix
    (fun i => (counts n hn i).1)
  refine ⟨hf, ?_⟩
  intro K _ _ χ hχ
  have hk : c.ker ≤ χ.ker := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := hLang x hx
    exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hχ, mul_inv_cancel])
  obtain ⟨ξ, rfl, hξ⟩ := descend_char c hc eqv χ hχ hk
  refine (havg K ξ (inv_pow ξ hξ n)).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [MonoidHom.comp_apply, hs i, div_mul_eq_mul_div]

end Quotient

section Transport

/-- A point in the quotient neutral kernel lifts uniquely to the neutral kernel.
Correct any lift by a lattice element with the same component. -/
private theorem neutral_card {P Q B C : Type*} [CommGroup P] [CommGroup Q]
    [CommGroup B] [CommGroup C] (c : P →* B) (d : Q →* C) (σ : MulAut P) (τ : MulAut Q)
    (f : P →* Q) (hf : Function.Surjective f) (he : ∀ x, f (σ x) = τ (f x))
    (hc : ∀ x, c x = 1 → c (σ x) = 1) (L : Subgroup P) (hk : f.ker = L)
    (hL : Function.Injective (c.comp L.subtype)) (r : B →* C) (hr : r.ker = L.map c)
    (hcomm : ∀ x, r (c x) = d (f x)) :
    Nat.card (FixedKernel c σ) = Nat.card (FixedKernel d τ) := by
  have inj (x y : P) (hx : c x = 1) (hy : c y = 1) (h : f x = f y) : x = y := by
    have mem : x / y ∈ L := by rw [← hk, MonoidHom.mem_ker, map_div, h, div_self']
    have hxy : (⟨x / y, mem⟩ : L) = 1 := by
      apply hL
      change c (x / y) = c 1
      rw [map_div, hx, hy, div_self', map_one]
    exact div_eq_one.mp (congrArg Subtype.val hxy)
  let F : FixedKernel c σ → FixedKernel d τ := fun x =>
    ⟨f x.val, by rw [← hcomm, x.property.1, map_one], by rw [← he, x.property.2]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · exact fun x y h => Subtype.ext (inj _ _ x.property.1 y.property.1 (congrArg Subtype.val h))
  intro y
  obtain ⟨x, hx⟩ := hf y.val
  have mem : c x ∈ L.map c := by rw [← hr, MonoidHom.mem_ker, hcomm, hx, y.property.1]
  obtain ⟨l, hl, hcl⟩ := mem
  have hfl : f l = 1 := MonoidHom.mem_ker.mp (hk.symm ▸ hl)
  have hn : c (x / l) = 1 := by rw [map_div, hcl, div_self']
  have hfx : f (x / l) = y.val := by rw [map_div, hx, hfl, div_one]
  have hs : σ (x / l) = x / l := inj _ _ (hc _ hn) hn (by rw [he, hfx, y.property.2])
  exact ⟨⟨x / l, hn, hs⟩, Subtype.ext hfx⟩

variable (k : Type u) [Field k] [Finite k]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    [Group.FG (componentGroup k G)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X) (Q : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom] (L : DiscreteSubgroup k G)
    (q : G.toGrp ⟶ Q.toGrp) (Y : Over (Spec (.of k))) (π : X ⟶ Y)

omit [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
  [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom] in
private theorem projection_frob (x : geometricPoints k G) :
    geometricHom k G Q q (geometricFrobeniusOnPoints k G.toGrp x) =
      geometricFrobeniusOnPoints k Q.toGrp (geometricHom k G Q q x) :=
  Category.assoc (ringTestMap k (FiniteField.geometricFrobenius k
    (AlgebraicClosure k)).toAlgHom) x q.hom.hom

private theorem fixed_neutral (hq : IsGroupQuotient L q) (n : ℕ) :
    Nat.card (FixedKernel (componentProjection k G) (geometricFrobeniusOnPoints k G.toGrp ^ n)) =
      Nat.card (FixedKernel (componentProjection k Q) (geometricFrobeniusOnPoints k Q.toGrp ^ n)) := by
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let f := geometricHom k G Q q
  obtain ⟨-, -, hf, hk, -, ⟨r, -, hr, hcomm⟩, hL⟩ := latticeGroup k G L Q q hq
  obtain ⟨hc, -, _, ρ, -, hρ, -⟩ := pointComponents k G
  let s := ρ (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  have eqv : ∀ g, c (σ g) = s (c g) := hρ _
  have ht := (neutralPoint k G).2.2.1
  have hi := ((componentLattice.{u, u, 0} _ _ σ s c hc eqv ht).2 L.points
    (hL.mp ‹QuasiCompact Q.X.hom›)).2.1
  exact neutral_card c _ _ _ f hf (map_pow_apply f (projection_frob k G Q q) n)
    (fun x hx => by rw [map_pow_apply c eqv, hx, map_one]) L.points hk hi r hr hcomm

/-- Projection through the lattice gives an equivalence for every Frobenius power. -/
private theorem project_mass (hq : IsGroupQuotient L q)
    (ha : HasQuasiCompactGeometricStabilizers k G a) (hπ : IsOrbitQuotient L a π)
    (b : SchemeAction Q.toGrp Y) (hb : IsActionMap a b q π)
    (n : ℕ) (hf : IsFinite (DegreeTwists k Q b n)) :
    ∃ h : IsFinite (DegreeTwists k G a n),
      ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k Q →* Kˣ)
        (hχ : ∀ g, χ (geometricFrobeniusOnPoints k Q.toGrp g) = χ g)
        (hχ' : ∀ g, (χ.comp (geometricHom k G Q q)) (geometricFrobeniusOnPoints k G.toGrp g) =
          (χ.comp (geometricHom k G Q q)) g),
        degreeMass k G a (χ.comp (geometricHom k G Q q)) hχ' n h = degreeMass k Q b χ hχ n hf := by
  let := geometricAction k G a
  let := geometricAction k Q b
  let f := geometricHom k G Q q
  let j := geometricMap k π
  let τ : Equiv.Perm _ := pointFrobenius k X
  let τ' : Equiv.Perm _ := pointFrobenius k Y
  have commute (x) : j (τ x) = τ' (j x) := Category.assoc
    (ringTestMap k (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom) x π
  have commute_pow (i : ℕ) (x) : j ((τ ^ i) x) = (τ' ^ i) (j x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, commute, ih]
  obtain ⟨-, -, hf', hk, -⟩ := latticeGroup k G L Q q hq
  obtain ⟨-, -, hj, hfib⟩ := (latticeOrbit k G L X a ha).2 Y π hπ
  have fibres (x y) (h : j x = j y) : ∃! g, f g = 1 ∧ g • x = y := by
    obtain ⟨d, hd, hu⟩ := (hfib x y).mp h
    have mem (g) : f g = 1 ↔ g ∈ L.points := by rw [← MonoidHom.mem_ker, hk]
    refine ⟨d.val, ⟨(mem _).mpr d.property, hd⟩, ?_⟩
    rintro g ⟨hg, hx⟩
    exact congrArg Subtype.val (hu ⟨g, (mem _).mp hg⟩ hx)
  obtain ⟨_, -, -, mass⟩ := freeQuotient.{u, u, u, u, v}
    _ _ _ _ (degreeAction k G a n) _ _ _ _ (degreeAction k Q b n)
    f j hf' hj (map_pow_apply f (projection_frob k G Q q) n) (commute_pow n)
    (fun g x => hb _ g x) fibres
  obtain ⟨h, hm⟩ := mass hf
  refine ⟨h, ?_⟩
  intro K _ _ χ hχ hχ'
  obtain ⟨_, hcard⟩ := hm K χ (inv_pow χ hχ n)
  exact congrArg₂ (· * ·) (congrArg (Nat.cast : ℕ → K) (fixed_neutral k G Q L q hq n)) hcard

end Transport

/-- Invariance gives a character of the coinvariants and surjectivity preserves
its finite order. -/
private theorem coinvariants {P D : Type*} [CommGroup P] [CommGroup D] (σ : MulAut P)
    (χ : P →* D) (hχ : ∀ g, χ (σ g) = χ g) (ho : IsOfFinOrder χ) :
    ∃ ξ : TwistCoinvariants σ →* D, IsOfFinOrder ξ ∧ ξ.comp (twistClass σ) = χ := by
  have hk : (twistChange σ).range ≤ χ.ker := by
    rintro _ ⟨g, rfl⟩
    change χ (g * (σ g)⁻¹) = 1
    rw [map_mul, map_inv, hχ, mul_inv_cancel]
  let ξ := QuotientGroup.lift (twistChange σ).range χ hk
  refine ⟨ξ, ?_, rfl⟩
  obtain ⟨m, hm, he⟩ := ho.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  apply MonoidHom.ext
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (twistChange σ).range y
  rw [MonoidHom.pow_apply]
  exact (MonoidHom.pow_apply χ m g).symm.trans (DFunLike.congr_fun he g)

section Presentation

variable (k : Type u) [Field k] [Finite k]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    [Group.FG (componentGroup k G)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X)

/-- Intersect the given lattice with the character kernel and retain finite type
quotient presentations. -/
private theorem refine_lattice (ha : HasQuasiCompactGeometricStabilizers k G a)
    (hl : HasFiniteTypeLatticeQuotients k G a) {D : Type v} [CommGroup D]
    (χ : geometricPoints k G →* D)
    (hχ : ∀ g, χ (geometricFrobeniusOnPoints k G.toGrp g) = χ g) (ho : IsOfFinOrder χ) :
    ∃ (L : DiscreteSubgroup k G) (Q : CommGroupScheme (Spec (.of k))) (q : G.toGrp ⟶ Q.toGrp)
      (Y : Over (Spec (.of k))) (π : X ⟶ Y),
      LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧ IsGroupQuotient L q ∧
      LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧ IsOrbitQuotient L a π ∧ L.points ≤ χ.ker := by
  obtain ⟨L, Q, q, Y, π, _, hQ, hq, _, _, hπ⟩ := hl
  have hL := (latticeGroup k G L Q q hq).2.2.2.2.2.2.mp hQ
  let σ := geometricFrobeniusOnPoints k G.toGrp
  obtain ⟨ξ, hξ, he⟩ := coinvariants σ χ hχ ho
  let κ := ξ.comp (CommGroup.torsion (TwistCoinvariants σ)).subtype
  obtain ⟨L', hpts, -, -, ⟨Q', q', h1, h2, h3⟩, Y', π', _, h4, h5, h6, -⟩ :=
    (latticeChoice k G L X Y a π ha hπ hL D κ).2 ξ hξ (fun _ => rfl)
  exact ⟨L', Q', q', Y', π', h1, h2, h3, h4, h5, h6, by rw [hpts, he]; exact inf_le_right⟩

/-- Work with an arbitrary represented quotient. The congruence applies to
characters which are trivial on this lattice. -/
private theorem lattice_counts (ha : HasQuasiCompactGeometricStabilizers k G a)
    (L : DiscreteSubgroup k G) (Q : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType Q.X.hom]
    [QuasiCompact Q.X.hom] (q : G.toGrp ⟶ Q.toGrp) (hq : IsGroupQuotient L q)
    (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (π : X ⟶ Y) (hπ : IsOrbitQuotient L a π) :
    ∃ hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n),
      ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k G →* Kˣ)
        (hχ : ∀ g, χ (geometricFrobeniusOnPoints k G.toGrp g) = χ g), L.points ≤ χ.ker →
      ∀ (φ : K →ₗ[ℚ] ℚ) (n : ℕ) (hn : 0 < n), ∃ d m : ℕ, 0 < d ∧ 0 < m ∧
        ∀ (p : ℕ) (hp : p.Prime), p ≡ 1 [MOD m] → ∃ z : ℤ,
          (d : ℚ) * (φ (degreeMass k G a χ hχ (n * p) (hf _ (Nat.mul_pos hn hp.pos))) -
            φ (degreeMass k G a χ hχ n (hf _ hn))) = p * (z : ℚ) := by
  obtain ⟨b, hb, -⟩ := latticeAction.{u, v} k G Q L q hq X Y a π ha hπ
  let := geometricAction k Q b
  obtain ⟨ft, s, hmod, hsum⟩ := quotient_counts.{u, v} k Q Y b
  choose hfQ havg using hsum
  have transfer (n : ℕ) (hn : 0 < n) :=
    project_mass.{u, v} k G X a Q L q Y π hq ha hπ b hb n (hfQ n hn)
  choose hf hm using transfer
  refine ⟨hf, ?_⟩
  intro K _ _ χ hχ hk φ n hn
  obtain ⟨-, -, surj, hker, -⟩ := latticeGroup k G L Q q hq
  obtain ⟨ξ, rfl, hξ⟩ := descend_char (geometricHom k G Q q) surj (projection_frob k G Q q)
    χ hχ (hker.le.trans hk)
  let τ : Equiv.Perm _ := pointFrobenius k Y
  let c (p : ℕ) (i) := Nat.card (FixedTwist (s i) (τ ^ (n * p)))
  let w (i) := (ξ (s i) : K) / (Nat.card (componentGroup k Q) : K)
  obtain ⟨d, m, hd, hmp, H⟩ := sum_congr φ w c (by simpa only [c, mul_one] using hmod n hn)
  refine ⟨d, m, hd, hmp, ?_⟩
  intro p hp hpm
  have hnp := Nat.mul_pos hn hp.pos
  rw [hm _ hnp K ξ hξ, hm _ hn K ξ hξ, havg _ hnp K ξ hξ, havg _ hn K ξ hξ]
  simpa only [c, mul_one] using H p hp hpm

end Presentation

/-- Finiteness uses the original lattice. To test a character, choose its own
refinement and use proof irrelevance for the new finiteness witness. -/
private theorem mass_congr (k : Type u) [Field k] [Finite k]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    [Group.FG (componentGroup k G)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X) (ha : HasQuasiCompactGeometricStabilizers k G a)
    (hl : HasFiniteTypeLatticeQuotients k G a) :
    ∃ hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n),
      ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k G →* Kˣ)
        (hχ : ∀ g, χ (geometricFrobeniusOnPoints k G.toGrp g) = χ g), IsOfFinOrder χ →
      ∀ (φ : K →ₗ[ℚ] ℚ) (n : ℕ) (hn : 0 < n), ∃ d m : ℕ, 0 < d ∧ 0 < m ∧
        ∀ (p : ℕ) (hp : p.Prime), p ≡ 1 [MOD m] → ∃ z : ℤ,
          (d : ℚ) * (φ (degreeMass k G a χ hχ (n * p) (hf _ (Nat.mul_pos hn hp.pos))) -
            φ (degreeMass k G a χ hχ n (hf _ hn))) = p * (z : ℚ) := by
  have hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n) := by
    obtain ⟨L, Q, q, Y, π, _, _, hq, _, _, hπ⟩ := hl
    exact (lattice_counts.{u, v} k G X a ha L Q q hq Y π hπ).choose
  refine ⟨hf, ?_⟩
  intro K _ _ χ hχ ho
  obtain ⟨L', Q', q', Y', π', _, _, hq', _, _, hπ', hk⟩ := refine_lattice k G X a ha hl χ hχ ho
  obtain ⟨_, h⟩ := lattice_counts.{u, v} k G X a ha L' Q' q' hq' Y' π' hπ'
  exact h K χ hχ hk

/-- If the two values differ by one and coincide at the prime multiple, the
prime divides the product of the two clearing denominators. -/
private theorem prime_dvd {a b c : ℚ} {d e p : ℕ} {z t : ℤ}
    (h : a - b = 1) (ha : (d : ℚ) * (c - a) = p * (z : ℚ))
    (hb : (e : ℚ) * (c - b) = p * (t : ℚ)) : p ∣ d * e := by
  have hd : (d : ℚ) * e = p * ((d : ℚ) * t - (e : ℚ) * z) := by
    calc
      _ = (d : ℚ) * e * (a - b) := by rw [h, mul_one]
      _ = (d : ℚ) * (e * (c - b)) - (e : ℚ) * (d * (c - a)) := by ring
      _ = _ := by rw [ha, hb]; ring
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(d : ℤ) * t - (e : ℤ) * z, ?_⟩
  rw [Nat.cast_mul]
  exact_mod_cast hd

end LatticeComparison

open LatticeComparison

/-- Forgetting separatedness of the space quotient. -/
theorem HasFiniteLatticeQuotients.finiteType {k : Type u} [Field k]
    {G : CommGroupScheme (Spec (.of k))} {X : Over (Spec (.of k))} {a : SchemeAction G.toGrp X}
    (h : HasFiniteLatticeQuotients k G a) : HasFiniteTypeLatticeQuotients k G a := by
  obtain ⟨L, Q, q, Y, π, h1, h2, h3, h4, h5, -, h6⟩ := h
  exact ⟨L, Q, q, Y, π, h1, h2, h3, h4, h5, h6⟩

/-- Equality of normalized character masses in all sufficiently large degrees
implies equality in every positive degree, for represented finite type lattice
quotients and coefficients in any field of characteristic zero. -/
theorem degreeMassComparison (k : Type u) [Field k] [Finite k]
    (G G' : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    [LocallyOfFiniteType G'.X.hom] [Group.FG (componentGroup k G')]
    (X X' : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType X'.hom]
    (a : SchemeAction G.toGrp X) (a' : SchemeAction G'.toGrp X')
    (ha : HasQuasiCompactGeometricStabilizers k G a) (hl : HasFiniteTypeLatticeQuotients k G a)
    (ha' : HasQuasiCompactGeometricStabilizers k G' a')
    (hl' : HasFiniteTypeLatticeQuotients k G' a') :
    ∃ (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n))
      (hf' : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G' a' n)),
      ∀ (K : Type v) [Field K] [CharZero K]
        (χ : geometricPoints k G →* Kˣ) (χ' : geometricPoints k G' →* Kˣ)
        (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
        (hχ' : ∀ p, χ' (geometricFrobeniusOnPoints k G'.toGrp p) = χ' p),
        IsOfFinOrder χ → IsOfFinOrder χ' →
        ∀ N : ℕ, (∀ (n : ℕ) (hn : 0 < n), N ≤ n →
          degreeMass k G a χ hχ n (hf n hn) = degreeMass k G' a' χ' hχ' n (hf' n hn)) →
        ∀ (n : ℕ) (hn : 0 < n),
          degreeMass k G a χ hχ n (hf n hn) = degreeMass k G' a' χ' hχ' n (hf' n hn) := by
  obtain ⟨hf, h⟩ := mass_congr.{u, v} k G X a ha hl
  obtain ⟨hf', h'⟩ := mass_congr.{u, v} k G' X' a' ha' hl'
  refine ⟨hf, hf', ?_⟩
  intro K _ _ χ χ' hχ hχ' ho ho' N heq n hn
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr hne)
  rw [map_sub] at hφ
  obtain ⟨d, m, hd, hm, H⟩ := h K χ hχ ho φ n hn
  obtain ⟨e, r, he, hr, H'⟩ := h' K χ' hχ' ho' φ n hn
  obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max N (d * e))
    (Nat.mul_pos hm hr).ne'
  obtain ⟨z, hz⟩ := H p hp (hmod.of_dvd (dvd_mul_right m r))
  obtain ⟨t, ht⟩ := H' p hp (hmod.of_dvd (dvd_mul_left r m))
  have hN : N ≤ n * p := (le_max_left N _).trans (hgt.le.trans (Nat.le_mul_of_pos_left p hn))
  rw [heq _ (Nat.mul_pos hn hp.pos) hN] at hz
  exact (not_le_of_gt ((le_max_right N _).trans_lt hgt))
    (Nat.le_of_dvd (Nat.mul_pos hd he) (prime_dvd hφ hz ht))

/-- Equality of normalized character masses in all sufficiently large degrees
implies equality in every positive degree. -/
theorem latticeComparison : LatticeComparisonStatement.{u, v} := by
  intro ℓ _ k _ _ _ _ _ _ G G' _ _ _ _ X X' _ _ a a' ha hl ha' hl' σ σ'
  obtain ⟨hf, hf', h⟩ :=
    degreeMassComparison.{u, v} k G G' X X' a a' ha hl.finiteType ha' hl'.finiteType
  refine ⟨hf, hf', ?_⟩
  intro K _ eK
  have : CharZero K := eK.symm.toRingHom.charZero
  exact h K

end Langlands.Ngo.Counting
