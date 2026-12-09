import Langlands.AbelianScheme.Tate.GeometricAdelicRankProof
import Langlands.AbelianScheme.Tate.RestrictedProductProof
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-! # Bounds for lattices in the rational away Tate module -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.Tate

open Global
open TateTwist.Divisibility (AwayPrime)
open PrimeToRationalProfiniteIntegerAdeleComparison (integralEquiv rationalEquiv)

local notation "A₀" p => primeToIntegralFiniteAdeles p
local notation "A₁" p => PrimeToFiniteAdeles p

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S)
    {p : ℕ} {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

/-- Restriction of the rational away Tate action to integral away adeles. -/
@[instance_reducible] def primeToIntegralFiniteAdeleModule :
    Module (A₀ p) (RationalAway G T p) :=
  letI := primeToFiniteAdeleModule G T hAway
  Module.compHom _ (A₀ p).subtype

private theorem integralScalar_smul_toRational (a : A₀ p) (x : Away G T p) :
    letI := primeToIntegralFiniteAdeleModule G T hAway
    a • toRational G T (fun n => n.Coprime p) x =
      toRational G T (fun n => n.Coprime p) ((integralEquiv hAway).symm a • x) := by
  change primeToFiniteAdeleAction G T hAway (a : A₁ p) (1 ⊗ₜ[ℤ] x) =
    1 ⊗ₜ[ℤ] ((integralEquiv hAway).symm a • x)
  simpa only [RingEquiv.apply_symm_apply] using
    primeToFiniteAdeleAction_integral_tmul G T hAway ((integralEquiv hAway).symm a) 1 x

/-- The image of the actual integral away Tate limit in its rationalization. -/
def awayIntegralImage :
    letI := primeToIntegralFiniteAdeleModule G T hAway
    Submodule (A₀ p) (RationalAway G T p) :=
  letI := primeToIntegralFiniteAdeleModule G T hAway
  { (toRational G T (fun n => n.Coprime p)).range.toAddSubgroup with
    smul_mem' := by
      rintro a _ ⟨x, rfl⟩
      exact ⟨(integralEquiv hAway).symm a • x,
        (integralScalar_smul_toRational G T hAway a x).symm⟩ }

@[simp] theorem mem_awayIntegralImage (w : RationalAway G T p) :
    w ∈ awayIntegralImage G T hAway ↔
      ∃ x : Away G T p, toRational G T (fun n => n.Coprime p) x = w := Iff.rfl

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

private theorem primeToIntegralFiniteAdeles_isUnit
    (comparison : PrimeToRationalProfiniteIntegerAdeleComparison h p) :
    IsUnit (p : A₀ p) := by
  have hu : IsUnit (p : ∀ q : AwayPrime p, PadicInt q.val.val) := by
    refine Pi.isUnit_iff.mpr (fun q => ?_)
    exact PrimeAdic.isUnit_natCast_of_not_dvd q.val.val
      ((Nat.Prime.coprime_iff_not_dvd q.val.property).mp q.property)
  let e := (TateAdelicRank.awayScalarEquiv p).symm.trans (integralEquiv comparison)
  simpa only [map_natCast] using hu.map e.toRingHom

private theorem ordCompl_nsmul_mem {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (hp : IsUnit (p : R)) {L : Submodule R M} {x : M}
    (hx : n • x ∈ L) :
    (ordCompl[p] n) • x ∈ L := by
  obtain ⟨u, hu⟩ := hp.pow (n.factorization p)
  have hmul : (u : R) • ((ordCompl[p] n) • x) = n • x := by
    rw [hu, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← mul_smul,
      Nat.ordProj_mul_ordCompl_eq_self]
  have hmem := L.smul_mem (↑u⁻¹ : R) (hmul.symm ▸ hx)
  rwa [smul_smul, Units.inv_mul, one_smul] at hmem

private theorem exists_nsmul_mem_integralAdeles
    (comparison : PrimeToRationalProfiniteIntegerAdeleComparison h p) (a : A₁ p) :
    ∃ n : ℕ, 0 < n ∧ n • a ∈ A₀ p := by
  let f := TensorProduct.mk ℤ ℚ (PrimeToProfiniteIntegerRing p) 1
  let : IsLocalizedModule (nonZeroDivisors ℤ) f :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  obtain ⟨d, b, hb⟩ := IsLocalizedModule.exists_integer_multiple
    (nonZeroDivisors ℤ) f ((rationalEquiv comparison).symm a)
  have hcast : ((integralEquiv comparison b : A₀ p) : A₁ p) = (d : ℤ) • a := by
    simpa [f] using congrArg (rationalEquiv comparison) hb
  have hmem : (d : ℤ) • a ∈ A₀ p := hcast ▸ (integralEquiv comparison b).property
  have hd : (d : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  cases hz : (d : ℤ) with
  | ofNat n =>
    exact ⟨n, Nat.pos_of_ne_zero (fun he => hd (by simp [hz, he])),
      by simpa only [hz, Int.ofNat_eq_natCast, natCast_zsmul] using hmem⟩
  | negSucc n =>
    exact ⟨n + 1, Nat.succ_pos _, by
      simpa only [hz, negSucc_zsmul, neg_neg] using (A₀ p).neg_mem hmem⟩

private theorem exists_common_nsmul_mem {J M : Type*} [Fintype J]
    [AddCommGroup M] (L : AddSubgroup M) (x : J → M)
    (hx : ∀ i, ∃ n : ℕ, 0 < n ∧ n • x i ∈ L) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, n • x i ∈ L := by
  classical
  choose n hn hmem using hx
  refine ⟨∏ i, n i, Finset.prod_pos (fun i _ => hn i), fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [hk, mul_comm, mul_smul]
  exact L.nsmul_mem (hmem i) k

private theorem nsmul_mem_of_mem_span {J R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {L : Submodule R M} {v : J → M} {n : ℕ}
    (hn : ∀ i, n • v i ∈ L) {x : M} (hx : x ∈ Submodule.span R (Set.range v)) :
    n • x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hn i
  | zero =>
    rw [smul_zero]
    exact L.zero_mem
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact L.add_mem hx hy
  | smul a x _ hx =>
    rw [smul_comm n a]
    exact L.smul_mem _ hx

/-- One prime-to-`p` index bounds the span of a finite rational adelic basis
and the actual integral Tate image in both directions. -/
theorem exists_primeTo_lattice_bounds [Fact p.Prime]
    {J : Type*} [Fintype J] (A : AbelianScheme S) (g : ℕ) (hdim : A.HasRelativeDimension g)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    (hunit : ∀ n : ℕ, 0 < n → n.Coprime p → IsUnit (n : Γ(S, ⊤)))
    (b : letI := primeToFiniteAdeleModule A.toGrp (Over.mk s) hAway
      Module.Basis J (A₁ p) (RationalAway A.toGrp (Over.mk s) p)) :
    letI := primeToIntegralFiniteAdeleModule A.toGrp (Over.mk s) hAway
    let L := Submodule.span (A₀ p) (Set.range b)
    ∃ n : Index (fun n => n.Coprime p),
      (∀ x : Away A.toGrp (Over.mk s) p,
        n.val • toRational A.toGrp (Over.mk s) (fun n => n.Coprime p) x ∈ L) ∧
      (∀ w ∈ L, ∃ x : Away A.toGrp (Over.mk s) p,
        toRational A.toGrp (Over.mk s) (fun n => n.Coprime p) x = n.val • w) := by
  classical
  let T := Over.mk s
  let := primeToFiniteAdeleModule A.toGrp T hAway
  let := primeToIntegralFiniteAdeleModule A.toGrp T hAway
  let L := Submodule.span (A₀ p) (Set.range b)
  let I := awayIntegralImage A.toGrp T hAway
  let f := toRational A.toGrp T (fun n => n.Coprime p)
  let c := (Pi.basisFun (PrimeToProfiniteIntegerRing p) (Fin (2 * g))).map
    (TateAdelicRank.geometricAwayIntegral A g hdim s p hunit)
  let v (i : Fin (2 * g)) := f (c i)
  let coeff (ij : Fin (2 * g) × J) := b.repr (v ij.1) ij.2
  obtain ⟨N, hN, hcoeff⟩ := exists_common_nsmul_mem (A₀ p).toAddSubgroup coeff
    (fun ij => exists_nsmul_mem_integralAdeles hAway (coeff ij))
  have hgen (i : Fin (2 * g)) : N • v i ∈ L := by
    rw [← b.sum_repr (v i), Finset.smul_sum]
    refine L.sum_mem fun j _ => ?_
    change N • (coeff (i, j) • b j) ∈ L
    rw [← smul_assoc]
    exact L.smul_mem (⟨N • coeff (i, j), hcoeff (i, j)⟩ : A₀ p)
      (Submodule.subset_span (Set.mem_range_self j))
  have hspan (x : Away A.toGrp T p) : f x ∈ Submodule.span (A₀ p) (Set.range v) := by
    rw [← c.sum_repr x, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    let a := integralEquiv hAway (c.repr x i)
    have ha : a • v i = f (c.repr x i • c i) := by
      simpa only [a, v, f, RingEquiv.symm_apply_apply] using
        integralScalar_smul_toRational A.toGrp T hAway a (c i)
    rw [← ha]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))
  have clear (i : J) : ∃ n : ℕ, 0 < n ∧ n • b i ∈ I := by
    obtain ⟨n, hn, x, hx⟩ := PrimeComparison.exists_nsmul_eq_toRational
      A.toGrp T (fun n => n.Coprime p) (b i)
    exact ⟨n, hn, x, hx.symm⟩
  obtain ⟨M, hM, hMgen⟩ := exists_common_nsmul_mem I.toAddSubgroup b clear
  have hn : 0 < N * M := Nat.mul_pos hN hM
  have hp := Fact.out (p := p.Prime)
  have hpunit := primeToIntegralFiniteAdeles_isUnit hAway
  refine ⟨⟨ordCompl[p] (N * M), Nat.ordCompl_pos p hn.ne',
    (Nat.coprime_ordCompl hp hn.ne').symm⟩, ?_, ?_⟩
  · intro x
    apply ordCompl_nsmul_mem hpunit
    rw [mul_comm, mul_smul]
    exact L.nsmul_mem (nsmul_mem_of_mem_span hgen (hspan x)) M
  · intro w hw
    apply (mem_awayIntegralImage A.toGrp T hAway _).mp
    apply ordCompl_nsmul_mem hpunit
    rw [mul_smul]
    exact I.nsmul_mem (nsmul_mem_of_mem_span hMgen hw) N

#print axioms mem_awayIntegralImage
#print axioms exists_primeTo_lattice_bounds

end Langlands.GroupScheme.Tate
