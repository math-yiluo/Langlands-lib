import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeSupport

/-! # Finite Hecke support and convolution at a split level -/

noncomputable section

set_option autoImplicit false

open Filter
open Langlands.Global Langlands.Shimura.LevelHecke Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Induction

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
variable (σ : AlgebraInvolution ℚ A) (J : CompactOpenLevel σ.FiniteAdelicPoints)

/-- For a fixed finite set of adelic representatives, their local components lie in the
local image of the level outside finitely many rational primes. -/
theorem exists_finiteLocalSupport (s : Finset σ.FiniteAdelicPoints) :
    ∃ S : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ∀ g ∈ s,
      σ.finiteLocalMap (rationalPrimePlace p) g ∈
        J.subgroup.map (σ.finiteLocalMap (rationalPrimePlace p)).toMonoidHom := by
  classical
  have h : ∀ᶠ v : FinitePlace ℚ in cofinite, ∀ g ∈ s,
      σ.finiteLocalMap v g ∈ J.subgroup.map (σ.finiteLocalMap v).toMonoidHom :=
    s.eventually_all.mpr fun g _ => σ.eventually_finiteLocalMap_mem_map J.openSubgroup g
  rw [eventually_cofinite] at h
  let residue : FinitePlace ℚ → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v).1
  refine ⟨h.toFinset.image residue, ?_⟩
  intro p hp hS
  have hv : rationalPrimePlace p ∉ h.toFinset := by
    intro hv
    apply hS
    refine Finset.mem_image.mpr ⟨rationalPrimePlace p, hv, ?_⟩
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp.out⟩)
  simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hv

variable (p : ℕ) [Fact p.Prime]
variable {Lp : Subgroup (σ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
variable {Kaway : Subgroup (σ.PrimeToPoints p)}
variable {R : Type*} [CommRing R]

/-- Restrict a finite adelic Hecke function to the slice with trivial `p`-component.
For a split level and local support in `Lp`, this is the away-from-`p` factor. -/
def awayHeckeTest (h : LevelHeckeAlgebra R J.subgroup) (x : σ.PrimeToPoints p) : R :=
  h.1 ((localSplit p σ).symm (1, x) : σ.FiniteAdelicPoints ⧸ J.subgroup)

variable (hsplit : J.subgroup.map (σ.finiteAdelicPointsSplit p
    (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
  (Lp.comap (σ.dividingLocalMap p
    ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)

include hsplit

private theorem mem_level_iff (y : σ.FiniteAdelicPoints) :
    y ∈ J.subgroup ↔ (localSplit p σ y).1 ∈ Lp ∧ (localSplit p σ y).2 ∈ Kaway := by
  let e := σ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
  have hy : y ∈ J.subgroup ↔ e y ∈ J.subgroup.map e.toMulEquiv.toMonoidHom := by
    exact (Subgroup.mem_map_iff_mem e.injective).symm
  rw [hy, show e = σ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero from rfl, hsplit]
  simp only [Subgroup.mem_prod, Subgroup.mem_comap, localSplit_apply, dividingLocalEquiv_apply]
  rfl

variable {k : Type*} [CommRing k] [Algebra k R]

/-- The fixed sum of double cosets is supported on elements with local component in `Lp`
whenever this holds for its representatives and the level has components `Lp` and `Kaway`. -/
theorem levelHeckeCombination_mem_localLevel (s : Finset σ.FiniteAdelicPoints)
    (c : σ.FiniteAdelicPoints → k)
    (hs : ∀ g ∈ s, σ.finiteLocalMap (rationalPrimePlace p) g ∈
      J.subgroup.map (σ.finiteLocalMap (rationalPrimePlace p)).toMonoidHom)
    (y : σ.FiniteAdelicPoints)
    (hy : (levelHeckeCombination J R s c).1 (y : σ.FiniteAdelicPoints ⧸ J.subgroup) ≠ 0) :
    (localSplit p σ y).1 ∈ Lp := by
  classical
  by_contra hyₚ
  apply hy
  let q : σ.FiniteAdelicPoints ⧸ J.subgroup := y
  let ev : LevelHeckeAlgebra R J.subgroup →ₗ[R] R :=
    (Finsupp.lapply q).comp ((fixedVectors (permRep R J.subgroup) J.subgroup).subtype.comp
      (LevelHeckeAlgebra.ofHeckeSpace J.subgroup).symm.toLinearMap)
  change ev (levelHeckeCombination J R s c) = 0
  rw [levelHeckeCombination, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  rw [map_smul]
  suffices ev (doubleCoset J g) = 0 by rw [this, smul_zero]
  change (heckeElement R J J g : _ →₀ R) q = 0
  rw [heckeElement_apply, ite_eq_right]
  intro hq
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp
    ((mk_mem_orbit_iff J.subgroup J.subgroup g y).mp hq)
  have hgₚ : (localSplit p σ g).1 ∈ Lp := by
    change (localSplit p σ g).1 ∈ (Lp : Set _)
    rw [coe_eq_image_localSplit_fst p σ hsplit]
    obtain ⟨d, hd, he⟩ := Subgroup.mem_map.mp (hs g hg)
    refine ⟨d, hd, ?_⟩
    change (localSplit p σ d).1 = (localSplit p σ g).1
    rw [localSplit_apply_fst, localSplit_apply_fst]
    exact he
  apply hyₚ
  simpa only [map_mul, Prod.fst_mul] using Lp.mul_mem
    (Lp.mul_mem ((mem_level_iff σ J p hsplit a).mp ha).1 hgₚ)
    ((mem_level_iff σ J p hsplit b).mp hb).1

/-- If `h` has local support in `Lp`, convolution with the function `f ⊗ 1_{Kaway}` is
`h^p ⊗ f`, where `h^p` is obtained by evaluating `h` on the slice with local coordinate `1`. -/
theorem heckeConvolution_splitLocalTest (ι : R →+* ℂ)
    (h : LevelHeckeAlgebra R J.subgroup) (f : LevelHeckeAlgebra ℚ Lp)
    (hh : ∀ y : σ.FiniteAdelicPoints, h.1 (y : σ.FiniteAdelicPoints ⧸ J.subgroup) ≠ 0 →
      (localSplit p σ y).1 ∈ Lp)
    (x : σ.FiniteAdelicPoints) :
    heckeConvolution ι h (splitLocalTest σ p Kaway f) x =
      ι (awayHeckeTest σ J p h (localSplit p σ x).2) *
        (f.1 ((localSplit p σ x).1 : _ ⧸ Lp) : ℂ) := by
  classical
  let e := localSplit p σ
  let y := e.symm (1, (e x).2)
  let q₀ : σ.FiniteAdelicPoints ⧸ J.subgroup := y
  have hy : e y = (1, (e x).2) := e.apply_symm_apply _
  have coord (q : σ.FiniteAdelicPoints ⧸ J.subgroup) :
      e (q.out⁻¹ * x) = ((e q.out).1⁻¹ * (e x).1, (e q.out).2⁻¹ * (e x).2) := by
    rw [map_mul, map_inv]
    rfl
  have hcoset (q : σ.FiniteAdelicPoints ⧸ J.subgroup) :
      q = q₀ ↔ (e q.out).1 ∈ Lp ∧ (e q.out).2⁻¹ * (e x).2 ∈ Kaway := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [show (QuotientGroup.mk q.out : σ.FiniteAdelicPoints ⧸ J.subgroup) = q₀ ↔
        q.out⁻¹ * y ∈ J.subgroup from QuotientGroup.eq,
      mem_level_iff σ J p hsplit, ← show e = localSplit p σ from rfl, map_mul, map_inv, hy]
    simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, mul_one,
      Subgroup.inv_mem_iff]
  rw [heckeConvolution, awayHeckeTest, Finsupp.sum, Finset.sum_eq_single q₀]
  · have hq := (hcoset q₀).mp rfl
    have hf := apply_smul_of_mem_fixedVectors f.property ⟨_, Lp.inv_mem hq.1⟩
      ((e x).1 : _ ⧸ Lp)
    have hf' : f.1 ((e q₀.out).1⁻¹ * (e x).1 : _ ⧸ Lp) = f.1 ((e x).1 : _ ⧸ Lp) := by
      simpa only [Subgroup.smul_def, Subgroup.coe_mk, MulAction.Quotient.smul_mk,
        smul_eq_mul] using hf
    simp only [splitLocalTest, ← show e = localSplit p σ from rfl, coord,
      Set.indicator_of_mem hq.2, hf', mul_one, q₀, y]
  · intro q hq hne
    have hqₚ := hh q.out (by simpa only [QuotientGroup.out_eq'] using Finsupp.mem_support_iff.mp hq)
    have hqaway : (e q.out).2⁻¹ * (e x).2 ∉ Kaway := fun hmem =>
      hne ((hcoset q).mpr ⟨hqₚ, hmem⟩)
    simp only [splitLocalTest, ← show e = localSplit p σ from rfl, coord,
      Set.indicator_of_notMem hqaway, mul_zero]
  · intro hq
    have hz : h.1 q₀ = 0 := Finsupp.notMem_support_iff.mp hq
    rw [hz, map_zero, zero_mul]

end Langlands.Shimura.KottwitzGlobal
