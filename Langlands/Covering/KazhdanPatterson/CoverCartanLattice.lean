import Langlands.Covering.KazhdanPatterson.CoverIwahoriContraction
import Langlands.Group.GL.CartanProof
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Geometric.WeylUniquenessProof
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # The lattice of central fundamental elements of a local cover of `GL_{s+1}` -/

noncomputable section

open Filter Topology

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

section Commutation

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The `n`-th power of an element of the cover commutes with every element whose projection
commutes with its projection: the commutator lies in the central kernel, which is killed by
`n`. -/
theorem pow_commute_of_commute_projection {w m : σ.Extension}
    (h : Commute (projection σ w) (projection σ m)) : Commute (w ^ n) m := by
  have hker : projection σ ⁅w, m⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact h
  have hc : ⁅w, m⁆ ∈ Subgroup.center σ.Extension := σ.ker_projection_le_center hker
  have hp : ⁅w, m⁆ ^ n = 1 :=
    σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hker
  exact pow_mul_eq_mul_pow_of_commutator_mem_center n hc hp

end Commutation

section Homs

set_option backward.isDefEq.respectTransparency false in
/-- Two monoid homomorphisms from `Multiplicative (ι → ℕ)` agree once they agree on the
coordinate generators. -/
theorem mnatPi_hom_ext {ι M : Type*} [Fintype ι] [DecidableEq ι] [Monoid M]
    {f g : Multiplicative (ι → ℕ) →* M}
    (h : ∀ i, f (Multiplicative.ofAdd (Pi.single i 1)) =
      g (Multiplicative.ofAdd (Pi.single i 1))) : f = g := by
  refine MonoidHom.ext fun q => ?_
  have hq : q = Finset.univ.noncommProd
      (fun i => (Multiplicative.ofAdd (Pi.single i 1 : ι → ℕ)) ^ (Multiplicative.toAdd q i))
      (by intro _ _ _ _ _; exact Commute.all _ _) := by
    rw [Finset.noncommProd_eq_prod]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    simp only [toAdd_pow, toAdd_ofAdd]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hq, Finset.map_noncommProd, Finset.map_noncommProd]
  apply Finset.noncommProd_congr rfl
  intro i _
  rw [map_pow, map_pow, h i]

end Homs

section Lattice

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)) (ϖ : Fˣ)

/-- The exponents of the fundamental coweight attached to the simple root `a`: one on the
coordinates up to `a`, zero after it. -/
def fundamentalExponent (a : Fin s) : Fin (s + 1) → ℤ :=
  fun p => if p.val ≤ a.val then 1 else 0

omit [Field F] in
theorem torus_add {F : Type u} [Field F] {m : ℕ} (ϖ : Fˣ) (x y : Fin m → ℤ) :
    GeneralLinear.Iwasawa.torus ϖ (x + y) =
      GeneralLinear.Iwasawa.torus ϖ x * GeneralLinear.Iwasawa.torus ϖ y := by
  unfold GeneralLinear.Iwasawa.torus
  rw [← map_mul]
  congr 1
  funext i
  simp [zpow_add]

omit [Field F] in
theorem torus_zero {F : Type u} [Field F] {m : ℕ} (ϖ : Fˣ) :
    GeneralLinear.Iwasawa.torus ϖ (0 : Fin m → ℤ) = 1 := by
  have h := torus_add ϖ (0 : Fin m → ℤ) 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

omit [Field F] in
theorem torus_pow {F : Type u} [Field F] {m : ℕ} (ϖ : Fˣ) (x : Fin m → ℤ) (k : ℕ) :
    GeneralLinear.Iwasawa.torus ϖ x ^ k =
      GeneralLinear.Iwasawa.torus ϖ (fun p => (k : ℤ) * x p) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h : (fun p => ((0 : ℕ) : ℤ) * x p) = 0 := by
      funext p
      simp
    rw [h, torus_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← torus_add]
    congr 1
    funext p
    simp only [Pi.add_apply]
    push_cast
    ring

omit [Field F] in
theorem torus_commute {F : Type u} [Field F] {m : ℕ} (ϖ : Fˣ) (x y : Fin m → ℤ) :
    Commute (GeneralLinear.Iwasawa.torus ϖ x) (GeneralLinear.Iwasawa.torus ϖ y) := by
  change _ * _ = _ * _
  rw [← torus_add, ← torus_add, add_comm]

/-- A chosen lift of the fundamental torus element of the simple root `a`. -/
def kpFundamentalLift (a : Fin s) : σ.Extension :=
  Classical.choose (projection_surjective σ
    (GeneralLinear.Iwasawa.torus ϖ (fundamentalExponent a)))

theorem projection_kpFundamentalLift (a : Fin s) :
    projection σ (kpFundamentalLift σ ϖ a) =
      GeneralLinear.Iwasawa.torus ϖ (fundamentalExponent a) :=
  Classical.choose_spec (projection_surjective σ
    (GeneralLinear.Iwasawa.torus ϖ (fundamentalExponent a)))

/-- The `n`-th power of the lift of the fundamental torus element of `a`. It does not depend on
the chosen lift, since the central kernel is killed by `n`. -/
def kpFundamentalCentral (a : Fin s) : σ.Extension :=
  kpFundamentalLift σ ϖ a ^ n

theorem kpFundamentalCentral_commute (a b : Fin s) :
    Commute (kpFundamentalCentral σ ϖ a) (kpFundamentalCentral σ ϖ b) := by
  apply Commute.pow_right
  apply pow_commute_of_commute_projection σ
  rw [projection_kpFundamentalLift, projection_kpFundamentalLift]
  exact torus_commute ϖ _ _

/-- The lattice homomorphism sending the coordinate generator of `a` to the central fundamental
element of `a`. -/
def kpLatticeHom : Multiplicative (Fin s → ℕ) →* σ.Extension :=
  (MonoidHom.noncommPiCoprod (fun a => powersHom σ.Extension (kpFundamentalCentral σ ϖ a))
    (by
      intro a b _ x y
      exact (kpFundamentalCentral_commute σ ϖ a b).pow_pow x.toAdd y.toAdd)).comp
    (MulEquiv.funMultiplicative (Fin s) ℕ).toMonoidHom

set_option backward.isDefEq.respectTransparency false in
theorem kpLatticeHom_single (a : Fin s) :
    kpLatticeHom σ ϖ (Multiplicative.ofAdd (Pi.single a 1)) = kpFundamentalCentral σ ϖ a := by
  classical
  have h : (MulEquiv.funMultiplicative (Fin s) ℕ) (Multiplicative.ofAdd (Pi.single a 1)) =
      Pi.mulSingle a (Multiplicative.ofAdd 1) := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]
  rw [kpLatticeHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
    MonoidHom.noncommPiCoprod_mulSingle, powersHom_apply, toAdd_ofAdd, pow_one]

/-- The integral lattice homomorphism sending the coordinate generator of `a` to the central
fundamental element of `a`. -/
def kpLatticeHomZ : Multiplicative (Fin s → ℤ) →* σ.Extension :=
  (MonoidHom.noncommPiCoprod (fun a => zpowersHom σ.Extension (kpFundamentalCentral σ ϖ a))
    (by
      intro a b _ x y
      exact (kpFundamentalCentral_commute σ ϖ a b).zpow_zpow x.toAdd y.toAdd)).comp
    (MulEquiv.funMultiplicative (Fin s) ℤ).toMonoidHom

set_option backward.isDefEq.respectTransparency false in
theorem kpLatticeHomZ_single (a : Fin s) :
    kpLatticeHomZ σ ϖ (Multiplicative.ofAdd (Pi.single a 1)) = kpFundamentalCentral σ ϖ a := by
  classical
  have h : (MulEquiv.funMultiplicative (Fin s) ℤ) (Multiplicative.ofAdd (Pi.single a 1)) =
      Pi.mulSingle a (Multiplicative.ofAdd 1) := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]
  rw [kpLatticeHomZ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
    MonoidHom.noncommPiCoprod_mulSingle, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- On natural coordinates the integral lattice homomorphism is the lattice homomorphism. -/
theorem kpLatticeHomZ_natCast (q : Fin s → ℕ) :
    kpLatticeHomZ σ ϖ (Multiplicative.ofAdd (fun a => (q a : ℤ))) =
      kpLatticeHom σ ϖ (Multiplicative.ofAdd q) := by
  classical
  let c : Multiplicative (Fin s → ℕ) →* Multiplicative (Fin s → ℤ) :=
    AddMonoidHom.toMultiplicative ((Nat.castAddMonoidHom ℤ).compLeft (Fin s))
  have hcomp : (kpLatticeHomZ σ ϖ).comp c = kpLatticeHom σ ϖ := by
    apply mnatPi_hom_ext
    intro a
    rw [MonoidHom.comp_apply, kpLatticeHom_single]
    have hc : c (Multiplicative.ofAdd (Pi.single a 1)) = Multiplicative.ofAdd (Pi.single a 1) := by
      apply Multiplicative.toAdd.injective
      funext b
      by_cases hb : b = a
      · subst hb
        simp [c]
      · simp [c, hb]
    rw [hc, kpLatticeHomZ_single]
  exact DFunLike.congr_fun hcomp (Multiplicative.ofAdd q)

/-- The projection of the lattice homomorphism is the torus element with exponents `n` times
the corresponding combination of fundamental exponents. -/
theorem projection_kpLatticeHom (q : Fin s → ℕ) :
    projection σ (kpLatticeHom σ ϖ (Multiplicative.ofAdd q)) =
      GeneralLinear.Iwasawa.torus ϖ
        (fun p => (n : ℤ) * ∑ a, (q a : ℤ) * fundamentalExponent a p) := by
  classical
  let T : Multiplicative (Fin s → ℕ) →* GeneralLinear (s + 1) F :=
    { toFun := fun x => GeneralLinear.Iwasawa.torus ϖ
        (fun p => (n : ℤ) * ∑ a, ((Multiplicative.toAdd x a : ℕ) : ℤ) * fundamentalExponent a p)
      map_one' := by
        have h : (fun p => (n : ℤ) * ∑ a, ((Multiplicative.toAdd
            (1 : Multiplicative (Fin s → ℕ)) a : ℕ) : ℤ) * fundamentalExponent a p) = 0 := by
          funext p
          simp
        change GeneralLinear.Iwasawa.torus ϖ _ = 1
        rw [h, torus_zero]
      map_mul' := fun x y => by
        rw [← torus_add]
        congr 1
        funext p
        simp only [toAdd_mul, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
          mul_add] }
  have hhom : (projection σ).comp (kpLatticeHom σ ϖ) = T := by
    apply mnatPi_hom_ext
    intro a
    rw [MonoidHom.comp_apply, kpLatticeHom_single, kpFundamentalCentral, map_pow,
      projection_kpFundamentalLift]
    change _ = GeneralLinear.Iwasawa.torus ϖ _
    rw [torus_pow]
    congr 1
    funext p
    simp [Pi.single_apply]
  exact DFunLike.congr_fun hhom (Multiplicative.ofAdd q)

end Lattice

section Fundamental

variable {F : Type u} [Field F] {s : ℕ} (ϖ : Fˣ)

/-- The two-block shape of the maximal standard parabolic attached to the simple root `a`. -/
abbrev maximalShape (a : Fin s) : GeneralLinear.BlockShape (s + 1) :=
  kpRootShape (s + 1) (Finset.univ.erase a)

theorem maximalShape_cuts (a : Fin s) : (maximalShape a).cuts = {a} := by
  rw [kpRootShape_cuts]
  ext x
  simp

theorem maximalShape_length (a : Fin s) : (maximalShape a).length = 2 := by
  have hc := GeneralLinear.BlockShape.cuts_card (maximalShape a)
  rw [maximalShape_cuts, Finset.card_singleton] at hc
  have hpos : 0 < (maximalShape a).length :=
    Fin.pos (Geometric.blockIndex (maximalShape a) 0)
  omega

/-- The coordinates up to `a` form the first block of the shape of `a`, the others the
second. -/
theorem blockIndex_maximalShape (a : Fin s) (p : Fin (s + 1)) :
    (Geometric.blockIndex (maximalShape a) p).val = if p.val ≤ a.val then 0 else 1 := by
  set B := maximalShape a with hB
  have hlen : B.length = 2 := maximalShape_length a
  have hpos : 0 < B.length := by omega
  have h0 : (Geometric.blockIndex B 0).val = 0 := by
    let p₀ := B.index ⟨0, hpos⟩ ⟨0, B.positive _⟩
    have hp₀ : Geometric.blockIndex B p₀ = ⟨0, hpos⟩ := Geometric.blockIndex_index B _ _
    have hle := Geometric.blockIndex_monotone B (Fin.zero_le p₀)
    rw [hp₀] at hle
    exact Nat.le_zero.mp hle
  have hiff : Geometric.blockIndex B p = Geometric.blockIndex B 0 ↔ p.val ≤ a.val := by
    rw [Geometric.blockIndex_eq_iff_cut_sides, maximalShape_cuts]
    simp
  have hlt := (Geometric.blockIndex B p).isLt
  split_ifs with hp
  · have := congrArg Fin.val (hiff.mpr hp)
    omega
  · have hne : Geometric.blockIndex B p ≠ Geometric.blockIndex B 0 := fun h => hp (hiff.mp h)
    have : (Geometric.blockIndex B p).val ≠ 0 := fun h => hne (Fin.ext (h.trans h0.symm))
    omega

/-- The fundamental torus element of `a` is the block scalar matrix of its shape with entries
`ϖ` and `1`. -/
theorem torus_fundamentalExponent_eq_blockScalar (a : Fin s) :
    GeneralLinear.Iwasawa.torus ϖ (fundamentalExponent a) =
      (maximalShape a).blockScalar F (fun i => ϖ ^ ((maximalShape a).length - 1 - i.val)) := by
  apply Units.ext
  rw [GeneralLinear.Iwasawa.torus_val, GeneralLinear.BlockShape.coe_blockScalar]
  congr 1
  funext p
  have hb := blockIndex_maximalShape a p
  have hlen := maximalShape_length a
  change ((ϖ ^ fundamentalExponent a p : Fˣ) : F) =
    ((ϖ ^ ((maximalShape a).length - 1 - (Geometric.blockIndex (maximalShape a) p).val) : Fˣ) : F)
  unfold fundamentalExponent
  split_ifs at hb ⊢ with hp
  · rw [hb, hlen]
    simp
  · rw [hb, hlen]
    simp

end Fundamental

section CentralFundamental

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (ϖ : Fˣ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpFundamentalLift_eq_blockScalar (a : Fin s) :
    projection σ (kpFundamentalLift σ ϖ a) =
      (maximalShape a).blockScalar F (fun i => ϖ ^ ((maximalShape a).length - 1 - i.val)) := by
  rw [projection_kpFundamentalLift, torus_fundamentalExponent_eq_blockScalar]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpFundamentalCentral (a : Fin s) :
    projection σ (kpFundamentalCentral σ ϖ a) =
      (maximalShape a).blockScalar F
        (fun i => ϖ ^ (((maximalShape a).length - 1 - i.val) * n)) := by
  rw [kpFundamentalCentral, map_pow, projection_kpFundamentalLift_eq_blockScalar, ← map_pow]
  congr 1
  funext i
  simp [pow_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpFundamentalCentral_mem (a : Fin s) :
    kpFundamentalCentral σ ϖ a ∈ kpStandardLevi σ (Finset.univ.erase a) := by
  rw [mem_kpStandardLevi, projection_kpFundamentalCentral]
  exact ((maximalShape a).blockScalarInLevi F _).property

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The central fundamental element of `a` commutes with the covered Levi of `a`. -/
theorem kpFundamentalCentral_commute_of_mem (a : Fin s) {m : σ.Extension}
    (hm : m ∈ kpStandardLevi σ (Finset.univ.erase a)) :
    kpFundamentalCentral σ ϖ a * m = m * kpFundamentalCentral σ ϖ a := by
  apply pow_commute_of_commute_projection σ
  rw [projection_kpFundamentalLift_eq_blockScalar]
  obtain ⟨x, hx⟩ := (mem_kpStandardLevi σ _ m).mp hm
  rw [← hx]
  change (maximalShape a).leviEmbedding F ((maximalShape a).blockScalarLevi F _) *
      (maximalShape a).leviEmbedding F x =
    (maximalShape a).leviEmbedding F x *
      (maximalShape a).leviEmbedding F ((maximalShape a).blockScalarLevi F _)
  rw [← map_mul, ← map_mul, (maximalShape a).blockScalarLevi_commute F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn in
private theorem pos_of_natCast_ne_zero : 0 < n :=
  Nat.pos_of_ne_zero fun h => hn (by simp [h])

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn in
/-- The exponents of the central fundamental element strictly decrease along the two blocks. -/
theorem kpFundamentalCentral_exponent_strictAnti (a : Fin s) :
    ∀ i j : Fin (maximalShape a).length, i < j →
      ((maximalShape a).length - 1 - j.val) * n <
        ((maximalShape a).length - 1 - i.val) * n := by
  intro i j hij
  have hn0 := pos_of_natCast_ne_zero hn
  apply Nat.mul_lt_mul_of_pos_right _ hn0
  have := j.isLt
  have : i.val < j.val := hij
  omega

variable {ϖ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

include hϖ in
/-- The central fundamental element of `a` is an Iwahori contraction of every good lifted level
for the maximal standard parabolic of `a`. -/
theorem IsKPGoodLevel.kpFundamentalCentral_isIwahoriContraction {b : ℕ}
    (h : IsKPGoodLevel σ D hn b) (a : Fin s) :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.IsIwahoriContraction (kpLevelOpenSubgroup σ D b)
      (kpStandardUnipotent σ D hn (Finset.univ.erase a))
      (kpStandardLevi σ (Finset.univ.erase a))
      (kpOppositeBlockSplitting σ hn (Finset.univ.erase a)).range
      (kpFundamentalCentral σ ϖ a) :=
  h.isIwahoriContraction σ D hn hϖ (Finset.univ.erase a) _
    (kpFundamentalCentral_exponent_strictAnti hn a) (projection_kpFundamentalCentral σ ϖ a)
    (kpFundamentalCentral_mem σ ϖ a) (fun _ hm => kpFundamentalCentral_commute_of_mem σ ϖ a hm)

include hϖ in
/-- The central fundamental element of `a` has Iwahori contraction data with arbitrarily small
Levi intersections. -/
theorem hasIwahoriContractionBasisAt_kpFundamentalCentral (a : Fin s) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    Jacquet.HasIwahoriContractionBasisAt
      (kpStandardUnipotent σ D hn (Finset.univ.erase a))
      (kpStandardLevi σ (Finset.univ.erase a))
      (kpOppositeBlockSplitting σ hn (Finset.univ.erase a)).range
      (kpFundamentalCentral σ ϖ a) :=
  hasIwahoriContractionBasisAt_kpStandard σ D hn hϖ (Finset.univ.erase a) _
    (kpFundamentalCentral_exponent_strictAnti hn a) (projection_kpFundamentalCentral σ ϖ a)
    (kpFundamentalCentral_mem σ ϖ a) (fun _ hm => kpFundamentalCentral_commute_of_mem σ ϖ a hm)

end CentralFundamental

section Telescope

/-- Telescoping the gaps of a vector after a coordinate. -/
theorem sum_gaps_fundamental {s : ℕ} (f : Fin (s + 1) → ℤ) (p : Fin (s + 1)) :
    ∑ a : Fin s, (f a.castSucc - f a.succ) * fundamentalExponent a p = f p - f (Fin.last s) := by
  let G : ℕ → ℤ := fun k => f ⟨min k s, by omega⟩
  let H : ℕ → ℤ := fun k => G (max k p.val)
  have hterm : ∀ a : Fin s, (f a.castSucc - f a.succ) * fundamentalExponent a p =
      H a.val - H (a.val + 1) := by
    intro a
    unfold fundamentalExponent
    split_ifs with h
    · have h1 : max a.val p.val = a.val := max_eq_left h
      have h2 : max (a.val + 1) p.val = a.val + 1 := max_eq_left (by omega)
      simp only [H, G, h1, h2, mul_one]
      have e1 : (⟨min a.val s, by omega⟩ : Fin (s + 1)) = a.castSucc := by
        ext
        simp only [Fin.val_castSucc]
        omega
      have e2 : (⟨min (a.val + 1) s, by omega⟩ : Fin (s + 1)) = a.succ := by
        ext
        simp only [Fin.val_succ]
        omega
      rw [e1, e2]
    · have h1 : max a.val p.val = p.val := max_eq_right (by omega)
      have h2 : max (a.val + 1) p.val = p.val := max_eq_right (by omega)
      simp only [H, h1, h2, mul_zero, sub_self]
  rw [Finset.sum_congr rfl (fun a _ => hterm a),
    Fin.sum_univ_eq_sum_range (fun k => H k - H (k + 1)) s, Finset.sum_range_sub']
  have h0 : max 0 p.val = p.val := max_eq_right (Nat.zero_le _)
  have hs : max s p.val = s := max_eq_left (by omega)
  simp only [H, G, h0, hs]
  congr 1
  · congr 1
    ext
    simp only
    omega
  · congr 1
    ext
    simp

end Telescope

section Cartan

theorem torus_neg {F : Type u} [Field F] {m : ℕ} (ϖ : Fˣ) (x : Fin m → ℤ) :
    GeneralLinear.Iwasawa.torus ϖ (-x) = (GeneralLinear.Iwasawa.torus ϖ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← torus_add, neg_add_cancel, torus_zero])

theorem torus_zpow {F : Type u} [Field F] {m : ℕ} (ϖ : Fˣ) (x : Fin m → ℤ) (k : ℤ) :
    GeneralLinear.Iwasawa.torus ϖ x ^ k =
      GeneralLinear.Iwasawa.torus ϖ (fun p => k * x p) := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, torus_pow]
  · rw [zpow_neg, zpow_natCast, torus_pow, ← torus_neg]
    congr 1
    funext p
    simp [neg_mul]

/-- Scalar torus elements are central. -/
theorem torus_const_commute {F : Type u} [Field F] {m : ℕ} (ϖ : Fˣ) (c : ℤ)
    (g : GeneralLinear m F) : Commute (GeneralLinear.Iwasawa.torus ϖ (fun _ => c)) g := by
  show _ * _ = _ * _
  apply Units.ext
  ext i j
  simp [GeneralLinear.Iwasawa.torus_val, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)) (ϖ : Fˣ)

/-- The preimage in the cover of the integral matrices. -/
def kpIntegralSubgroup : Subgroup σ.Extension :=
  (GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) (s + 1)).comap (projection σ)

/-- The `n`-th power of a lift of the scalar matrix `ϖ`. -/
def kpScalarCentral : σ.Extension :=
  Classical.choose (projection_surjective σ
    (GeneralLinear.Iwasawa.torus ϖ (fun _ : Fin (s + 1) => (1 : ℤ)))) ^ n

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpScalarCentral :
    projection σ (kpScalarCentral σ ϖ) =
      GeneralLinear.Iwasawa.torus ϖ (fun _ : Fin (s + 1) => (n : ℤ)) := by
  rw [kpScalarCentral, map_pow, Classical.choose_spec (projection_surjective σ _), torus_pow]
  congr 1
  funext p
  simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpScalarCentral_mem_center : kpScalarCentral σ ϖ ∈ Subgroup.center σ.Extension := by
  rw [Subgroup.mem_center_iff]
  intro m
  refine (pow_commute_of_commute_projection σ ?_).eq.symm
  rw [Classical.choose_spec (projection_surjective σ _)]
  exact torus_const_commute ϖ 1 _

/-- The torus exponents attached to a residue datum. -/
def residueExponent (x : Fin n × (Fin s → Fin n)) : Fin (s + 1) → ℤ :=
  fun p => ((x.1 : ℕ) : ℤ) + ∑ a, ((x.2 a : ℕ) : ℤ) * fundamentalExponent a p

/-- A chosen lift of the torus element of a residue datum. -/
def kpResidueLift (x : Fin n × (Fin s → Fin n)) : σ.Extension :=
  Classical.choose (projection_surjective σ (GeneralLinear.Iwasawa.torus ϖ (residueExponent x)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpResidueLift (x : Fin n × (Fin s → Fin n)) :
    projection σ (kpResidueLift σ ϖ x) = GeneralLinear.Iwasawa.torus ϖ (residueExponent x) :=
  Classical.choose_spec (projection_surjective σ _)

variable (hn : (n : F) ≠ 0) {ϖ}
  (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn hϖ in
/-- The lifted Cartan decomposition: every element of the cover is a product of an element of
the integral preimage, a lattice element, one of finitely many residue lifts, another element of
the integral preimage, and a central element. -/
theorem exists_kpCartanCover :
    ∃ T : Set σ.Extension, T.Finite ∧ ∀ g : σ.Extension, ∃ q : Fin s → ℕ,
      ∃ k₁ ∈ kpIntegralSubgroup σ, ∃ t ∈ T, ∃ k₂ ∈ kpIntegralSubgroup σ,
        ∃ z ∈ Subgroup.center σ.Extension,
          g = k₁ * kpLatticeHom σ ϖ (Multiplicative.ofAdd q) * t * k₂ * z := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  refine ⟨Set.range (kpResidueLift σ ϖ), Set.finite_range _, fun g => ?_⟩
  obtain ⟨lam, ⟨hlam, k₁, hk₁, k₂, hk₂, hfact⟩, -⟩ :=
    GeneralLinear.Cartan.cartanDecomposition F (ValuativeRel.ValueGroupWithZero F)
      (ValuativeRel.valuation F) ϖ hϖ (s + 1) (projection σ g)
  let m : Fin s → ℕ := fun a => (lam a.castSucc - lam a.succ).toNat
  have hm : ∀ a, ((m a : ℕ) : ℤ) = lam a.castSucc - lam a.succ := fun a =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (hlam (Fin.castSucc_le_succ a)))
  let q : Fin s → ℕ := fun a => m a / n
  let r : Fin s → Fin n := fun a => ⟨m a % n, Nat.mod_lt _ hn0⟩
  let L : ℤ := lam (Fin.last s)
  have hLnn : 0 ≤ L % (n : ℤ) := Int.emod_nonneg L (by exact_mod_cast hn0.ne')
  have hLlt : L % (n : ℤ) < n := Int.emod_lt_of_pos L (by exact_mod_cast hn0)
  let q' : ℤ := L / n
  let r' : Fin n := ⟨(L % (n : ℤ)).toNat, by omega⟩
  let A : Fin (s + 1) → ℤ := fun p => (n : ℤ) * ∑ a, (q a : ℤ) * fundamentalExponent a p
  let S : Fin (s + 1) → ℤ := fun _ => (n : ℤ) * q'
  have hexp : lam = A + residueExponent (r', r) + S := by
    funext p
    have htel := sum_gaps_fundamental lam p
    have h1 : ∑ a, (lam a.castSucc - lam a.succ) * fundamentalExponent a p =
        (n : ℤ) * ∑ a, (q a : ℤ) * fundamentalExponent a p +
          ∑ a, ((r a : ℕ) : ℤ) * fundamentalExponent a p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← hm a]
      have hdm : (m a : ℤ) = (n : ℤ) * (q a : ℤ) + ((r a : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod (m a) n).symm
      rw [hdm]
      ring
    have hL : L = (n : ℤ) * q' + ((r' : ℕ) : ℤ) := by
      change L = (n : ℤ) * (L / n) + ((L % (n : ℤ)).toNat : ℤ)
      rw [Int.toNat_of_nonneg hLnn]
      exact (Int.mul_ediv_add_emod L n).symm
    rw [h1] at htel
    simp only [Pi.add_apply, A, S, residueExponent]
    linear_combination (-1 : ℤ) * htel + hL
  obtain ⟨l₁, hl₁⟩ := projection_surjective σ k₁
  obtain ⟨l₂, hl₂⟩ := projection_surjective σ k₂
  let τq := kpLatticeHom σ ϖ (Multiplicative.ofAdd q)
  let t := kpResidueLift σ ϖ (r', r)
  let z := (l₁ * τq * t * l₂)⁻¹ * g
  refine ⟨q, l₁, ?_, t, ⟨(r', r), rfl⟩, l₂, ?_, z, ?_, ?_⟩
  · exact Subgroup.mem_comap.mpr (by rw [hl₁]; exact hk₁)
  · exact Subgroup.mem_comap.mpr (by rw [hl₂]; exact hk₂)
  · have hz : projection σ z = GeneralLinear.Iwasawa.torus ϖ S := by
      have hτ : projection σ τq = GeneralLinear.Iwasawa.torus ϖ A := projection_kpLatticeHom σ ϖ q
      change projection σ ((l₁ * τq * t * l₂)⁻¹ * g) = _
      rw [map_mul, map_inv, map_mul, map_mul, map_mul, hl₁, hl₂, hτ, projection_kpResidueLift,
        hfact, hexp, torus_add, torus_add]
      have hc : GeneralLinear.Iwasawa.torus ϖ S * k₂ = k₂ * GeneralLinear.Iwasawa.torus ϖ S :=
        torus_const_commute ϖ ((n : ℤ) * q') k₂
      rw [mul_assoc k₁ _ k₂, mul_assoc (_ * _) (GeneralLinear.Iwasawa.torus ϖ S) k₂, hc]
      group
    let c := z * (kpScalarCentral σ ϖ ^ q')⁻¹
    have hc : projection σ c = 1 := by
      change projection σ (z * (kpScalarCentral σ ϖ ^ q')⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, hz, projection_kpScalarCentral, torus_zpow]
      have : (fun p : Fin (s + 1) => q' * (n : ℤ)) = S := by
        funext p
        simp only [S]
        ring
      rw [this, mul_inv_cancel]
    have hcz : z = c * kpScalarCentral σ ϖ ^ q' := by
      simp only [c, inv_mul_cancel_right]
    rw [hcz]
    exact Subgroup.mul_mem _ (σ.ker_projection_le_center hc)
      (Subgroup.zpow_mem _ (kpScalarCentral_mem_center σ ϖ) q')
  · exact (mul_inv_cancel_left _ g).symm

end Cartan

section Borel

variable {F : Type u} [Field F] {s : ℕ}

/-- The Borel shape: all blocks are single coordinates. -/
abbrev borelShape (s : ℕ) : GeneralLinear.BlockShape (s + 1) := kpRootShape (s + 1) ∅

/-- The coordinate of a block of the Borel shape. -/
def borelPos (i : Fin (borelShape s).length) : Fin (s + 1) :=
  (borelShape s).index i ⟨0, (borelShape s).positive i⟩

theorem blockIndex_borelShape_injective :
    Function.Injective (Geometric.blockIndex (borelShape s)) := by
  intro p q hpq
  rw [Geometric.blockIndex_eq_iff_cut_sides, kpRootShape_cuts] at hpq
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
  · have := (hpq ⟨p.val, by omega⟩ (by simp)).mp (le_refl _)
    simp only at this
    omega
  · have := (hpq ⟨q.val, by omega⟩ (by simp)).mpr (le_refl _)
    simp only at this
    omega

theorem borelPos_blockIndex (p : Fin (s + 1)) :
    borelPos (Geometric.blockIndex (borelShape s) p) = p :=
  blockIndex_borelShape_injective (Geometric.blockIndex_index _ _ _)

theorem borelPos_strictMono : StrictMono (borelPos (s := s)) := by
  intro i j hij
  by_contra hle
  push Not at hle
  have := Geometric.blockIndex_monotone (borelShape s) hle
  rw [borelPos, borelPos, Geometric.blockIndex_index, Geometric.blockIndex_index] at this
  exact absurd hij (not_lt.mpr this)

/-- Every torus element is the block scalar matrix of the Borel shape with the same
exponents. -/
theorem torus_eq_borel_blockScalar (ϖ : Fˣ) (μ : Fin (s + 1) → ℤ) :
    GeneralLinear.Iwasawa.torus ϖ μ =
      (borelShape s).blockScalar F (fun i => ϖ ^ μ (borelPos i)) := by
  apply Units.ext
  rw [GeneralLinear.Iwasawa.torus_val, GeneralLinear.BlockShape.coe_blockScalar]
  congr 1
  funext p
  change ((ϖ ^ μ p : Fˣ) : F) = ((ϖ ^ μ (borelPos (Geometric.blockIndex (borelShape s) p)) : Fˣ) : F)
  rw [borelPos_blockIndex]

end Borel

section BorelLattice

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)) (ϖ : Fˣ)

/-- The natural exponents of the lattice element of `q` at the coordinate `p`. -/
def latticeExponent (q : Fin s → ℕ) (p : Fin (s + 1)) : ℕ :=
  n * ∑ a, q a * (if p.val ≤ a.val then 1 else 0)

omit [Field F] in
theorem latticeExponent_antitone (q : Fin s → ℕ) :
    Antitone (latticeExponent (n := n) q) := by
  intro p p' hpp'
  unfold latticeExponent
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro a _
  apply Nat.mul_le_mul_left
  split_ifs <;> omega

theorem projection_kpLatticeHom_eq_borel_blockScalar (q : Fin s → ℕ) :
    projection σ (kpLatticeHom σ ϖ (Multiplicative.ofAdd q)) =
      (borelShape s).blockScalar F
        (fun i => ϖ ^ latticeExponent (n := n) q (borelPos i)) := by
  rw [projection_kpLatticeHom, torus_eq_borel_blockScalar]
  congr 1
  funext i
  rw [← zpow_natCast]
  congr 1
  simp [latticeExponent, fundamentalExponent]

end BorelLattice

end Langlands.KazhdanPatterson
