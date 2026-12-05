import Langlands.Shimura.Satake.IwasawaSatake

/-! # Cartan triangularity and injectivity of the Satake transform

Let `G = B K` carry an Iwasawa valuation `ν : G → Λ`. Suppose `K` has a Cartan decomposition
`G = ⋃_{μ ∈ D} K t_μ K` with `ν(t_μ) = μ`, finite double cosets, and the triangularity property
`ν(k t_μ) ≼ μ` for a partial order `≼` with finite lower sets in `D`. Then the Satake transform
is injective over a field of characteristic zero.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

open Langlands.Shimura.LevelHecke Langlands.Induction

variable {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]

/-- The left cosets `k t K`, `k ∈ K`, contained in the double coset `K t K`. -/
def doubleCosets (K : Subgroup G) (t : G) : Set (G ⧸ K) :=
  Set.range fun k : K => (((k : G) * t : G) : G ⧸ K)

theorem self_mem_doubleCosets (K : Subgroup G) (t : G) :
    ((t : G) : G ⧸ K) ∈ doubleCosets K t :=
  ⟨1, by simp⟩

theorem smul_mem_doubleCosets {K : Subgroup G} {t : G} {q : G ⧸ K}
    (hq : q ∈ doubleCosets K t) {k : G} (hk : k ∈ K) : k • q ∈ doubleCosets K t := by
  obtain ⟨k', rfl⟩ := hq
  refine ⟨⟨k, hk⟩ * k', ?_⟩
  change ((((⟨k, hk⟩ * k' : K) : G) * t : G) : G ⧸ K) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, Subgroup.coe_mul, mul_assoc]

theorem smul_mem_doubleCosets_iff {K : Subgroup G} {t : G} (q : G ⧸ K) {k : G} (hk : k ∈ K) :
    k • q ∈ doubleCosets K t ↔ q ∈ doubleCosets K t := by
  refine ⟨fun h => ?_, fun h => smul_mem_doubleCosets h hk⟩
  have h' := smul_mem_doubleCosets h (K.inv_mem hk)
  rwa [inv_smul_smul] at h'

section Hecke

variable {Ω : Type*} [CommRing Ω] {K : Subgroup G}

/-- The function underlying an element of the Hecke algebra is invariant under `K`. -/
theorem heckeFun_smul (a : LevelHeckeAlgebra Ω K) {k : G} (hk : k ∈ K) (q : G ⧸ K) :
    heckeFun a (k • q) = heckeFun a q := by
  have hb : Finsupp.mapDomain (fun q : G ⧸ K => k • q) (heckeFun a) = heckeFun a :=
    (Representation.mem_invariants _ _).mp (show HeckeSpace Ω K K from a).property ⟨k, hk⟩
  conv_lhs => rw [← hb]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective k) _ q

/-- The function underlying an element of the Hecke algebra is constant on `K t K / K`. -/
theorem heckeFun_eq_of_mem_doubleCosets (a : LevelHeckeAlgebra Ω K) {t : G} {q : G ⧸ K}
    (hq : q ∈ doubleCosets K t) : heckeFun a q = heckeFun a ((t : G) : G ⧸ K) := by
  obtain ⟨k, rfl⟩ := hq
  change heckeFun a (((k : G) * t : G) : G ⧸ K) = _
  have e : (((k : G) * t : G) : G ⧸ K) = (k : G) • ((t : G) : G ⧸ K) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [e, heckeFun_smul a k.2]

variable (Ω K) in
open Classical in
/-- The characteristic function of the double coset `K t K`, an element of the Hecke algebra of
`K` when `K t K` is a finite union of left cosets. -/
def doubleCosetElement (t : G) (hfin : (doubleCosets K t).Finite) : LevelHeckeAlgebra Ω K :=
  ⟨Finsupp.onFinset hfin.toFinset (fun q => if q ∈ doubleCosets K t then 1 else 0)
    (fun q hq => by
      rw [Set.Finite.mem_toFinset]
      by_contra h
      exact hq (ite_eq_right_iff.mpr fun h' => absurd h' h)),
    (Representation.mem_invariants _ _).mpr fun k => by
      ext q
      obtain ⟨x, rfl⟩ : ∃ x, q = (k : G) • x := ⟨(k : G)⁻¹ • q, (smul_inv_smul _ _).symm⟩
      change (Finsupp.mapDomain (fun x : G ⧸ K => (k : G) • x) _) ((k : G) • x) = _
      rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective (k : G)), Finsupp.onFinset_apply,
        Finsupp.onFinset_apply, smul_mem_doubleCosets_iff x k.2]⟩

open Classical in
theorem heckeFun_doubleCosetElement (t : G) (hfin : (doubleCosets K t).Finite) (q : G ⧸ K) :
    heckeFun (doubleCosetElement Ω K t hfin) q = if q ∈ doubleCosets K t then 1 else 0 :=
  rfl

end Hecke

namespace IwasawaValuation

variable {K B : Subgroup G} (ν : IwasawaValuation K B Λ)
variable (Ω : Type*) [CommRing Ω]

open Classical in
/-- The coefficient of the Satake transform of the characteristic function of `K t K` at `l` is
the number of left cosets in `K t K` of valuation `l`. -/
theorem satake_doubleCosetElement_coeff (t : G) (hfin : (doubleCosets K t).Finite) (l : Λ) :
    (ν.satake Ω (doubleCosetElement Ω K t hfin)).coeff l =
      ((hfin.toFinset.filter fun q => ν.coset q = l).card : Ω) := by
  rw [ν.satake_coeff, Finsupp.sum_of_support_subset _ (s := hfin.toFinset) ?_ _
    (fun q _ => by simp), ← Finset.sum_boole]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Set.Finite.mem_toFinset] at hq
    simp only [heckeFun_doubleCosetElement, hq, ↓reduceIte]
  · intro q hq
    rw [Finsupp.mem_support_iff, heckeFun_doubleCosetElement] at hq
    rw [Set.Finite.mem_toFinset]
    by_contra h
    exact hq (ite_eq_right_iff.mpr fun h' => absurd h' h)

theorem exists_of_satake_doubleCosetElement_coeff_ne_zero (t : G)
    (hfin : (doubleCosets K t).Finite) {l : Λ}
    (h : (ν.satake Ω (doubleCosetElement Ω K t hfin)).coeff l ≠ 0) :
    ∃ q ∈ doubleCosets K t, ν.coset q = l := by
  classical
  rw [satake_doubleCosetElement_coeff] at h
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero]))
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hq
  exact ⟨q, hq.1, hq.2⟩

theorem satake_doubleCosetElement_coeff_self_ne_zero [CharZero Ω] (t : G)
    (hfin : (doubleCosets K t).Finite) :
    (ν.satake Ω (doubleCosetElement Ω K t hfin)).coeff (ν t) ≠ 0 := by
  classical
  rw [satake_doubleCosetElement_coeff, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    Finset.card_pos]
  refine ⟨((t : G) : G ⧸ K), ?_⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨self_mem_doubleCosets K t, rfl⟩

end IwasawaValuation

/-- A Cartan decomposition of `G` with respect to `K`, adapted to an Iwasawa valuation `ν`: a set
`D ⊆ Λ` of dominant elements with representatives `t μ` of valuation `μ`, such that the double
cosets `K t_μ K` cover `G`, are finite unions of left cosets, and contain only left cosets of
valuation `≼ μ`, for a partial order `≼` on `Λ` whose lower sets meet `D` in finite sets. -/
structure CartanDatum {K B : Subgroup G} (ν : IwasawaValuation K B Λ) where
  /-- The dominant elements. -/
  D : Set Λ
  /-- The partial order. -/
  le : Λ → Λ → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  finite_le : ∀ μ, {l | l ∈ D ∧ le l μ}.Finite
  /-- The representatives. -/
  t : Λ → G
  val_t : ∀ μ ∈ D, ν (t μ) = μ
  cover : ∀ q : G ⧸ K, ∃ μ ∈ D, q ∈ doubleCosets K (t μ)
  le_of_mem : ∀ μ ∈ D, ∀ q ∈ doubleCosets K (t μ), le (ν.coset q) μ
  finite_cosets : ∀ μ ∈ D, (doubleCosets K (t μ)).Finite

namespace CartanDatum

variable {K B : Subgroup G} {ν : IwasawaValuation K B Λ}
variable (Ω : Type*) [Field Ω]

/-- **Injectivity of the Satake transform** in characteristic zero: the coefficient of `S a` at
a maximal `μ` with `a(t_μ K) ≠ 0` is `a(t_μ K)` times the number of left cosets in `K t_μ K` of
valuation `μ`. -/
theorem satake_injective (C : CartanDatum ν) [CharZero Ω] :
    Function.Injective (ν.satake Ω) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hsupp : (heckeFun a).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hne (Subtype.ext h)
  choose lab hlabD hlab using C.cover
  let down : Λ → Finset Λ := fun μ => (C.finite_le μ).toFinset
  have mem_down (μ l : Λ) : l ∈ down μ ↔ l ∈ C.D ∧ C.le l μ := by
    simp only [down, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  let Vals := (heckeFun a).support.image lab
  obtain ⟨μ0, hμ0, hmax⟩ :=
    Finset.exists_max_image Vals (fun μ => (down μ).card) (hsupp.image lab)
  obtain ⟨q0, hq0, hq0e⟩ := Finset.mem_image.mp hμ0
  have hμ0D : μ0 ∈ C.D := hq0e ▸ hlabD q0
  -- maximality of `μ0` among the labels
  have hmaximal : ∀ μ ∈ Vals, C.le μ0 μ → μ = μ0 := by
    intro μ hμ hle
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hμ
    have hsub : down μ0 ⊆ down (lab q) := fun l hl => by
      rw [mem_down] at hl ⊢
      exact ⟨hl.1, C.le_trans _ _ _ hl.2 hle⟩
    have heq : down μ0 = down (lab q) :=
      Finset.eq_of_subset_of_card_le hsub (hmax _ hμ)
    have hmem : lab q ∈ down μ0 := by
      rw [heq, mem_down]
      exact ⟨hlabD q, C.le_refl _⟩
    rw [mem_down] at hmem
    exact C.le_antisymm _ _ hmem.2 hle
  set a0 := heckeFun a ((C.t μ0 : G) : G ⧸ K) with ha0
  have ha0ne : a0 ≠ 0 := by
    have h1 := heckeFun_eq_of_mem_doubleCosets a (hlab q0)
    rw [hq0e] at h1
    rw [ha0, ← h1]
    exact Finsupp.mem_support_iff.mp hq0
  -- the cosets of valuation `μ0` in the support are exactly those in `K t_μ0 K`
  have hkey : ∀ q ∈ (heckeFun a).support.filter (fun q => ν.coset q = μ0),
      heckeFun a q = a0 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hle : C.le μ0 (lab q) := hq.2 ▸ C.le_of_mem _ (hlabD q) q (hlab q)
    have hlq : lab q = μ0 := hmaximal _ (Finset.mem_image_of_mem lab hq.1) hle
    have h1 := heckeFun_eq_of_mem_doubleCosets a (hlab q)
    rw [hlq] at h1
    exact h1
  have hcoeff := congrArg (fun P => P.coeff μ0) ha
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  rw [ν.satake_coeff, Finsupp.sum, ← Finset.sum_filter, Finset.sum_congr rfl hkey,
    Finset.sum_const, nsmul_eq_mul] at hcoeff
  refine mul_ne_zero ?_ ha0ne hcoeff
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  refine ⟨((C.t μ0 : G) : G ⧸ K), ?_⟩
  rw [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨ha0ne, (ν.coset_mk _).trans (C.val_t μ0 hμ0D)⟩

end CartanDatum

end Langlands.Shimura.SatakeAlgebra
