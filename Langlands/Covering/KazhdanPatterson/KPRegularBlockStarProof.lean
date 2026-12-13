import Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof
import Langlands.Covering.KazhdanPatterson.KPRegularBlockStarStatement
import Langlands.BaseChange.RegularLeviNormRepresentative
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The corrected star of a block embedding

The main sign computation is `star_blocks`. For each pair of irreducible factors from
different blocks, `tensor_pair` applies the quadratic Steinberg relation over the residue
fields of a tensor product. The resulting block determinant symbols cancel the mixed
terms in the power of the lifted section in `comparison`.
-/

noncomputable section
namespace Langlands.KazhdanPatterson.RegularBlock
open _root_.Polynomial UniqueFactorizationMonoid LocalClassField Classical
open GeneralLinear (BlockShape determinant)
open scoped TensorProduct

/-! ## Products of norms over the maximal ideals of a tensor product -/

section Residues
variable {A T Ω : Type} [Field A] [CommRing T] [Algebra A T] [Module.Finite A T]
  [Field Ω] [Algebra A Ω]

private abbrev Res (m : MaximalSpectrum T) := T ⧸ m.asIdeal
local instance resField (m : MaximalSpectrum T) : Field (Res m) := Ideal.Quotient.field _
local instance resFinite (m : MaximalSpectrum T) : Module.Finite A (Res m) :=
  Module.Finite.of_surjective (IsScalarTower.toAlgHom A T (Res m)).toLinearMap
    Ideal.Quotient.mk_surjective

private def q (m : MaximalSpectrum T) : T →+* Res m := Ideal.Quotient.mk _

private def glue (p : Σ m : MaximalSpectrum T, Res m →ₐ[A] Ω) : T →ₐ[A] Ω :=
  p.2.comp (IsScalarTower.toAlgHom A T (Res p.1))

private theorem glue_bijective : Function.Bijective (glue (A := A) (T := T) (Ω := Ω)) := by
  let : IsArtinianRing T := IsArtinianRing.of_finite A T
  constructor
  · rintro ⟨m, f⟩ ⟨m', g⟩ h
    have he : m = m' := by
      apply MaximalSpectrum.ext
      ext x
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
        ← f.injective.eq_iff, ← g.injective.eq_iff, map_zero, map_zero]
      exact iff_of_eq (congrArg (fun y => y = 0) (DFunLike.congr_fun h x))
    subst m'
    congr 1
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h x
  · intro f
    let m : MaximalSpectrum T := ⟨RingHom.ker f, (IsArtinianRing.isPrime_iff_isMaximal _).mp (RingHom.ker_isPrime f)⟩
    exact ⟨⟨m, Ideal.Quotient.liftₐ m.asIdeal f (fun _ hx => hx)⟩, rfl⟩

variable {F B : Type} [Field F] [Algebra F A] [Field B] [Algebra F B]
  [FiniteDimensional F B] [Fintype (MaximalSpectrum T)] [CharZero A]

private def prodNorm (A : Type) [Field A] [Algebra A T] (t : T) : A :=
  ∏ m : MaximalSpectrum T, Algebra.norm A (q m t)

private theorem map_prodNorm [Algebra F Ω] [IsScalarTower F A Ω] [IsAlgClosed Ω]
    (e : A ⊗[F] B ≃ₐ[A] T) (t : T) (f : (B →ₐ[F] Ω) → Ω)
    (h : ∀ φ : B →ₐ[F] Ω, AlgHom.liftEquiv F A B Ω φ (e.symm t) = f φ) :
    algebraMap A Ω (prodNorm A t) = ∏ φ, f φ := by
  let E := (Equiv.ofBijective glue (glue_bijective (A := A) (T := T) (Ω := Ω))).trans
    ((e.symm.arrowCongr AlgEquiv.refl).trans (AlgHom.liftEquiv F A B Ω).symm)
  rw [prodNorm, map_prod]
  simp_rw [Algebra.norm_eq_prod_embeddings A Ω]
  rw [← Fintype.prod_sigma (fun p : Σ m : MaximalSpectrum T, Res m →ₐ[A] Ω => p.2 (q p.1 t))]
  apply Fintype.prod_equiv E
  intro p
  rw [← h]
  change _ = (AlgHom.liftEquiv F A B Ω) ((AlgHom.liftEquiv F A B Ω).symm
    ((glue p).comp e.toAlgHom)) (e.symm t)
  rw [Equiv.apply_symm_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

private theorem prodNorm_right [CharZero F] (e : A ⊗[F] B ≃ₐ[A] T) (b : B) :
    prodNorm A (e (1 ⊗ₜ[F] b)) = algebraMap F A (Algebra.norm F b) := by
  let Ω := AlgebraicClosure A
  apply (algebraMap A Ω).injective
  rw [map_prodNorm e _ (fun φ => φ b) (by intro φ; simp),
    ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings F Ω]

private def sums {L : Type} [CommRing L] [Algebra F L] (P : F[X]) (x : L) : L :=
  (-1) ^ P.natDegree * aeval (-x) P

private theorem sums_roots {L : Type} [Field L] [Algebra F L] [IsAlgClosed L] {P : F[X]} (hm : P.Monic) (x : L) :
    sums P x = ((P.aroots L).map (fun y => x + y)).prod := by
  rw [sums, aeval_def, eval₂_eq_eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots,
    (hm.map _).leadingCoeff, one_mul]
  simp_rw [show ∀ y : L, -x - y = -(x + y) by intro y; ring]
  change (-1 : L) ^ P.natDegree * ((P.aroots L).map (Neg.neg ∘ fun y => x+y)).prod = _
  unfold aroots
  rw [← Multiset.map_map Neg.neg (fun y => x + y), Multiset.prod_map_neg, Multiset.card_map,
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm,
    natDegree_map, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private theorem prodNorm_sum [CharZero F] {P : F[X]} [hP : Fact (Irreducible P)]
    (hm : P.Monic) (e : A ⊗[F] AdjoinRoot P ≃ₐ[A] T) (x : A) :
    prodNorm A (algebraMap A T x + e (1 ⊗ₜ[F] AdjoinRoot.root P)) = sums P x := by
  let Ω := AlgebraicClosure A
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.out.ne_zero).finite
  apply (algebraMap A Ω).injective
  rw [map_prodNorm e _ (fun φ => algebraMap A Ω x + φ (AdjoinRoot.root P)) (by
    intro φ; simp [AlgEquiv.commutes, Algebra.smul_def]), show algebraMap A Ω (sums P x) = sums P (algebraMap A Ω x) by
      change IsScalarTower.toAlgHom F A Ω (sums P x) = _
      simp only [sums, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply]; rfl,
    sums_roots hm]
  let u := AdjoinRoot.equiv Ω F P hP.out.ne_zero
  rw [Fintype.prod_equiv u _ (fun y => algebraMap A Ω x + y.val)]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hP.out.separable.map)]
    intro y; rfl
  · intro τ; rfl

end Residues

/-! ## Quadratic symbols, projection and the identity for a sum -/

section Symbol
open KTheory ClassFieldTheory.Local.Artin LocalField

-- A field-only expression allows different towers to induce different local structures.
private def symb {A : Type} [CommRing A] (a b : A) : ℤˣ :=
  if ∃ u v : A, u ^ 2 - a * v ^ 2 = b then 1 else -1

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

private theorem symb_units (a b : Fˣ) : symb (a : F) (b : F) = hilbertSymbol F a b := by
  unfold symb
  rw [← hilbertSymbol_eq_one_iff]
  rcases Int.units_eq_one_or (hilbertSymbol F a b) with h | h <;> simp [h]

private theorem symb_mul (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    symb x (y * z) = symb x y * symb x z := by
  simpa only [← symb_units, Units.val_mul, Units.val_mk0] using
    (hilbertSymbol F (Units.mk0 x hx)).map_mul (Units.mk0 y hy) (Units.mk0 z hz)

private theorem symb_prod {ι : Type} (s : Finset ι) (x : F) (y : ι → F) (hx : x ≠ 0)
    (hy : ∀ i ∈ s, y i ≠ 0) : symb x (∏ i ∈ s, y i) = ∏ i ∈ s, symb x (y i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, ← symb_units, Units.val_one, Units.val_mk0] using
      (hilbertSymbol F (Units.mk0 x hx)).map_one
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hy
    rw [Finset.prod_insert hi, Finset.prod_insert hi, symb_mul _ _ _ hx hy.1
      (Finset.prod_ne_zero_iff.mpr hy.2), ih hy.2]

private theorem hasPrimitiveRoot_two (L : Type) [Field L] [NeZero (2 : L)] :
    (primitiveRoots 2 L).Nonempty := by
  refine ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one (ringChar L) ?_)⟩
  intro h
  exact two_ne_zero ((CharP.cast_eq_zero_iff L (ringChar L) 2).2 (by rw [h]))

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
private theorem hilbertSymbol_algebraMap_right [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation E)]
    (u : Eˣ) (v : Fˣ) :
    hilbertSymbol E u (Units.map (algebraMap F E).toMonoidHom v) =
      hilbertSymbol F (normUnits F E u) v := by
  have h := hilbertNormResidueNorm F E 2 (hasPrimitiveRoot_two F) (hasPrimitiveRoot_two E) u v
  rw [hilbertNormResidue_quadratic, hilbertNormResidue_quadratic, map_intCast] at h
  let x := hilbertSymbol E u (Units.map (algebraMap F E).toMonoidHom v)
  let y := hilbertSymbol F (normUnits F E u) v
  change ((x : ℤ) : E) = ((y : ℤ) : E) at h
  change x = y
  rcases Int.units_eq_one_or x with hx | hx <;>
    rcases Int.units_eq_one_or y with hy | hy <;>
    rw [hx, hy] at h ⊢ <;> norm_num at h

private theorem hilbertSymbol_add_pair (a b s : Fˣ) (hs : (s : F) = (a : F) + (b : F)) :
    hilbertSymbol F ((-1) * a * b) s = hilbertSymbol F a b := by
  have huv : (1 : F) - (↑(a / s) : F) = (↑(b / s) : F) := by
    simp only [Units.val_div_eq_div_val]
    field_simp [s.ne_zero]
    linear_combination hs
  have hu : (↑(a / s) : F) ≠ 1 := by
    intro h
    exact (b / s).ne_zero (by rw [← huv, h, sub_self])
  have hv : Units.mk0 (1 - (↑(a / s) : F)) (sub_ne_zero.2 hu.symm) = b / s :=
    Units.ext huv
  have h := hilbertSymbol_one_sub (a / s) hu
  rw [hv] at h
  simp only [div_eq_mul_inv, hilbertSymbol_mul_left, map_mul, hilbertSymbol_inv_left,
    hilbertSymbol_inv_right] at h
  rw [hilbertSymbol_comm s b, hilbertSymbol_self s, hilbertSymbol_comm s (-1)] at h
  rw [hilbertSymbol_mul_left, hilbertSymbol_mul_left]
  calc
    _ = (hilbertSymbol F a b * hilbertSymbol F a b) *
          (hilbertSymbol F (-1) s * hilbertSymbol F a s * hilbertSymbol F b s) := by
      rw [hilbertSymbol_mul_self, one_mul]
    _ = hilbertSymbol F a b * ((hilbertSymbol F a b * hilbertSymbol F b s) *
          (hilbertSymbol F a s * hilbertSymbol F (-1) s)) := by ac_rfl
    _ = _ := by rw [h, mul_one]

private theorem symb_add (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y ≠ 0) :
    symb (-1 : F) (x + y) * symb x (x + y) * symb y (x + y) = symb x y := by
  have h := hilbertSymbol_add_pair (Units.mk0 x hx) (Units.mk0 y hy) (Units.mk0 (x+y) hs) rfl
  rw [hilbertSymbol_mul_left, hilbertSymbol_mul_left] at h
  simpa only [← symb_units, Units.val_neg, Units.val_one, Units.val_mk0]
    using h

private theorem symb_norm {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
    (x : F) (y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
    symb (algebraMap F L x) y = symb x (Algebra.norm F y) := by
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  have := FiniteExtension.isLocalField F L
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := spectral_hasExtension F L
  have h := hilbertSymbol_algebraMap_right (Units.mk0 y hy) (Units.mk0 x hx)
  rw [hilbertSymbol_comm, hilbertSymbol_comm (normUnits F L _), ← symb_units, ← symb_units] at h
  exact h

end Symbol

/-! ## Projecting the same residue field identities to both root fields -/

section Pair
attribute [local instance] resField resFinite
open LocalField
variable {F A B T : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [Field A] [Algebra F A] [FiniteDimensional F A] [Field B] [Algebra F B] [FiniteDimensional F B]
  [CommRing T] [Algebra F T] [Module.Finite F T]

private theorem projected [Fintype (MaximalSpectrum T)] (x : F) (t : T)
    (hx : x ≠ 0) (ht : ∀ m : MaximalSpectrum T, q m t ≠ 0) :
    symb x (prodNorm F t) = ∏ m : MaximalSpectrum T, symb (q m (algebraMap F T x)) (q m t) := by
  rw [prodNorm, symb_prod _ _ _ hx (fun m _ => Algebra.norm_ne_zero_iff.mpr (ht m))]
  exact Finset.prod_congr rfl fun m _ => (symb_norm _ _ hx (ht m)).symm

private theorem symb_comm (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : symb x y = symb y x := by
  simpa only [← symb_units, Units.val_mk0] using hilbertSymbol_comm (Units.mk0 x hx) (Units.mk0 y hy)

set_option maxHeartbeats 800000 in
private theorem tensor_pair {P Q : F[X]} [hP : Fact (Irreducible P)] [hQ : Fact (Irreducible Q)]
    (hm : P.Monic) (hn : Q.Monic)
    (hx : AdjoinRoot.root P ≠ 0) (hy : AdjoinRoot.root Q ≠ 0)
    (hs : sums Q (AdjoinRoot.root P) ≠ 0) :
    symb (-1 : F) (Algebra.norm F (sums Q (AdjoinRoot.root P))) *
      symb (AdjoinRoot.root P) (sums Q (AdjoinRoot.root P)) *
      symb (AdjoinRoot.root Q) (sums P (AdjoinRoot.root Q)) =
      symb (Algebra.norm F (AdjoinRoot.root P)) (Algebra.norm F (AdjoinRoot.root Q)) := by
  let A := AdjoinRoot P
  let B := AdjoinRoot Q
  let x : A := AdjoinRoot.root P
  let y : B := AdjoinRoot.root Q
  let : FiniteDimensional F A := (AdjoinRoot.powerBasis hP.out.ne_zero).finite
  let : FiniteDimensional F B := (AdjoinRoot.powerBasis hQ.out.ne_zero).finite
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap F A).injective
  let : CharZero B := charZero_of_injective_algebraMap (algebraMap F B).injective
  let := FiniteExtension.normedField F A
  let := FiniteExtension.valuativeRel F A
  have := FiniteExtension.isLocalField F A
  let := FiniteExtension.normedField F B
  let := FiniteExtension.valuativeRel F B
  have := FiniteExtension.isLocalField F B
  let T := A ⊗[F] B
  let : Algebra B T := Algebra.TensorProduct.rightAlgebra
  let e : B ⊗[F] A ≃ₐ[B] T := Algebra.TensorProduct.commRight F B A
  let : Module.Finite B T := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : IsArtinianRing T := IsArtinianRing.of_finite A T
  let : Fintype (MaximalSpectrum T) := Fintype.ofFinite _
  let X := algebraMap A T x
  let Y := algebraMap B T y
  have hnX (m : MaximalSpectrum T) : q m X ≠ 0 :=
    (map_ne_zero_iff (algebraMap A (Res m)) (algebraMap A (Res m)).injective).mpr hx
  have hnY (m : MaximalSpectrum T) : q m Y ≠ 0 :=
    (map_ne_zero_iff (algebraMap B (Res m)) (algebraMap B (Res m)).injective).mpr hy
  have h1 : prodNorm A (X+Y) = sums Q x := prodNorm_sum hn AlgEquiv.refl x
  have h2 : prodNorm B (X+Y) = sums P y := by
    rw [add_comm]; exact prodNorm_sum hm e y
  have h3 : prodNorm A Y = algebraMap F A (Algebra.norm F y) :=
    prodNorm_right (A := A) AlgEquiv.refl y
  have ht (m : MaximalSpectrum T) : q m (X+Y) ≠ 0 := by
    have hne : prodNorm A (X+Y) ≠ 0 := h1.symm ▸ hs
    exact Algebra.norm_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hne m (Finset.mem_univ _))
  have h4 : symb (Algebra.norm F x) (Algebra.norm F y) = symb x (prodNorm A Y) := by
    rw [h3, symb_comm _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy),
      ← symb_norm _ _ (Algebra.norm_ne_zero_iff.mpr hy) hx, symb_comm _ _
        ((map_ne_zero_iff _ (algebraMap F A).injective).mpr (Algebra.norm_ne_zero_iff.mpr hy)) hx]
  rw [h4, ← symb_norm _ _ (neg_ne_zero.mpr one_ne_zero) hs, map_neg, map_one, ← h1, ← h2,
    projected _ _ (neg_ne_zero.mpr one_ne_zero) ht, projected _ _ hx ht, projected _ _ hy ht,
    projected _ _ hx hnY, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m _
  let := FiniteExtension.normedField A (Res m)
  let := FiniteExtension.valuativeRel A (Res m)
  have := FiniteExtension.isLocalField A (Res m)
  let : CharZero (Res m) := charZero_of_injective_algebraMap (algebraMap A (Res m)).injective
  simp only [map_neg, map_one, map_add]
  exact symb_add _ _ (hnX m) (hnY m) (by rw [← map_add]; exact ht m)

end Pair

/-! ## Products over two multisets and over unordered pairs in one multiset -/

section Products
variable {α β M : Type} [CommMonoid M]

private def grid (s : Multiset α) (t : Multiset β) (f : α → β → M) : M :=
  (s.map fun i => (t.map (f i)).prod).prod

private theorem grid_swap (s : Multiset α) (t : Multiset β) (f : α → β → M) :
    grid s t f = grid t s (fun j i => f i j) := by
  induction s using Multiset.induction with
  | empty => simp [grid]
  | cons a s ih => simp only [grid, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_map_mul] at *; rw [ih]

private theorem grid_mul (s : Multiset α) (t : Multiset β) (f g : α → β → M) :
    grid s t (fun i j => f i j * g i j) = grid s t f * grid s t g := by
  simp only [grid, Multiset.prod_map_mul]

private theorem grid_congr {s : Multiset α} {t : Multiset β} {f g : α → β → M}
    (h : ∀ i ∈ s, ∀ j ∈ t, f i j = g i j) : grid s t f = grid s t g := by
  unfold grid
  congr 1
  exact Multiset.map_congr rfl fun i hi => congrArg Multiset.prod (Multiset.map_congr rfl (h i hi))

variable {L : Type} [Field L]

private def pairs (s : Multiset L) : L :=
  Multiset.recOn (C := fun _ => L) s 1 (fun x t p => (t.map (x + ·)).prod * p)
    (by intro x y t b; apply heq_of_eq; simp only [Multiset.map_cons, Multiset.prod_cons];
        rw [add_comm x y]; ac_rfl)

private theorem pairs_cons (x : L) (s : Multiset L) :
    pairs (x ::ₘ s) = (s.map (x + ·)).prod * pairs s := by
  unfold pairs; rw [Multiset.recOn_cons]

private theorem pairs_add (s t : Multiset L) :
    pairs (s+t) = pairs s * pairs t * grid s t (· + ·) := by
  induction s using Multiset.induction with
  | empty => simp [grid, show pairs (0 : Multiset L) = 1 by rfl]
  | cons x s ih =>
    rw [Multiset.cons_add, pairs_cons, pairs_cons, ih, Multiset.map_add, Multiset.prod_add]
    simp only [grid, Multiset.map_cons, Multiset.prod_cons]
    ac_rfl

private theorem pairs_bind {r : ℕ} (u : Fin r → Multiset L) :
    pairs (Finset.univ.val.bind u) = (∏ i, pairs (u i)) *
      ∏ p : KPIndexPair r, grid (u p.1.1) (u p.1.2) (· + ·) := by
  let f (i j : Fin r) := grid (u i) (u j) (· + ·)
  have h (s : Finset (Fin r)) : pairs (s.val.bind u) = (∏ i ∈ s, pairs (u i)) *
      ∏ i ∈ s, ∏ j ∈ s, if i < j then f i j else 1 := by
    induction s using Finset.induction_on_min with
    | empty => simp [show pairs (0 : Multiset L) = 1 by rfl]
    | insert i s hi ih =>
      have hn : i ∉ s := fun h => lt_irrefl i (hi i h)
      have hg : grid (u i) (s.val.bind u) (· + ·) = ∏ j ∈ s, f i j := by
        rw [grid_swap]
        unfold grid
        rw [Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
        exact Finset.prod_congr rfl fun j _ => (grid_swap (u i) (u j) (· + ·)).symm
      rw [Finset.insert_val_of_notMem hn, Multiset.cons_bind, pairs_add, ih, hg,
        Finset.prod_insert hn, Finset.prod_insert hn, Finset.prod_insert hn, ite_eq_right (lt_irrefl _),
        one_mul, Finset.prod_congr (s₁ := s) rfl (fun j hj => ite_eq_left (e := (1 : L))
          (t := f i j) (hi j hj))]
      have he (j : Fin r) (hj : j ∈ s) : (∏ k ∈ insert i s, if j < k then f j k else 1) =
          ∏ k ∈ s, if j < k then f j k else 1 := by
        rw [Finset.prod_insert hn, ite_eq_right (hi j hj).not_gt, one_mul]
      rw [Finset.prod_congr rfl he]; ac_rfl
  rw [h, ← Fintype.prod_prod_type' (fun i j => if i < j then f i j else 1)]
  congr 1
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype _ (by simp) _

private theorem pairs_map {r : ℕ} (d : Fin r → L) :
    pairs (Finset.univ.val.map d) = ∏ p : KPIndexPair r, (d p.1.1 + d p.1.2) := by
  have h (x : L) : pairs {x} = 1 := by
    change pairs (x ::ₘ 0) = _
    rw [pairs_cons]; simp [show pairs (0 : Multiset L) = 1 by rfl]
  simpa [grid, h] using pairs_bind (fun i => ({d i} : Multiset L))

end Products

open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
/-! ## Eigenvalues and the root sum discriminant for regular even powers -/

section Eigenvalues

variable {F E : Type} [Field F] [Field E] [Algebra F E] {r n : ℕ}

private theorem exists_diagonalUnits_with_nonzero_sums [IsAlgClosed E] (g : GeneralLinear r F)
    (he : Even n) (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    ∃ (h : GeneralLinear r E) (d : Fin r → Eˣ),
      h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) g * h = diagonalUnits d ∧
      ∀ i j, i ≠ j → (d i : E) + (d j : E) ≠ 0 := by
  classical
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let A := (φ (g ^ n)).val
  have hsep : A.charpoly.Separable := by
    change ((g ^ n).val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  obtain ⟨w, d, hd, hw⟩ :=
    BaseChange.WeylTorus.exists_mul_eq_diagonal_mul A hsep (IsAlgClosed.splits _)
  let b := w * φ g * w⁻¹
  have hbpow : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (g ^ n) * w⁻¹ by
      rw [map_pow φ]
      exact conj_pow (a := w) (b := φ g) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hcomm : b.val * Matrix.diagonal d = Matrix.diagonal d * b.val := by
    rw [← hbpow]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have hdiag : b.val = Matrix.diagonal b.val.diag :=
    BaseChange.WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
  obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp (hdiag ▸ b.isUnit)
  let u (i : Fin r) := Units.map (Pi.evalMonoidHom (fun _ : Fin r => E) i) a
  have hbu : b.val = Matrix.diagonal (fun i => (u i : E)) :=
    hdiag.trans (congrArg Matrix.diagonal ha.symm)
  have hu (i : Fin r) : (u i : E) ^ n = d i := by
    rw [Units.val_pow_eq_pow_val, hbu, Matrix.diagonal_pow] at hbpow
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply] using congrArg (fun M => M i i) hbpow
  refine ⟨w⁻¹, u, Units.ext (by simpa only [inv_inv, diagonalUnits_val] using hbu), ?_⟩
  intro i j hij hsum
  apply hij (hd ?_)
  rw [← hu i, ← hu j, eq_neg_of_add_eq_zero_left hsum, he.neg_pow]

omit [Algebra F E] in
private theorem map_kpRootSumDiscriminant (φ : F →+* E)
    (g : Matrix (Fin r) (Fin r) F) :
    φ (kpRootSumDiscriminant g) = kpRootSumDiscriminant (g.map φ) := by
  rw [kpRootSumDiscriminant, kpRootSumDiscriminant, RingHom.map_det]
  congr 1
  ext p q
  change φ (kpSkewDerivationMatrix g p q) = _
  simp only [kpSkewDerivationMatrix, Matrix.map_apply]
  split_ifs <;> simp

private theorem root_data [CharZero F] [IsAlgClosed E] (g : GeneralLinear r F) (he : Even n)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    let t := g.val.charpoly.aroots E
    kpRootSumDiscriminant g.val ≠ 0 ∧ algebraMap F E (kpRootSumDiscriminant g.val) = pairs t ∧
      algebraMap F E g.val.det = t.prod ∧ ∀ x ∈ t, x ≠ 0 ∧ ∀ y ∈ t, x + y ≠ 0 := by
  let χ := g.val.charpoly
  let R := kpRootSumDiscriminant g.val
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨h, d, hd, hsum⟩ := exists_diagonalUnits_with_nonzero_sums (E := E) g he hreg
  have hχ : χ.map (algebraMap F E) = ∏ j, (X - C (d j : E)) := by
    dsimp only [χ]
    rw [← Matrix.charpoly_map]
    change (φ g).val.charpoly = _
    rw [← BaseChange.charpoly_conj h, hd, diagonalUnits_val, Matrix.charpoly_diagonal]
  have hRoots : χ.aroots E = Finset.univ.val.map (fun j => (d j : E)) := by
    change (χ.map (algebraMap F E)).roots = _
    rw [hχ, Finset.prod_eq_multiset_prod]
    change ((Finset.univ.val.map ((fun x : E => X - C x) ∘ fun j => (d j : E))).prod).roots = _
    rw [← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hRprod : algebraMap F E R = ∏ p : KPIndexPair r, ((d p.1.1 : E) + d p.1.2) := by
    dsimp only [R]
    rw [map_kpRootSumDiscriminant]
    change kpRootSumDiscriminant (φ g).val = _
    rw [← kpRootSumDiscriminant_conj h, hd, diagonalUnits_val, kpRootSumDiscriminant_diagonal]
  have hR : R ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hRprod
    exact (Finset.prod_ne_zero_iff.mpr (fun p _ => hsum _ _ (ne_of_lt p.2))) hRprod.symm
  have hDet : algebraMap F E (determinant g : F) = ∏ j, (d j : E) := by
    change algebraMap F E g.val.det = _
    rw [RingHom.map_det]
    change (φ g).val.det = _
    rw [← Matrix.det_units_conj' h]
    change (h⁻¹ * φ g * h).val.det = _
    rw [hd, diagonalUnits_val, Matrix.det_diagonal]
  refine ⟨hR, ?_, ?_, ?_⟩
  · rw [hRoots, pairs_map]; exact hRprod
  · rw [hRoots, ← Finset.prod_eq_multiset_prod]; exact hDet
  · rw [hRoots]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨(d i).ne_zero, ?_⟩
    intro y hy
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy
    by_cases hij : i = j
    · subst j; rw [← two_mul]; exact mul_ne_zero two_ne_zero (d i).ne_zero
    exact hsum i j hij

end Eigenvalues

/-! ## Expressing root products as norms in the fields of irreducible factors -/

section Factors
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosed E]

private def rootNorm (P : F[X]) := Algebra.norm F (AdjoinRoot.root P)
private def sumNorm (P Q : F[X]) := Algebra.norm F (sums Q (AdjoinRoot.root P))
private def factorSymbol (P Q : F[X]) := symb (AdjoinRoot.root P) (sums Q (AdjoinRoot.root P))

private def Good (s : Multiset F[X]) : Prop :=
  ∀ P ∈ s, Irreducible P ∧ P.Monic ∧ AdjoinRoot.root P ≠ 0

private def Compatible (s t : Multiset F[X]) : Prop :=
  ∀ P ∈ s, ∀ Q ∈ t, sums Q (AdjoinRoot.root P) ≠ 0

private def rootsOf (E : Type) [Field E] [Algebra F E] (s : Multiset F[X]) :=
  s.bind fun P => P.aroots E

private theorem adjoinRoot_norm_eq_prod_aroots (P : F[X]) [hP : Fact (Irreducible P)]
    (u : AdjoinRoot P) (f : E → E)
    (hf : ∀ τ : AdjoinRoot P →ₐ[F] E, τ u = f (τ (AdjoinRoot.root P))) :
    algebraMap F E (Algebra.norm F u) = ((P.aroots E).map f).prod := by
  classical
  let pb := AdjoinRoot.powerBasis hP.out.ne_zero
  let : FiniteDimensional F (AdjoinRoot P) := pb.finite
  let e := AdjoinRoot.equiv E F P hP.out.ne_zero
  rw [Algebra.norm_eq_prod_embeddings _ _ u,
    Fintype.prod_equiv e (fun τ => τ u) (fun x => f x.val)]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hP.out.separable.map)]
    intro x
    rfl
  · intro τ
    rw [hf]
    congr 1

omit [CharZero F] [IsAlgClosed E] in
private theorem aroots_eq_bind_normalizedFactors {χ : F[X]} (hχ : χ.Monic) :
    χ.aroots E = (normalizedFactors χ).bind (fun P => P.aroots E) := by
  let s := normalizedFactors χ
  have hp : s.prod = χ := (prod_normalizedFactors_eq hχ.ne_zero).trans hχ.normalize_eq_self
  change (χ.map (algebraMap F E)).roots = s.bind (fun P => (P.map (algebraMap F E)).roots)
  rw [← hp, Polynomial.map_multiset_prod, roots_multiset_prod, Multiset.bind_map]
  intro h
  obtain ⟨P, hP, hP0⟩ := Multiset.mem_map.mp h
  exact (prime_of_normalized_factor _ hP).ne_zero ((Polynomial.map_eq_zero_iff
    (algebraMap F E).injective).mp hP0)

private theorem factor_data {χ : F[X]} (hm : χ.Monic)
    (hr : ∀ x ∈ χ.aroots E, x ≠ 0 ∧ ∀ y ∈ χ.aroots E, x+y ≠ 0) :
    Good (normalizedFactors χ) ∧ Compatible (normalizedFactors χ) (normalizedFactors χ) := by
  have sub (P : F[X]) (hP : P ∈ normalizedFactors χ) (x : E) (hx : x ∈ P.aroots E) :
      x ∈ χ.aroots E := by
    rw [aroots_eq_bind_normalizedFactors hm]
    exact Multiset.mem_bind.mpr ⟨P, hP, hx⟩
  have main (P : F[X]) (hP : P ∈ normalizedFactors χ) : AdjoinRoot.root P ≠ 0 ∧
      ∀ Q ∈ normalizedFactors χ, sums Q (AdjoinRoot.root P) ≠ 0 := by
    have hi := (prime_of_normalized_factor _ hP).irreducible
    let : Fact (Irreducible P) := ⟨hi⟩
    let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let τ : AdjoinRoot P →ₐ[F] E := IsAlgClosed.lift
    have h := hr _ (sub P hP _ (mem_aroots.mpr ⟨hi.ne_zero, AdjoinRoot.aeval_algHom_eq_zero P τ⟩))
    refine ⟨fun hz => h.1 (by rw [hz, map_zero]), ?_⟩
    intro Q hQ hz
    have hh := congrArg τ hz
    simp only [sums, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply, map_zero] at hh
    have hn := ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ).2.1
    rw [← sums, sums_roots hn, Multiset.prod_eq_zero_iff] at hh
    obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hh
    exact h.2 y (sub Q hQ y hy) he
  refine ⟨fun P hP => ?_, fun P hP => (main P hP).2⟩
  obtain ⟨hi, hn, -⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hP
  exact ⟨hi, hn, (main P hP).1⟩

private theorem map_rootNorm {s : Multiset F[X]} (hs : Good s) :
    algebraMap F E (s.map rootNorm).prod = (rootsOf E s).prod := by
  rw [map_multiset_prod, Multiset.map_map, rootsOf, Multiset.prod_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  let : Fact (Irreducible P) := ⟨(hs P hP).1⟩
  simpa only [Multiset.map_id] using! adjoinRoot_norm_eq_prod_aroots (E := E) P
    (AdjoinRoot.root P) id (fun _ => rfl)

private theorem map_sumNorm {s t : Multiset F[X]} (hs : Good s) (ht : Good t) :
    algebraMap F E (grid s t sumNorm) = grid (rootsOf E s) (rootsOf E t) (· + ·) := by
  have h : algebraMap F E (grid s t sumNorm) = grid s t
      (fun P Q => grid (P.aroots E) (Q.aroots E) (· + ·)) := by
    simp only [grid, map_multiset_prod, Multiset.map_map, Function.comp_def]
    congr 1
    refine Multiset.map_congr rfl fun P hP => congrArg Multiset.prod (Multiset.map_congr rfl ?_)
    intro Q hQ
    let : Fact (Irreducible P) := ⟨(hs P hP).1⟩
    refine adjoinRoot_norm_eq_prod_aroots P _ _ ?_
    intro τ
    rw [← sums_roots (ht Q hQ).2.1]
    simp only [sums, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply]
  rw [h]
  unfold rootsOf
  simp only [grid, Multiset.map_bind, Multiset.prod_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro P _
  exact grid_swap t (P.aroots E) (fun Q x => ((Q.aroots E).map (x + ·)).prod)

end Factors

/-! ## Factoring the sign into symbols indexed by polynomial factors -/

section SignProducts
variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

omit [CharZero F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem ms_ne {α : Type} {s : Multiset α} {f : α → F}
    (h : ∀ i ∈ s, f i ≠ 0) : (s.map f).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff]
  intro hz
  obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hz
  exact h i hi he

private theorem symb_ms {α : Type} (x : F) (s : Multiset α) (f : α → F)
    (hx : x ≠ 0) (h : ∀ i ∈ s, f i ≠ 0) :
    symb x (s.map f).prod = (s.map fun i => symb x (f i)).prod := by
  induction s using Multiset.induction with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero, ← symb_units, Units.val_one,
      Units.val_mk0] using (hilbertSymbol F (Units.mk0 x hx)).map_one
  | cons a s ih =>
    have ht (i) (hi : i ∈ s) := h i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      symb_mul _ _ _ hx (h a (by simp)) (ms_ne ht), ih ht]

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem rootNorm_ne {s : Multiset F[X]} (hs : Good s) (P : F[X]) (hP : P ∈ s) :
    rootNorm P ≠ 0 := by
  let : Fact (Irreducible P) := ⟨(hs P hP).1⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis (hs P hP).1.ne_zero).finite
  exact Algebra.norm_ne_zero_iff.mpr (hs P hP).2.2

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem sumNorm_ne {s t : Multiset F[X]} (hs : Good s) (hc : Compatible s t)
    (P : F[X]) (hP : P ∈ s) (Q : F[X]) (hQ : Q ∈ t) : sumNorm P Q ≠ 0 := by
  let : Fact (Irreducible P) := ⟨(hs P hP).1⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis (hs P hP).1.ne_zero).finite
  exact Algebra.norm_ne_zero_iff.mpr (hc P hP Q hQ)

private theorem grid_pair {s t : Multiset F[X]} (hs : Good s) (ht : Good t) (hc : Compatible s t) :
    symb (-1 : F) (grid s t sumNorm) * grid s t factorSymbol * grid t s factorSymbol =
      symb (s.map rootNorm).prod (t.map rootNorm).prod := by
  have h1 : symb (-1 : F) (grid s t sumNorm) = grid s t (fun P Q => symb (-1 : F) (sumNorm P Q)) := by
    have hn : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    unfold grid
    rw [symb_ms _ _ _ hn (fun P hP => ms_ne (sumNorm_ne hs hc P hP))]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun P hP =>
      symb_ms _ _ _ hn (sumNorm_ne hs hc P hP))
  have h2 : symb (s.map rootNorm).prod (t.map rootNorm).prod =
      grid s t (fun P Q => symb (rootNorm P) (rootNorm Q)) := by
    rw [symb_comm _ _ (ms_ne (rootNorm_ne hs)) (ms_ne (rootNorm_ne ht)),
      symb_ms _ _ _ (ms_ne (rootNorm_ne ht)) (rootNorm_ne hs)]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro P hP
    rw [symb_comm _ _ (ms_ne (rootNorm_ne ht)) (rootNorm_ne hs P hP),
      symb_ms _ _ _ (rootNorm_ne hs P hP) (rootNorm_ne ht)]
  rw [h1, h2, grid_swap t s, ← grid_mul, ← grid_mul]
  apply grid_congr
  intro P hP Q hQ
  let : Fact (Irreducible P) := ⟨(hs P hP).1⟩
  let : Fact (Irreducible Q) := ⟨(ht Q hQ).1⟩
  exact tensor_pair (hs P hP).2.1 (ht Q hQ).2.1 (hs P hP).2.2 (ht Q hQ).2.2 (hc P hP Q hQ)

private def denominator (P : F[X]) := symb (AdjoinRoot.root P) (2 * AdjoinRoot.root P)

omit [CharZero F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem sums_factors {L : Type} [Field L] [Algebra F L] {χ : F[X]} (hm : χ.Monic)
    (x : L) : sums χ x = ((normalizedFactors χ).map fun Q => sums Q x).prod := by
  have h (s : Multiset F[X]) (hs : ∀ P ∈ s, P.Monic) :
      sums s.prod x = (s.map fun Q => sums Q x).prod := by
    induction s using Multiset.induction with
    | empty => simp [sums]
    | cons P s ih =>
      have ht (Q) (hQ : Q ∈ s) := hs Q (Multiset.mem_cons_of_mem hQ)
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ← ih ht]
      simp only [sums, natDegree_mul (hs P (by simp)).ne_zero
        (show s.prod.Monic by simpa using monic_multiset_prod_of_monic s id ht).ne_zero,
        pow_add, map_mul]
      ac_rfl
  have hp := h (normalizedFactors χ) fun Q hQ =>
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ).2.1
  rwa [(prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self] at hp

private theorem star_product {r : ℕ} (g : GeneralLinear r F)
    (hs : Good (normalizedFactors g.val.charpoly))
    (hc : Compatible (normalizedFactors g.val.charpoly) (normalizedFactors g.val.charpoly))
    (hR : kpRootSumDiscriminant g.val ≠ 0) :
    let s := normalizedFactors g.val.charpoly
    kpStarSign g = grid s s factorSymbol / (s.map denominator).prod *
      symb (-1 : F) (kpRootSumDiscriminant g.val) := by
  let s := normalizedFactors g.val.charpoly
  have h (P : F[X]) (hP : P ∈ s) : kpStarSignFactor r g.val.charpoly P * denominator P =
      (s.map (factorSymbol P)).prod := by
    have hi := (hs P hP).1
    let : Fact (Irreducible P) := ⟨hi⟩
    let L := AdjoinRoot P
    let : FiniteDimensional F L := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let := LocalField.FiniteExtension.normedField F L
    let := LocalField.FiniteExtension.valuativeRel F L
    have := LocalField.FiniteExtension.isLocalField F L
    let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    let x : L := AdjoinRoot.root P
    let y := (-1)^r * aeval (-x) g.val.charpoly / (2 * x)
    have hx : x ≠ 0 := (hs P hP).2.2
    have hd := mul_ne_zero two_ne_zero hx
    have he : y * (2 * x) = (s.map fun Q => sums Q x).prod := by
      rw [← sums_factors (Matrix.charpoly_monic g.val)]
      simp only [y, div_mul_cancel₀ _ hd, sums, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hy : y ≠ 0 := left_ne_zero_of_mul (he.symm ▸ ms_ne (hc P hP))
    have hf : kpStarSignFactor r g.val.charpoly P = symb x y := by
      rw [kpStarSignFactor, dite_eq_left hi]
      change (if h : x ≠ 0 ∧ y ≠ 0 then hilbertSymbol L (Units.mk0 x h.1) (Units.mk0 y h.2)
        else 1) = _
      rw [dite_eq_left ⟨hx, hy⟩, ← symb_units]; rfl
    rw [hf]
    change symb x y * symb x (2 * x) = _
    rw [← symb_mul _ _ _ hx hy hd, he, symb_ms _ _ _ hx (hc P hP)]
    rfl
  simp only [kpStarSign, dite_eq_left hR, ← symb_units, Units.val_neg, Units.val_one, Units.val_mk0]
  congr 1
  apply (eq_div_iff_mul_eq').mpr
  rw [← Multiset.prod_map_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl h)

end SignProducts

/-! ## Separating internal and mixed contributions to the sign -/

section Assembly
variable {r n : ℕ}
private theorem prod_ordered_pairs {r : ℕ} {A : Type*} [CommMonoid A]
    (f : Fin r → Fin r → A) (hf : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = ∏ p : KPIndexPair r, f p.1.1 p.1.2 * f p.1.2 p.1.1 := by
  classical
  have hswap :
      (∏ p : Fin r × Fin r, if p.2 < p.1 then f p.1 p.2 else 1) =
        ∏ p : Fin r × Fin r, if p.1 < p.2 then f p.2 p.1 else 1 :=
    Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  rw [← Fintype.prod_prod_type' f]
  calc
    _ = ∏ p : Fin r × Fin r, (if p.1 < p.2 then f p.1 p.2 else 1) *
          (if p.2 < p.1 then f p.1 p.2 else 1) := by
      apply Finset.prod_congr rfl
      intro ⟨i, j⟩ _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.asymm]
      · simp [hf]
      · simp [hji, hji.asymm]
    _ = _ := by
      rw [Finset.prod_mul_distrib, hswap, ← Finset.prod_filter, ← Finset.prod_filter,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_subtype _ (by simp) _

private theorem grid_bind {α M : Type} [CommMonoid M] (s : Fin r → Multiset α) (f : α → α → M) :
    grid (Finset.univ.val.bind s) (Finset.univ.val.bind s) f = (∏ i, grid (s i) (s i) f) *
      ∏ p : KPIndexPair r, grid (s p.1.1) (s p.1.2) f * grid (s p.1.2) (s p.1.1) f := by
  let g (i j : Fin r) := if i = j then 1 else grid (s i) (s j) f
  have h (i : Fin r) : grid (s i) (Finset.univ.val.bind s) f =
      grid (s i) (s i) f * ∏ j, g i j := by
    rw [grid_swap]
    unfold grid
    rw [Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (g i) (Finset.mem_univ i), show g i i = 1 by simp [g],
      one_mul]
    congr 1
    · exact (grid_swap (s i) (s i) f).symm
    · apply Finset.prod_congr rfl
      intro j hj
      rw [show g i j = grid (s i) (s j) f from ite_eq_right (Finset.mem_erase.mp hj).1.symm]
      exact (grid_swap (s i) (s j) f).symm
  change ((Finset.univ.val.bind s).map _).prod = _
  rw [Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
  change (∏ i, grid (s i) (Finset.univ.val.bind s) f) = _
  simp_rw [h]
  rw [Finset.prod_mul_distrib, prod_ordered_pairs g (by simp [g])]
  congr 1
  exact Finset.prod_congr rfl fun p _ => by simp [g, p.2.ne, p.2.ne']

variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
private theorem factors_blocks (B : BlockShape r) (x : B.Levi F) :
    normalizedFactors (B.leviEmbedding F x).val.charpoly =
      Finset.univ.val.bind (fun i => normalizedFactors (x i).val.charpoly) := by
  rw [BaseChange.charpoly_leviEmbedding]
  suffices ∀ t : Finset (Fin B.length), normalizedFactors (∏ i ∈ t, (x i).val.charpoly) =
      t.val.bind (fun i => normalizedFactors (x i).val.charpoly) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, normalizedFactors_mul (Matrix.charpoly_monic _).ne_zero
        (Finset.prod_ne_zero_iff.mpr fun j _ => (Matrix.charpoly_monic _).ne_zero),
      ih, Finset.insert_val_of_notMem hi, Multiset.cons_bind]

private theorem det_factors (g : GeneralLinear r F) (he : Even n)
    (hr : JacquetLanglands.IsRegularSemisimple (g ^ n))
    (hs : Good (normalizedFactors g.val.charpoly)) :
    ((normalizedFactors g.val.charpoly).map rootNorm).prod = (determinant g : F) := by
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  change _ = algebraMap F E g.val.det
  rw [map_rootNorm hs, (root_data (E := E) g he hr).2.2.1,
    aroots_eq_bind_normalizedFactors (Matrix.charpoly_monic _)]
  rfl

private theorem discr_blocks (B : BlockShape r) (x : B.Levi F) (he : Even n)
    (hr : JacquetLanglands.IsRegularSemisimple (B.leviEmbedding F x ^ n))
    (hi : ∀ i, JacquetLanglands.IsRegularSemisimple (x i ^ n))
    (hs : ∀ i, Good (normalizedFactors (x i).val.charpoly)) :
    let s (i) := normalizedFactors (x i).val.charpoly
    kpRootSumDiscriminant (B.leviEmbedding F x).val = (∏ i, kpRootSumDiscriminant (x i).val) *
      ∏ p : KPIndexPair B.length, grid (s p.1.1) (s p.1.2) sumNorm := by
  let E := AlgebraicClosure F
  let s (i) := normalizedFactors (x i).val.charpoly
  have h (i) : algebraMap F E (kpRootSumDiscriminant (x i).val) = pairs (rootsOf E (s i)) := by
    rw [(root_data (E := E) (x i) he (hi i)).2.1,
      aroots_eq_bind_normalizedFactors (Matrix.charpoly_monic _)]
    rfl
  apply (algebraMap F E).injective
  rw [(root_data (E := E) _ he hr).2.1, aroots_eq_bind_normalizedFactors (Matrix.charpoly_monic _),
    factors_blocks, Multiset.bind_assoc, pairs_bind, map_mul, map_prod, map_prod]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => (h i).symm)
    (Finset.prod_congr rfl fun p _ => (map_sumNorm (E := E) (hs p.1.1) (hs p.1.2)).symm)

variable [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

private theorem star_blocks (B : BlockShape r) (x : B.Levi F) (he : Even n)
    (hr : JacquetLanglands.IsRegularSemisimple (B.leviEmbedding F x ^ n)) :
    kpStarSign (B.leviEmbedding F x) = (∏ i, kpStarSign (x i)) * ∏ p : KPIndexPair B.length,
      hilbertSymbol F (determinant (x p.1.1)) (determinant (x p.1.2)) := by
  let E := AlgebraicClosure F
  let s (i) := normalizedFactors (x i).val.charpoly
  let t := normalizedFactors (B.leviEmbedding F x).val.charpoly
  have ht : t = Finset.univ.val.bind s := factors_blocks B x
  have hsub (i) (P) (hP : P ∈ s i) : P ∈ t := by
    rw [ht]; exact Multiset.mem_bind.mpr ⟨i, by simp, hP⟩
  have data := root_data (E := E) _ he hr
  obtain ⟨hg, hc⟩ := factor_data (Matrix.charpoly_monic _) data.2.2.2
  have hs (i) : Good (s i) := fun P hP => hg P (hsub i P hP)
  have hij (i j) : Compatible (s i) (s j) := fun P hP Q hQ => hc P (hsub i P hP) Q (hsub j Q hQ)
  have hi (i) : JacquetLanglands.IsRegularSemisimple (x i ^ n) := by
    have H := hr
    rw [← map_pow, JacquetLanglands.IsRegularSemisimple, BaseChange.charpoly_leviEmbedding] at H
    exact H.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let D i := kpRootSumDiscriminant (x i).val
  let C (p : KPIndexPair B.length) := grid (s p.1.1) (s p.1.2) sumNorm
  let G (i j) := grid (s i) (s j) factorSymbol
  let H i := ((s i).map denominator).prod
  have hd i : D i ≠ 0 := (root_data (E := E) _ he (hi i)).1
  have hC (p : KPIndexPair B.length) : C p ≠ 0 :=
    ms_ne fun P hP => ms_ne (sumNorm_ne (hs p.1.1) (hij p.1.1 p.1.2) P hP)
  have hsym : symb (-1 : F) (kpRootSumDiscriminant (B.leviEmbedding F x).val) =
      (∏ i, symb (-1 : F) (D i)) * ∏ p, symb (-1 : F) (C p) := by
    have hn : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    rw [discr_blocks B x he hr hi hs, symb_mul _ _ _ hn (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
      (Finset.prod_ne_zero_iff.mpr fun p _ => hC p), symb_prod _ _ D hn (fun i _ => hd i),
      symb_prod _ _ C hn (fun p _ => hC p)]
  have hp (p : KPIndexPair B.length) :
      hilbertSymbol F (determinant (x p.1.1)) (determinant (x p.1.2)) =
      symb (-1 : F) (C p) * G p.1.1 p.1.2 * G p.1.2 p.1.1 := by
    rw [← symb_units, ← det_factors _ he (hi _) (hs _), ← det_factors _ he (hi _) (hs _)]
    exact (grid_pair (hs _) (hs _) (hij _ _)).symm
  have hu (i) : kpStarSign (x i) = G i i / H i * symb (-1 : F) (D i) :=
    star_product _ (hs i) (hij i i) (hd i)
  have hden : (t.map denominator).prod = ∏ i, H i := by
    rw [ht, Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
  rw [star_product _ hg hc data.1, hsym, hden, factors_blocks, grid_bind]
  simp_rw [hu, hp]
  change ((∏ i, G i i) * (∏ p : KPIndexPair B.length, G p.1.1 p.1.2 * G p.1.2 p.1.1)) /
    (∏ i, H i) * _ = _
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
  ac_rfl

end Assembly

/-! ## Powers of lifted sections and cancellation of the determinant symbols -/

section Powers
open NormalizedTwoCocycle.Extension (inl sectionMap projection)
attribute [local instance] trivialCoefficientAction

private theorem lift_succ {G A : Type} [Group G] [CommGroup A]
    (K : CentralTwoCocycle G A) (m : ℕ) (g : G) :
    (kpNthPowerLift K (m+1) g).left = (kpNthPowerLift K m g).left * K (g ^ m, g) := by
  have h : (sectionMap K g ^ m).right = g ^ m := map_pow (projection K) _ _
  simp only [kpNthPowerLift, pow_succ, NormalizedTwoCocycle.Extension.mul_left,
    NormalizedTwoCocycle.Extension.sectionMap_left, NormalizedTwoCocycle.Extension.sectionMap_right,
    smul_one, mul_one, h]

variable {r n : ℕ} {F : Type} [Field F]

private theorem twist_lift (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x : GeneralLinear r F) (m : ℕ) :
    (kpNthPowerLift (K.pointwiseMul (determinantTwist H c)) m x).left =
      (kpNthPowerLift K m x).left * (H (determinant x) (determinant x) ^ c) ^ m.choose 2 := by
  induction m with
  | zero => simp [kpNthPowerLift]
  | succ m ih =>
    rw [lift_succ, lift_succ, ih, CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply,
      map_pow, map_pow, MonoidHom.pow_apply, Nat.choose_succ_succ, Nat.choose_one_right,
      pow_add, ← zpow_natCast (H (determinant x) (determinant x)) m,
      ← zpow_mul, mul_comm (m : ℤ), zpow_mul, zpow_natCast]
    ac_rfl

private theorem block_lift (B : BlockShape r)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hK : ∀ y z : B.Levi F, K r (B.leviEmbedding F y, B.leviEmbedding F z) =
      (∏ i, K (B.size i) (y i, z i)) * torusPairing H 0 (blockDeterminants B y) (blockDeterminants B z))
    (x : B.Levi F) (m : ℕ) :
    (kpNthPowerLift (K r) m (B.leviEmbedding F x)).left =
      (∏ i, (kpNthPowerLift (K (B.size i)) m (x i)).left) *
        torusPairing H 0 (blockDeterminants B x) (blockDeterminants B x) ^ m.choose 2 := by
  induction m with
  | zero => simp [kpNthPowerLift]
  | succ m ih =>
    simp_rw [lift_succ]
    rw [ih, ← map_pow (B.leviEmbedding F), hK, map_pow, map_pow, MonoidHom.pow_apply, Finset.prod_mul_distrib,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    simp only [Pi.pow_apply]
    ac_rfl

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem corrected (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x : GeneralLinear r F) :
    (kpTwistedStarMap hn K H c x).left =
      (if he : Even n then kpSignRootOfUnity he (kpStarSign x) else 1) * (kpNthPowerLift K n x).left := by
  have h : kpDeterminantStarCorrection H c x =
      ((H (determinant x) (determinant x) ^ c) ^ n.choose 2)⁻¹ := by
    rw [kpDeterminantStarCorrection, Nat.choose_two_right, zpow_neg, zpow_mul, zpow_natCast]
  rw [kpTwistedStarMap, h, kpStarMap]
  by_cases he : Even n
  · simp only [dite_eq_left he, NormalizedTwoCocycle.Extension.mul_left,
      NormalizedTwoCocycle.Extension.inl_left, NormalizedTwoCocycle.Extension.inl_right,
      one_smul, NormalizedTwoCocycle.one_left, mul_one, twist_lift]
    rw [← mul_assoc _ (kpNthPowerLift K n x).left, mul_comm _ ((H _ _ ^ c) ^ _), inv_mul_cancel_left]
  · simp only [dite_eq_right he, NormalizedTwoCocycle.Extension.mul_left,
      NormalizedTwoCocycle.Extension.inl_left, NormalizedTwoCocycle.Extension.inl_right,
      one_smul, NormalizedTwoCocycle.one_left, mul_one, twist_lift]
    rw [mul_comm (kpNthPowerLift K n x).left, inv_mul_cancel_left, one_mul]

open KTheory
private theorem kpHilbertPairing_pow_choose [NeZero n] (he : Even n)
    (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (a b : Fˣ) :
    H a b ^ n.choose 2 = kpSignRootOfUnity he (hilbertSymbol F a b) := by
  have hChoose : n.choose 2 = n / 2 * (n - 1) := by
    obtain ⟨k, hk⟩ := he
    rw [show n = 2 * k by omega, Nat.choose_two_right,
      show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring]
    simp only [Nat.mul_div_cancel_left _ two_pos]
  have hn : n ≠ 0 := NeZero.ne n
  have hPred : n - 1 = 2 * (n / 2 - 1) + 1 := by
    obtain ⟨k, hk⟩ := he
    omega
  rw [hChoose, pow_mul, kpHilbertPairing_pow_half he hζ H hH]
  change kpSignRootOfUnity he (hilbertSymbol F a b) ^ (n - 1) = _
  rw [hPred, pow_succ, pow_mul, ← map_pow, Int.units_sq, map_one, one_pow, one_mul]

private theorem comparison [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (B : BlockShape r) (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (hK : ∀ y z : B.Levi F, K r (B.leviEmbedding F y, B.leviEmbedding F z) =
      (∏ i, K (B.size i) (y i, z i)) * torusPairing H 0 (blockDeterminants B y) (blockDeterminants B z))
    (x : B.Levi F) (hr : JacquetLanglands.IsRegularSemisimple (B.leviEmbedding F x ^ n)) :
    (kpTwistedStarMap hn (K r) H c (B.leviEmbedding F x)).left =
      ∏ i, (kpTwistedStarMap hn (K (B.size i)) H c (x i)).left := by
  simp_rw [corrected]
  rw [block_lift B K H hK, Finset.prod_mul_distrib]
  by_cases he : Even n
  · let w := ∏ p : KPIndexPair B.length,
      hilbertSymbol F (determinant (x p.1.1)) (determinant (x p.1.2))
    have hw : torusPairing H 0 (blockDeterminants B x) (blockDeterminants B x) ^ n.choose 2 =
        kpSignRootOfUnity he w := by
      rw [torusPairing_apply, zpow_zero, mul_one, ← Finset.prod_pow,
        show kpSignRootOfUnity (F := F) he w =
          ∏ p : KPIndexPair B.length, kpSignRootOfUnity (F := F) he (hilbertSymbol F (determinant (x p.1.1))
            (determinant (x p.1.2))) from map_prod (kpSignRootOfUnity (F := F) he) _ _]
      simp_rw [kpHilbertPairing_pow_choose he hζ H hH, blockDeterminants_apply]
      exact Finset.prod_subtype _ (by simp) _
    simp only [dite_eq_left he, hw, star_blocks B x he hr, map_mul, ← map_prod]
    have hw2 : kpSignRootOfUnity (F := F) he w * kpSignRootOfUnity he w = 1 := by
      rw [← map_mul, ← pow_two, Int.units_sq, map_one]
    rw [mul_mul_mul_comm, hw2, mul_one]
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hChoose : n.choose 2 = n * m := by
      rw [Nat.choose_two_right, show n - 1 = 2 * m by omega,
        show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_cancel_left _ two_pos]
    simp [he, hChoose, pow_mul, hA]

end Powers
end Langlands.KazhdanPatterson.RegularBlock

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

/-- The corrected star respects the block embedding on regular powers. -/
theorem kpRegularBlockStar : KPRegularBlockStarStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K r B hb x hr
  apply RegularBlock.comparison hζ hn hA H hH c B K _ x hr
  intro y z
  have h := (kpHilbertFamilyBlockMapData hζ H hH hn hA 0 hc ψ hψ
    (lt_of_lt_of_le hb B.length_le) B).compatible y z
  simp only [kpHilbertFamilyBlockMapData_cochain, MonoidHom.id_apply, smul_one, mul_one,
    one_mul, CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, zpow_zero,
    blockLeviCocycle_apply, blockInternalCocycle_apply] at h
  exact h.symm

end Langlands.KazhdanPatterson
