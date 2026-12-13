import Langlands.Covering.KazhdanPatterson.KPEllipticStarNorm
import Langlands.Global.AdelicFunctoriality.NormReduction
import Mathlib.RingTheory.Etale.Field
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Quadratic symbols for two spectral fields -/

noncomputable section

namespace Langlands.KazhdanPatterson.BlockStar

open _root_.Polynomial LocalClassField LocalField Global.AdelicFunctoriality Classical
open scoped TensorProduct

/-- Conic test for the quadratic symbol, independent of the chosen local field structure. -/
def symbol {L : Type} [Field L] (a b : L) : ℤˣ :=
  if ∃ x y : L, x ^ 2 - a * y ^ 2 = b then 1 else -1

section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

theorem symbol_units (a b : Fˣ) : symbol (a : F) (b : F) = hilbertSymbol F a b := by
  rw [symbol, ← hilbertSymbol_eq_one_iff]
  rcases Int.units_eq_one_or (hilbertSymbol F a b) with h | h <;> simp [h]

theorem symbol_mul (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    symbol a (b * c) = symbol a b * symbol a c := by
  exact (symbol_units (Units.mk0 a ha) (Units.mk0 b hb * Units.mk0 c hc)).trans
    ((map_mul _ _ _).trans (congrArg₂ (· * ·) (symbol_units _ _).symm (symbol_units _ _).symm))

theorem symbol_prod {ι : Type*} (s : Finset ι) (a : F) (b : ι → F) (ha : a ≠ 0)
    (hb : ∀ i ∈ s, b i ≠ 0) : symbol a (∏ i ∈ s, b i) = ∏ i ∈ s, symbol a (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [symbol, show ∃ x y : F, x^2 - a*y^2 = 1 from ⟨1, 0, by simp⟩]
  | @insert i s hi ih =>
    have h := fun j (hj : j ∈ s) => hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      symbol_mul _ _ _ ha (hb i (by simp)) (Finset.prod_ne_zero_iff.mpr h), ih h]

theorem symbol_norm (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L]
    (a : F) (x : L) (ha : a ≠ 0) (hx : x ≠ 0) :
    symbol (algebraMap F L a) x = symbol a (Algebra.norm F x) := by
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  have := FiniteExtension.isLocalField F L
  have := charZero_of_injective_algebraMap (algebraMap F L).injective
  let u := Units.mk0 a ha
  let v := Units.mk0 x hx
  refine (symbol_units (Units.map (algebraMap F L).toMonoidHom u) v).trans ?_
  rw [hilbertSymbol_comm, EllipticStar.hilbert_norm, hilbertSymbol_comm]
  exact (symbol_units u (normUnits F L v)).symm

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

private theorem symbol_sum (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b ≠ 0) :
    symbol a (a+b) * symbol b (a+b) * symbol (-1 : F) (a+b) = symbol a b := by
  let u := Units.mk0 a ha
  let v := Units.mk0 b hb
  let s := Units.mk0 (a+b) hs
  have h := hilbertSymbol_add_pair u v s rfl
  rw [hilbertSymbol_mul_left, hilbertSymbol_mul_left, ← symbol_units, ← symbol_units,
    ← symbol_units, ← symbol_units] at h
  exact (show symbol a (a+b) * symbol b (a+b) * symbol (-1 : F) (a+b) =
    symbol (-1 : F) (a+b) * symbol a (a+b) * symbol b (a+b) by ac_rfl).trans h

variable {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
  {ι : Type} [Fintype ι] {L : ι → Type} [∀ i, Field (L i)]

private theorem project (e : A ≃+* ∀ i, L i) (a : F) (x : A) (ha : a ≠ 0)
    (hx : Algebra.norm F x ≠ 0) :
    (∏ i, symbol (e (algebraMap F A a) i) (e x i)) = symbol a (Algebra.norm F x) ∧
    ∀ i, e x i ≠ 0 ∧ ∀ u v : L i, u ≠ 0 → v ≠ 0 → u + v ≠ 0 →
      symbol u (u+v) * symbol v (u+v) * symbol (-1 : L i) (u+v) = symbol u v := by
  let p (i : ι) : A →+* L i := (Pi.evalRingHom L i).comp e.toRingHom
  let : ∀ i, Algebra F (L i) := fun i => ((p i).comp (algebraMap F A)).toAlgebra
  let f : A ≃ₐ[F] ∀ i, L i := { e with commutes' := fun _ => rfl }
  have : ∀ i, FiniteDimensional F (L i) := by
    intro i
    let g : A →ₐ[F] L i := { p i with commutes' := fun _ => rfl }
    apply Module.Finite.of_surjective g.toLinearMap
    intro y
    refine ⟨e.symm (Pi.single i y), ?_⟩
    change e (e.symm _) i = y
    simp
  have h : Algebra.norm F x = ∏ i, Algebra.norm F (e x i) :=
    (Algebra.norm_eq_of_algEquiv f x).symm.trans (norm_pi F ι L (f x))
  rw [h] at hx ⊢
  have hn := Finset.prod_ne_zero_iff.mp hx
  have hy (i) := Algebra.norm_ne_zero_iff.mp (hn i (Finset.mem_univ _))
  constructor
  · rw [symbol_prod _ _ _ ha hn]
    exact Finset.prod_congr rfl fun i _ => symbol_norm (L i) a _ ha (hy i)
  · intro i
    let := FiniteExtension.normedField F (L i)
    let := FiniteExtension.valuativeRel F (L i)
    have := FiniteExtension.isLocalField F (L i)
    have := charZero_of_injective_algebraMap (algebraMap F (L i)).injective
    exact ⟨hy i, symbol_sum⟩

end Local

section Tensor

variable {F E D : Type} [Field F] [Field E] [Field D] [Algebra F E] [Algebra F D]
  [FiniteDimensional F E] [FiniteDimensional F D]

/-- The product of `a + b` over the roots `b` of a monic polynomial. -/
def shift (Q : F[X]) (a : E) : E := (-1) ^ Q.natDegree * aeval (-a) Q

omit [FiniteDimensional F E] in
private theorem shift_norm (a : E) (b : D) (Q : F[X])
    (hb : (Algebra.lmul F D b).charpoly = Q) :
    Algebra.norm E (a ⊗ₜ[F] (1 : D) + 1 ⊗ₜ[F] b) = shift Q a := by
  have hd : Q.natDegree = Module.finrank F D := by
    rw [← hb, LinearMap.charpoly_natDegree]
  let A := E ⊗[F] D
  have hm : Algebra.lmul E A (a ⊗ₜ[F] (1 : D) + 1 ⊗ₜ[F] b) =
      (-1 : E) • (algebraMap E (Module.End E A) (-a) - Algebra.lmul E A (1 ⊗ₜ[F] b)) := by
    change Algebra.lmul E A (algebraMap E A a + _) = _
    rw [map_add, AlgHom.commutes, map_neg]
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, neg_one_smul]
    abel
  rw [shift, hd, Algebra.norm_apply, hm, LinearMap.det_smul, Module.finrank_baseChange,
    ← LinearMap.eval_charpoly, ← Algebra.baseChange_lmul, LinearMap.charpoly_baseChange,
    hb, aeval_def, eval₂_eq_eval_map]

theorem charpoly_root {P : F[X]} (hm : P.Monic) [h : Fact (Irreducible P)] :
    letI : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis h.out.ne_zero).finite
    (Algebra.lmul F (AdjoinRoot P) (AdjoinRoot.root P)).charpoly = P := by
  let pb := AdjoinRoot.powerBasis h.out.ne_zero
  let : FiniteDimensional F (AdjoinRoot P) := pb.finite
  erw [← LinearMap.charpoly_toMatrix (Algebra.lmul F (AdjoinRoot P) (AdjoinRoot.root P)) pb.basis]
  change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly = _
  rw [charpoly_leftMulMatrix, AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root h.out.ne_zero,
      hm.leadingCoeff, inv_one, C_1, mul_one]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

theorem symbol_comm {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : symbol a b = symbol b a :=
  (symbol_units (Units.mk0 a ha) (Units.mk0 b hb)).trans
    ((hilbertSymbol_comm _ _).trans (symbol_units _ _).symm)

set_option maxHeartbeats 800000 in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem tensor_aux [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharZero E] [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D] [CharZero D]
    {ι : Type} [Fintype ι] {L : ι → Type} [∀ i, Field (L i)]
    (e : E ⊗[F] D ≃+* ∀ i, L i) (a : E) (b : D) (ha : a ≠ 0) (hb : b ≠ 0)
    (u : E) (v : D) (hu : u ≠ 0) (hv : v ≠ 0)
    (he : Algebra.norm E (a ⊗ₜ[F] (1 : D) + 1 ⊗ₜ[F] b) = u)
    (hd : Algebra.norm D (b ⊗ₜ[F] (1 : E) + 1 ⊗ₜ[F] a) = v) :
    symbol a u * symbol b v * symbol (-1 : E) u = symbol a (algebraMap F E (Algebra.norm F b)) := by
  let x := a ⊗ₜ[F] (1 : D)
  let y := (1 : E) ⊗ₜ[F] b
  let e' := (Algebra.TensorProduct.comm F D E).toRingEquiv.trans e
  obtain ⟨h₁, h⟩ := project e a (x+y) ha (he.symm ▸ hu : Algebra.norm E (x+y) ≠ 0)
  have h₂ := (project e' b _ hb (hd.symm ▸ hv : Algebra.norm D (b ⊗ₜ[F] (1 : E) + 1 ⊗ₜ[F] a) ≠ 0)).1
  have h₃ := (project e (-1 : E) (x+y) (by simp) (he.symm ▸ hu : Algebra.norm E (x+y) ≠ 0)).1
  have h₄ := (project e a y ha (by rw [show Algebra.norm E y = _ from norm_baseChange b]
                                   exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr
                                     (Algebra.norm_ne_zero_iff.mpr hb))).1
  rw [he] at h₁ h₃
  rw [hd] at h₂
  rw [show Algebra.norm E y = _ from norm_baseChange b] at h₄
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hs : e' (b ⊗ₜ[F] (1 : E) + 1 ⊗ₜ[F] a) = e (x+y) := by
    rw [map_add, map_add, add_comm]
    rfl
  rw [map_neg, map_one, map_neg, map_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [hs, map_add, Pi.add_apply]
  have hx : e x i ≠ 0 := by
    change ((Pi.evalRingHom L i).comp (e.toRingHom.comp (algebraMap E (E ⊗[F] D)))) a ≠ 0
    exact map_ne_zero_iff _ (RingHom.injective _ ) |>.mpr ha
  have hy : e y i ≠ 0 := by
    change ((Pi.evalRingHom L i).comp (e'.toRingHom.comp (algebraMap D (D ⊗[F] E)))) b ≠ 0
    exact map_ne_zero_iff _ (RingHom.injective _ ) |>.mpr hb
  exact (h i).2 _ _ hx hy (by rw [← Pi.add_apply, ← map_add]; exact (h i).1)

set_option maxHeartbeats 800000 in
theorem tensor_symbol (a : E) (b : D) (P Q : F[X])
    (hp : (Algebra.lmul F E a).charpoly = P) (hq : (Algebra.lmul F D b).charpoly = Q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : shift Q a ≠ 0) (hv : shift P b ≠ 0) :
    symbol a (shift Q a) * symbol b (shift P b) * symbol (-1 : F) (Algebra.norm F (shift Q a)) =
      symbol (Algebra.norm F a) (Algebra.norm F b) := by
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  have := FiniteExtension.isLocalField F E
  have := charZero_of_injective_algebraMap (algebraMap F E).injective
  let := FiniteExtension.normedField F D
  let := FiniteExtension.valuativeRel F D
  have := FiniteExtension.isLocalField F D
  have := charZero_of_injective_algebraMap (algebraMap F D).injective
  let A := E ⊗[F] D
  have : Algebra.FormallyUnramified F D := Algebra.FormallyUnramified.of_isSeparable F D
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field E (E ⊗[F] D)
  have : IsArtinianRing A := IsArtinianRing.of_finite E A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let L := fun i : MaximalSpectrum A => A ⧸ i.asIdeal
  let : ∀ i, Field (L i) := fun i => Ideal.Quotient.field _
  let e := (IsArtinianRing.equivPi A).toRingEquiv
  have hn := (Algebra.norm_ne_zero_iff (R := F)).mpr hb
  rw [← symbol_norm E (-1 : F) _ (by simp) hu, map_neg, map_one,
    tensor_aux (L := L) e a b ha hb _ _ hu hv (shift_norm a b Q hq) (shift_norm b a P hp),
    symbol_comm ha ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hn),
    symbol_norm E _ _ hn ha, symbol_comm hn (Algebra.norm_ne_zero_iff.mpr ha)]

end Tensor
end Langlands.KazhdanPatterson.BlockStar
