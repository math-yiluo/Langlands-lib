import Langlands.Geometry.Building.IwahoriWeyl
import Langlands.Geometry.Building.ValuationBuildingAxioms
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Geometry.Building.GenericApartmentInjection
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Fixing facets, chambers and their vertices

General facts on the action of `N(F)` and of the parahoric subgroups on the apartment `A(S)`
of building data `P : ParahoricBuildingData G`, and one fact on hyperplane arrangements.

* An affine self-map of `A` fixing the facet of `x` pointwise fixes its closure pointwise: for
  `v` in the closure, the midpoint of `x` and `v` lies in the facet of `x`
  (`AffineRootSystem.midpoint_mem_facet`, `AffineRootSystem.apply_eq_self_of_mem_facetClosure`).
  In particular it fixes every vertex of the facet (`AffineRootSystem.apply_eq_self_of_isFaceOf`).
* `Z(F)^0 ⊆ N(F)` acts trivially on `A(S)` (`smul_eq_self_of_mem_normalizerZero`), since
  `Z(F)^0 ⊆ Z(F)^1` and `Z(F)^1` acts trivially (KP Axiom 4.1.4 (A 1)); so two points of `N(F)`
  with the same class in `W̃^0 = N(F)/Z(F)^0` act in the same way (`smul_eq_smul_of_mk_eq`).
* The parahoric subgroup `P_Ω = Z(F)^0 · G(F)^♯_Ω` fixes the image of `Ω` in the reduced
  building pointwise (`parahoric_le_pointwiseFixer`).
* For a point of `N(F)`, fixing the image of `Ω` pointwise is the same as fixing `Ω` pointwise,
  since `A(S) → B(G)` is injective (`normalizer_mem_pointwiseFixer_iff`).
* If `t` cycles `x₀, t x₀, …, t^(N-1) x₀` with `t^N x₀ = x₀`, then so does `t⁻¹`, through the
  same points (`inv_pow_smul_eq_pow_neg_smul`, `injective_inv_pow_smul`,
  `range_inv_pow_smul`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace AffineRootSystem

variable {V : Type*} {A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)}

/-- If `b = 0` or `b` has the sign of `a`, then the midpoint of `a` and `b` has the sign of
`a`. -/
theorem sign_midpoint_eq {a b : ℝ}
    (h : SignType.sign b = 0 ∨ SignType.sign b = SignType.sign a) :
    SignType.sign (midpoint ℝ a b) = SignType.sign a := by
  have hm : midpoint ℝ a b = (a + b) / 2 := by
    rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  rw [hm]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : b ≤ 0 := by
      rcases h with h | h
      · exact (sign_eq_zero_iff.1 h).le
      · rw [sign_neg ha] at h
        exact (sign_eq_neg_one_iff.1 h).le
    rw [sign_neg ha, sign_neg (by linarith)]
  · subst ha
    have hb : b = 0 := by
      rcases h with h | h
      · exact sign_eq_zero_iff.1 h
      · rw [sign_zero] at h
        exact sign_eq_zero_iff.1 h
    subst hb
    simp
  · have hb : 0 ≤ b := by
      rcases h with h | h
      · exact (sign_eq_zero_iff.1 h).ge
      · rw [sign_pos ha] at h
        exact (sign_eq_one_iff.1 h).le
    rw [sign_pos ha, sign_pos (by linarith)]

/-- For `v` in the closure of the facet of `x`, the midpoint of `x` and `v` lies in the facet
of `x`. -/
theorem midpoint_mem_facet {x v : A} (hv : v ∈ facetClosure Ψ x) :
    midpoint ℝ x v ∈ facet Ψ x := by
  intro ψ hψ
  rw [AffineMap.map_midpoint, sign_midpoint_eq (hv ψ hψ)]

/-- An affine self-map of `A` fixing the facet of `x` pointwise fixes the closure of that facet
pointwise. -/
theorem apply_eq_self_of_mem_facetClosure (e : A →ᵃ[ℝ] A) {x v : A}
    (he : ∀ y ∈ facet Ψ x, e y = y) (hv : v ∈ facetClosure Ψ x) : e v = v := by
  have hx : e x = x := he x (mem_facet_self Ψ x)
  have hm : e (midpoint ℝ x v) = midpoint ℝ x v := he _ (midpoint_mem_facet hv)
  rw [AffineMap.map_midpoint, hx] at hm
  rw [midpoint_eq_iff] at hm
  rw [← hm, ← midpoint_eq_iff]

/-- An affine self-map of `A` fixing a facet `C` pointwise fixes every vertex of `C`, i.e. every
point `v` such that `{v}` is a face of `C`. -/
theorem apply_eq_self_of_isFaceOf (e : A →ᵃ[ℝ] A) {C : Set A} (he : ∀ y ∈ C, e y = y) {v : A}
    (hv : IsFaceOf Ψ {v} C) : e v = v := by
  obtain ⟨-, x, rfl, hvx⟩ := hv
  exact apply_eq_self_of_mem_facetClosure e he (hvx rfl)

end AffineRootSystem

/-! ### Cycles of an element and of its inverse -/

section Cycle

variable {M α : Type*} [Group M] [MulAction M α] {t : M} {x₀ : α} {N : ℕ}

/-- If `t^N x₀ = x₀`, then `t^{-k} x₀ = t^{(N - k) mod N} x₀` for `k < N`. -/
theorem inv_pow_smul_eq_pow_neg_smul (hN : t ^ N • x₀ = x₀) (k : Fin N) :
    t⁻¹ ^ (k : ℕ) • x₀ = t ^ ((-k : Fin N) : ℕ) • x₀ := by
  have hk : (k : ℕ) ≤ N := k.isLt.le
  have h1 : t⁻¹ ^ (k : ℕ) • x₀ = t ^ (N - k) • x₀ := by
    conv_lhs => rw [← hN]
    have hpow : t ^ N = t ^ (k : ℕ) * t ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [smul_smul, hpow, inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [h1, Fin.val_neg']
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
  · rw [h0, Nat.sub_zero, Nat.mod_self, pow_zero, one_smul, hN]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- If `t^N x₀ = x₀` and `k ↦ t^k x₀` is injective on `{0, …, N-1}`, then so is
`k ↦ t^{-k} x₀`. -/
theorem injective_inv_pow_smul (hN : t ^ N • x₀ = x₀)
    (hinj : Function.Injective fun k : Fin N => t ^ (k : ℕ) • x₀) :
    Function.Injective fun k : Fin N => t⁻¹ ^ (k : ℕ) • x₀ := by
  intro k l hkl
  simp only [inv_pow_smul_eq_pow_neg_smul hN] at hkl
  exact neg_injective (hinj hkl)

/-- If `t^N x₀ = x₀`, then `t^{-k} x₀` for `k < N` runs through the same points as `t^k x₀`. -/
theorem range_inv_pow_smul (hN : t ^ N • x₀ = x₀) :
    Set.range (fun k : Fin N => t⁻¹ ^ (k : ℕ) • x₀) =
      Set.range (fun k : Fin N => t ^ (k : ℕ) • x₀) := by
  have hfun : (fun k : Fin N => t⁻¹ ^ (k : ℕ) • x₀) =
      (fun k : Fin N => t ^ (k : ℕ) • x₀) ∘ fun k => -k := by
    funext k
    exact inv_pow_smul_eq_pow_neg_smul hN k
  rw [hfun]
  exact (neg_surjective).range_comp _

/-- If `t^N x₀ = x₀` then `t^{-N} x₀ = x₀`. -/
theorem inv_pow_smul_eq_self (hN : t ^ N • x₀ = x₀) : t⁻¹ ^ N • x₀ = x₀ := by
  conv_lhs => rw [← hN]
  rw [smul_smul, inv_pow, inv_mul_cancel, one_smul]

end Cycle

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- `Z(F)^0 ⊆ N(F)` acts trivially on the apartment: `Z(F)^0 ⊆ Z(F)^1` and `Z(F)^1` acts by
the zero translation. -/
theorem smul_eq_self_of_mem_normalizerZero {n : normalizerPoints P.i}
    (hn : n ∈ P.normalizerZero) (x : P.Apartment) : n • x = x := by
  obtain ⟨z, hz, rfl⟩ := hn
  rw [← P.normalizerAction_apply,
    P.normalizerAction_centralizer_eq_one
      (P.zeroDatum.centralizerZero_le_rationalCommonNormKernel hz)]
  rfl

/-- Two points of `N(F)` with the same class in `W̃^0 = N(F)/Z(F)^0` act in the same way on the
apartment. -/
theorem smul_eq_smul_of_mk_eq {n m : normalizerPoints P.i}
    (h : (QuotientGroup.mk n : P.IwahoriWeylGroup) = QuotientGroup.mk m) (x : P.Apartment) :
    n • x = m • x := by
  rw [QuotientGroup.eq] at h
  have hm : m = n * (n⁻¹ * m) := by group
  rw [hm, mul_smul, P.smul_eq_self_of_mem_normalizerZero h x]

/-- The parahoric subgroup `P_Ω = Z(F)^0 · G(F)^♯_Ω` fixes the image of `Ω` in the reduced
building pointwise. -/
theorem parahoric_le_pointwiseFixer (Ω : Set P.Apartment) :
    P.parahoric Ω ≤ P.pointwiseFixer (P.apartmentMap '' Ω) := by
  apply sup_le
  · rintro _ ⟨z, hz, rfl⟩
    rw [P.apartment.mem_pointwiseFixer]
    rintro _ ⟨x, -, rfl⟩
    exact P.compactStabilizer_le_fixer _ (P.map_mem_compactStabilizer
      (P.zeroDatum.centralizerZero_le_rationalCommonNormKernel hz) x)
  · intro g hg
    rw [P.apartment.mem_pointwiseFixer]
    rintro _ ⟨x, hx, rfl⟩
    exact P.sharpFixer_le_fixer x
      (P.apartment.sharpFixer_anti (Set.singleton_subset_iff.2 hx) hg)

/-- A point of `N(F)` fixes the image of `Ω` in the reduced building pointwise exactly when it
fixes `Ω` pointwise, since `A(S) → B(G)` is injective. -/
theorem normalizer_mem_pointwiseFixer_iff (n : normalizerPoints P.i) (Ω : Set P.Apartment) :
    (n : rationalPoints G) ∈ P.pointwiseFixer (P.apartmentMap '' Ω) ↔ ∀ x ∈ Ω, n • x = x := by
  rw [P.apartment.mem_pointwiseFixer]
  constructor
  · intro h x hx
    apply P.apartment.apartmentMap_injective P.isConnectedReductive P.isMaximalSplitTorus
    change P.apartmentMap (n • x) = P.apartmentMap x
    rw [← P.normalizer_smul_apartmentMap]
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    rw [P.normalizer_smul_apartmentMap, h x hx]

/-- A point of `N(F)` fixing a facet `C` of the apartment pointwise fixes every vertex of `C`. -/
theorem smul_eq_self_of_isFaceOf {n : normalizerPoints P.i} {C : Set P.Apartment}
    (hn : ∀ y ∈ C, n • y = y) {v : P.Apartment}
    (hv : AffineRootSystem.IsFaceOf P.affineRoots {v} C) : n • v = v :=
  AffineRootSystem.apply_eq_self_of_isFaceOf (P.normalizerAction n).toAffineMap hn hv

end ParahoricBuildingData

end Langlands.Geometry.Building
