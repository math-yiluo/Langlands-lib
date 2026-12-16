import Langlands.Covering.KazhdanPatterson.KPLeviSeries
import Langlands.BaseChange.DoubleCosetTwistedTrace

/-! # Comparing compact averages of Levi coefficients -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.KazhdanPatterson

open Hecke MeasureTheory BaseChange
open Hecke.HeckeAlgebra.Corner (doubleCoset)

variable {G : Type} [Group G]

/-- Two coefficients give the same finite weighted sums whenever both sums
are unchanged by simultaneous left translation by the compact subgroup. -/
def KPSameCompactMeans (U : Subgroup G) (Φ Ψ : G → ℂ) : Prop :=
  ∀ (J : Type) [Fintype J] (c : J → ℂ) (t : J → G),
    (∀ u : U, ∑ j, c j * Φ (u.val * t j) = ∑ j, c j * Φ (t j)) →
    (∀ u : U, ∑ j, c j * Ψ (u.val * t j) = ∑ j, c j * Ψ (t j)) →
    ∑ j, c j * Φ (t j) = ∑ j, c j * Ψ (t j)

section Corner

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (ha : IsAdmissible ρ)
  (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
  (x : fixedVectors ρ K.toSubgroup) (L : Module.Dual ℂ V) (hx : L x = 1)

local notation "α" => kpSphericalCornerCharacter μ ρ ha K hK hd
local notation "A" => Compact.averageMap ρ (And.left ha) K hK
local notation "Q" t:max => K ⧸ conjIntersectionSubgroup K t

/-- The compressed translate on the spherical line equals the Hecke scalar
divided by the number of right cosets in the double coset. -/
theorem kpCompactMean_translate (g : G) :
    A (ρ g x) = ((Nat.card (Q g) : ℂ)⁻¹ * α (doubleCoset K hK μ g)) • (x : V) := by
  have := finite_quotient_conjIntersectionSubgroup K hK g
  let := Fintype.ofFinite (Q g)
  have he := congrArg Subtype.val
    (cornerAction_eq_distribution_smul μ ρ ha K hK hd (doubleCoset K hK μ g) x)
  change integratedAction μ ρ ha.1
    ((μ.real (K : Set G) : ℂ)⁻¹ • TestFunction.doubleCosetIndicator K hK g) x =
      α (doubleCoset K hK μ g) • (x : V) at he
  rw [map_smul, LinearMap.smul_apply,
    integratedAction_doubleCosetIndicator_eq_smul_averageMap μ ρ ha.1 K hK g x.property,
    smul_smul, ← mul_assoc, show (μ.real (K : Set G) : ℂ)⁻¹ * ((μ (K : Set G)).toReal : ℂ) = 1 from
      inv_mul_cancel₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK), one_mul] at he
  rw [Nat.card_eq_fintype_card, ← smul_smul, ← he,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (Q g) : ℂ) ≠ 0)]

include hx in
theorem kpCompactMean_sum {J : Type} [Fintype J] (c : J → ℂ) (t : J → G)
    (h : ∀ u : K, ∑ j, c j * L (ρ (u.val * t j) x) = ∑ j, c j * L (ρ (t j) x)) :
    ∑ j, c j * L (ρ (t j) x) =
      ∑ j, c j * ((Nat.card (Q (t j)) : ℂ)⁻¹ * α (doubleCoset K hK μ (t j))) := by
  have he := Jacquet.map_averageMap_of_forall_eq ρ ha.1 K hK L (∑ j, c j • ρ (t j) x)
    (∑ j, c j * L (ρ (t j) x)) (by
      intro u
      simpa only [map_sum, map_smul, smul_eq_mul, map_mul, Module.End.mul_apply] using h u)
  rw [← he]
  simp only [map_sum, map_smul, kpCompactMean_translate μ K hK ρ ha hd x, hx, smul_eq_mul, mul_one]

variable (τ : Representation ℂ G W) (hb : IsAdmissible τ)
  (he : Module.finrank ℂ (fixedVectors τ K.toSubgroup) = 1)
  (y : fixedVectors τ K.toSubgroup) (M : Module.Dual ℂ W) (hy : M y = 1)

include hx hy in
/-- The functionals may be arbitrary away from the two fixed lines. -/
theorem KPSameCompactMeans.of_corner_eq
    (h : α = kpSphericalCornerCharacter μ τ hb K hK he) :
    KPSameCompactMeans K.toSubgroup (fun g => L (ρ g x)) (fun g => M (τ g y)) := by
  intro J _ c t hL hM
  exact (kpCompactMean_sum μ K hK ρ ha hd x L hx c t hL).trans (by
    rw [h]
    exact (kpCompactMean_sum μ K hK τ hb he y M hy c t hM).symm)

include hx in
/-- The sum of a normalized coefficient over the right cosets in a double
coset is its Hecke value. -/
theorem kpCompactMean_doubleCoset (g : G) [Fintype (Q g)] :
    (∑ q : Q g, L (ρ ((q.out : G) * g) x)) = α (doubleCoset K hK μ g) := by
  have he := congrArg (fun y : fixedVectors ρ K.toSubgroup => L y)
    (cornerAction_eq_distribution_smul μ ρ ha K hK hd (doubleCoset K hK μ g) x)
  change L (integratedAction μ ρ ha.1
    ((μ.real (K : Set G) : ℂ)⁻¹ • TestFunction.doubleCosetIndicator K hK g) x) =
      L (α (doubleCoset K hK μ g) • (x : V)) at he
  rw [map_smul, LinearMap.smul_apply,
    integratedAction_doubleCosetIndicator_of_mem_fixedVectors μ ρ ha.1 K hK g x.property,
    smul_smul, show (μ.real (K : Set G) : ℂ)⁻¹ * ((μ (K : Set G)).toReal : ℂ) = 1 from
      inv_mul_cancel₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK),
    one_smul, map_sum, map_smul, hx, smul_eq_mul, mul_one] at he
  exact he

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
/-- Left translation permutes the right cosets in a double coset. -/
theorem kpCompactMean_invariant (g : G) [Fintype (Q g)] {Φ : G → ℂ}
    (hΦ : ∀ (a : G) (k : K), Φ (a * k) = Φ a) (u : K) :
    (∑ q : Q g, Φ (u.val * ((q.out : G) * g))) = ∑ q : Q g, Φ ((q.out : G) * g) := by
  refine Fintype.sum_equiv (MulAction.toPerm u : Equiv.Perm (Q g)) _ _ fun q => ?_
  let k := u * q.out
  let l := (u • q).out
  have he : (QuotientGroup.mk l : Q g) = QuotientGroup.mk k := by
    change (QuotientGroup.mk (u • q).out : Q g) = u • (QuotientGroup.mk q.out : Q g)
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
  have hm : g⁻¹ * ((l : G)⁻¹ * k) * g ∈ K := QuotientGroup.eq.mp he
  have hm' : ((l : G) * g)⁻¹ * ((k : G) * g) ∈ K := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc (l : G)⁻¹, ← mul_assoc]
    exact hm
  have h := hΦ ((l : G) * g) ⟨_,hm'⟩
  change Φ ((l.val * g) * ((l.val * g)⁻¹ * (k.val * g))) = _ at h
  rw [mul_inv_cancel_left] at h
  rw [← mul_assoc]
  exact h

end Corner

section Products

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {B : I → Type} [∀ i, Group (B i)] {U : ∀ i, Subgroup (B i)}
  {Φ Ψ : ∀ i, B i → ℂ}

/-- Replace the factors one at a time in a finite weighted sum. Compact
invariance is needed for each intermediate product. -/
theorem KPSameCompactMeans.sum_prod (h : ∀ i, KPSameCompactMeans (U i) (Φ i) (Ψ i))
    (c : J → ℂ) (t : ∀ i, J → B i)
    (hinv : ∀ (f : ∀ i, B i → ℂ), (∀ i, f i = Φ i ∨ f i = Ψ i) → ∀ (i : I) (u : U i),
      (∑ j, c j * (∏ k ∈ Finset.univ.erase i, f k (t k j)) * f i (u.val * t i j)) =
        ∑ j, c j * ∏ k, f k (t k j)) :
    (∑ j, c j * ∏ i, Φ i (t i j)) = ∑ j, c j * ∏ i, Ψ i (t i j) := by
  let F := fun (s : Finset I) i => if i ∈ s then Ψ i else Φ i
  have hs (s : Finset I) (i : I) : F s i = Φ i ∨ F s i = Ψ i := by
    by_cases hi : i ∈ s <;> simp [F, hi]
  let w := fun (s : Finset I) => ∑ j, c j * ∏ i, F s i (t i j)
  suffices hw : ∀ s, w ∅ = w s by simpa [w,F] using hw Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    refine ih.trans ?_
    let a := fun j => c j * ∏ k ∈ Finset.univ.erase i, F s k (t k j)
    have ha (s' : Finset I) (h' : s' = s ∨ s' = insert i s) (j : J) :
        a j = c j * ∏ k ∈ Finset.univ.erase i, F s' k (t k j) := by
      rcases h' with rfl | rfl
      · rfl
      · refine congrArg (c j * ·) (Finset.prod_congr rfl fun k hk => ?_)
        simp [F, (Finset.mem_erase.mp hk).1]
    have he (s' : Finset I) (h' : s' = s ∨ s' = insert i s) (u : U i) :
        (∑ j, a j * F s' i (u.val * t i j)) = w s' := by
      simp only [ha s' h']
      exact hinv _ (hs s') i u
    have hl (u : U i) : (∑ j, a j * Φ i (u.val * t i j)) = w s := by
      simpa only [show F s i = Φ i from ite_eq_right hi] using he s (.inl rfl) u
    have hr (u : U i) : (∑ j, a j * Ψ i (u.val * t i j)) = w (insert i s) := by
      simpa only [show F (insert i s) i = Ψ i from ite_eq_left (Finset.mem_insert_self _ _)] using
        he (insert i s) (.inr rfl) u
    have h1 := hl 1
    have h2 := hr 1
    simp only [Subgroup.coe_one, one_mul] at h1 h2
    exact h1.symm.trans (((h i) J a (t i) (fun u => (hl u).trans h1.symm)
      (fun u => (hr u).trans h2.symm)).trans h2)

end Products

end Langlands.KazhdanPatterson
