import Langlands.Shimura.Unitary.UnitaryBaseChangeNorm
import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Langlands.Shimura.Unitary.KottwitzSatakeDominant

/-! # Geometric exponents of the multiplier-one torus

See `UnitaryBaseChangeGeometricExponents.md`.
-/

noncomputable section

open NumberField
open Langlands.Global.AdelicFunctoriality

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open CentralSimpleUnitaryData KottwitzUnramified KottwitzDual KottwitzLocal

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {n p : ℕ} [Fact p.Prime]
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
  (θ : ℂ →+* PadicAlgCl p)

local notation "vₚ" => rationalPrimePlace p
local notation "Λ" => localCocharacters E K vₚ n
local notation "Λ₀" => unitaryCocharacters E K vₚ n
local notation "W" => FinitePlacesAbove K vₚ

/-- The embedding coordinates on the multiplier-one cocharacter lattice. -/
def unitaryGeometricExponent : Λ₀ →+ Cocharacter E n :=
  (embeddingCocharHom θ Φ).comp (unitaryCocharacters E K vₚ n).subtype

include hΦ in
theorem unitaryGeometricExponent_injective :
    Function.Injective (unitaryGeometricExponent (n := n) (p := p) (K := K) (Φ := Φ) θ) :=
  (embeddingCochar_injective (p := p) θ hΦ n).comp Subtype.val_injective

/-- At every complex label, the geometric exponent is the coordinate at its induced place. -/
theorem labelledExponent_embeddingCochar (m : Λ) (i : K →+* ℂ) (k : Fin n) :
    labelledExponent hΦ (embeddingCochar θ Φ m) i k = m.1.1 (harrisPlace p θ i) k := by
  obtain ⟨⟨τ, b⟩, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective i
  cases b
  · have hi : cmFactorEmbeddingEquiv Φ hΦ (τ, false) = ComplexEmbedding.conjugate (Φ τ) := by
      simp [cmFactorEmbedding]
    rw [labelledExponent, Equiv.symm_apply_apply, hi, harrisPlace_conjugate E]
    change m.1.2 - m.1.1 (harrisPlace p θ (Φ τ)) k.rev = _
    have he := m.2 (harrisPlace p θ (Φ τ)) k.rev
    rw [Fin.rev_rev] at he
    omega
  · rw [labelledExponent, Equiv.symm_apply_apply]
    rfl

theorem embeddingCochar_frobenius_fixed (m : Λ) :
    cocharPullback n (frobeniusCMPerm hΦ θ ^ 1) (embeddingCochar θ Φ m) =
      embeddingCochar θ Φ m := by
  apply (labelledExponent_frobenius_iff hΦ 1 _).2
  intro i k
  simp only [labelledExponent_embeddingCochar hΦ θ, harrisPlace_frobeniusPerm_pow]

omit [IsTotallyComplex K] in
private theorem harrisPlaceFibre_card (hp : IsUnramifiedAt vₚ K) (w : W) :
    (harrisPlaceFibre p θ w).card = inertiaDegree w := by
  obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w
  have h := frobeniusOrbitsArePlaces_of_isUnramifiedAt p θ hp i
  have hf : harrisPlaceFibre p θ (harrisPlace p θ i) = frobeniusOrbit K p θ i := by
    ext j
    rw [mem_harrisPlaceFibre, mem_frobeniusOrbit]
    exact h.2 j
  rw [hf, card_frobeniusOrbit, h.1]

include hΦ in
/-- The two conjugate labels contribute equally to the root pairing of a multiplier-one
cocharacter. Grouping by places inserts the residue degree in the local pairing. -/
theorem rhoPairing_unitaryGeometricExponent (hp : IsUnramifiedAt vₚ K) (m : Λ₀) :
    rhoPairing (unitaryExponentHom m) =
      2 * twoRhoPairing (unitaryGeometricExponent (Φ := Φ) θ m) := by
  classical
  let a := unitaryGeometricExponent (Φ := Φ) θ m
  let c (k : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (k : ℤ)
  let F (i : K →+* ℂ) : ℤ := ∑ k, c k * labelledExponent hΦ a i k
  have hl (i : K →+* ℂ) (k : Fin n) :
      labelledExponent hΦ a i k = unitaryExponentHom m (harrisPlace p θ i) k :=
    labelledExponent_embeddingCochar hΦ θ m.1 i k
  calc
    rhoPairing (unitaryExponentHom m) = ∑ i, F i := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (fun i _ => Finset.mem_univ (harrisPlace p θ i)) F]
      unfold rhoPairing
      apply Finset.sum_congr rfl
      intro w _
      calc
        (∑ k, (inertiaDegree w : ℤ) * unitaryExponentHom m w k * c k) =
            (inertiaDegree w : ℤ) * ∑ k, c k * unitaryExponentHom m w k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        _ = _ := by
          rw [← harrisPlaceFibre_card θ hp w, ← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro i hi
          rw [mem_harrisPlaceFibre] at hi
          simp only [F, hl, hi]
    _ = 2 * twoRhoPairing a := by
      rw [← Equiv.sum_comp (cmFactorEmbeddingEquiv Φ hΦ) F, Fintype.sum_prod_type,
        twoRhoPairing, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      have hn : (∑ k, c k * (0 - a.2 τ k.rev)) = ∑ k, c k * a.2 τ k := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
        simp only [c, Fin.revPerm_apply, Fin.val_rev]
        have hk := k.isLt
        have he : (((n - ((k : ℕ) + 1) : ℕ)) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by omega
        rw [he]
        ring
      simp only [F, Fintype.sum_bool, labelledExponent, Equiv.symm_apply_apply, cocharExtend,
        Bool.false_eq_true, ite_false, ite_true]
      have ha : a.1 = 0 := m.2
      rw [ha, hn, two_mul]

private def geometricWeylInverse (w : (E →+* ℝ) → Equiv.Perm (Fin n))
    (x : (E →+* ℝ) × Bool) : Equiv.Perm (Fin n) :=
  if x.2 then (w x.1).symm else Fin.revPerm.trans ((w x.1).symm.trans Fin.revPerm)

omit [NumberField E] [IsTotallyReal E] in
private theorem geometricWeylInverse_cmSwap (w : (E →+* ℝ) → Equiv.Perm (Fin n))
    (x : (E →+* ℝ) × Bool) (k : Fin n) :
    geometricWeylInverse w (cmSwap _ x) k = (geometricWeylInverse w x k.rev).rev := by
  obtain ⟨τ, b⟩ := x
  cases b <;> simp [geometricWeylInverse]

omit [NumberField E] [IsTotallyReal E] in
private theorem geometricWeylInverse_fixed {w : (E →+* ℝ) → Equiv.Perm (Fin n)}
    {G : CMPerm (E →+* ℝ)} (hw : IsGaloisFixedWeylElement G w) (x : (E →+* ℝ) × Bool) :
    geometricWeylInverse w ((G : Equiv.Perm _) x) = geometricWeylInverse w x := by
  have ht (τ : E →+* ℝ) (k : Fin n) :
      geometricWeylInverse w ((G : Equiv.Perm _) (τ, true)) k =
        geometricWeylInverse w (τ, true) k := by
    rw [CMPerm.apply_eq_base]
    have he := (isGaloisFixedWeylElement_iff G w).mp hw τ k
    cases h : CMPerm.crosses G τ
    · simpa [geometricWeylInverse, cocharIndexPerm, h] using he
    · simpa [geometricWeylInverse, cocharIndexPerm, h] using congrArg Fin.rev he
  refine Equiv.ext fun k => ?_
  obtain ⟨τ, b⟩ := x
  cases b
  · change geometricWeylInverse w ((G : Equiv.Perm _) (cmSwap _ (τ, true))) k =
      geometricWeylInverse w (cmSwap _ (τ, true)) k
    rw [CMPerm.apply_cmSwap, geometricWeylInverse_cmSwap, geometricWeylInverse_cmSwap, ht]
  · exact ht τ k

/-- A Frobenius-fixed geometric Weyl element determines a relative permutation at each place
and acts on the geometric image of the norm by those permutations. -/
theorem exists_geometricWeyl_norm (hp : IsUnramifiedAt vₚ K)
    {w : (E →+* ℝ) → Equiv.Perm (Fin n)}
    (hw : IsGaloisFixedWeylElement (frobeniusCMPerm hΦ θ) w) :
    ∃ s : localWeylGroup E K vₚ n, ∀ b : Exponents K n p,
      unitaryGeometricExponent (Φ := Φ) θ (normExponentHom E (linearWeylAct s.1 b)) =
        KottwitzLocal.weylAct w (unitaryGeometricExponent (Φ := Φ) θ (normExponentHom E b)) := by
  let e := cmFactorEmbeddingEquiv Φ hΦ
  let r (i : K →+* ℂ) := geometricWeylInverse w (e.symm i)
  have hF (i : K →+* ℂ) : r (frobeniusPerm K p θ i) = r i := by
    obtain ⟨x, rfl⟩ := e.surjective i
    have he : frobeniusPerm K p θ (e x) =
        e ((frobeniusCMPerm hΦ θ : Equiv.Perm _) x) := by
      rw [frobeniusCMPerm, CMPerm.ofEmbeddingPerm_apply]
    simpa only [r, he, Equiv.symm_apply_apply] using
      geometricWeylInverse_fixed hw x
  have hFpow (d : ℕ) (i : K →+* ℂ) : r ((frobeniusPerm K p θ ^ d) i) = r i := by
    induction d with
    | zero => rfl
    | succ d ih => rw [pow_succ', Equiv.Perm.mul_apply, hF, ih]
  have hfib (i j : K →+* ℂ) (hij : harrisPlace p θ j = harrisPlace p θ i) :
      r j = r i := by
    obtain ⟨d, rfl⟩ :=
      ((frobeniusOrbitsArePlaces_of_isUnramifiedAt p θ hp i).2 j).mp hij
    exact hFpow d i
  let pick (v : W) := (harrisPlace_surjective p θ v).choose
  have hpick (v : W) : harrisPlace p θ (pick v) = v :=
    (harrisPlace_surjective p θ v).choose_spec
  have hc (i : K →+* ℂ) (k : Fin n) :
      r (ComplexEmbedding.conjugate i) k.rev = (r i k).rev := by
    simp only [r, e, cmFactorEmbeddingEquiv_symm_conjugate hΦ,
      geometricWeylInverse_cmSwap, Fin.rev_rev]
  let s : localWeylGroup E K vₚ n :=
    ⟨fun v => r (pick v), fun v k => by
      have he : r (pick (placeConj (E := E) vₚ v)) =
          r (ComplexEmbedding.conjugate (pick v)) :=
        hfib _ _ (by rw [hpick, harrisPlace_conjugate E, hpick])
      change r (pick (placeConj (E := E) vₚ v)) k.rev = (r (pick v) k).rev
      rw [he, hc]⟩
  refine ⟨s⁻¹, fun b => Prod.ext rfl ?_⟩
  funext τ k
  have hτ : r (Φ τ) = (w τ).symm := by
    change geometricWeylInverse w (e.symm (e (τ, true))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change normExponents E (linearWeylAct (s⁻¹).1 b) (harrisPlace p θ (Φ τ)) k =
    normExponents E b (harrisPlace p θ (Φ τ)) ((w τ).symm k)
  rw [normExponents_linearWeylAct s⁻¹]
  change normExponents E b (harrisPlace p θ (Φ τ)) (r (pick (harrisPlace p θ (Φ τ))) k) = _
  rw [hfib (Φ τ) _ (hpick _), hτ]

end Langlands.Shimura.UnitaryFundamentalLemma
