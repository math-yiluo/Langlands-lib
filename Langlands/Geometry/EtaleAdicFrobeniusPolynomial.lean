import Langlands.Geometry.LambdaAdicTorsionBound
import WeilConjectures.AlgebraicGeometry.ProEtale.IntegralAdicCohomology
import WeilConjectures.AlgebraicGeometry.ProEtale.ContinuousSheafPullback
import WeilConjectures.SixFunctors.ProEtale.Adic.AdicConstantHPullback

/-! # Integer polynomials in an automorphism pullback on finite-level `ℓ`-adic cohomology

For an automorphism `g` of a quasi-compact quasi-separated scheme `S` with finite pro-étale
cohomology groups `Hⁿ(S, ℤ/ℓᵐ)`, an integer polynomial `R` that kills the pullback `g^*` on
`Hⁱ(S, ℚ̄_ℓ)` kills `g^*` on every `Hⁱ(S, ℤ/ℓᵐ)` up to a power of `ℓ` independent of `m`
(`exists_pow_smul_aeval_finiteAdicH_eq_zero`).
-/

universe u

namespace Langlands.Geometry.EtaleAdicFrobeniusPolynomial

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale Polynomial
open Langlands.Geometry.LambdaAdicTorsionBound

variable {l : ℕ} [Fact l.Prime] {S : Scheme.{u}} (g : S ≅ S)

/-- The map `Hⁱ(S, ℤ_ℓ) ⟶ Hⁱ(S, ℚ̄_ℓ)` intertwines integer polynomials in the pullbacks `g^*`. -/
theorem integralToAdicConstantH_aeval (i : ℕ) (R : ℤ[X]) (x : IntegralAdicH S l i) :
    integralToAdicConstantH l S i (aeval (integralAdicHPullback g l i) R x) =
      aeval (adicConstantHPullback l g i) R (integralToAdicConstantH l S i x) :=
  map_aeval_apply (integralToAdicConstantH l S i)
    (fun y => (adicConstantHPullback_integralToAdicConstantH l g i y).symm) R x

/-- The reduction `Hⁱ(S, ℤ_ℓ) ⟶ Hⁱ(S, ℤ/ℓᵐ)` intertwines integer polynomials in the pullbacks
`g^*`. -/
theorem reduction_aeval (m i : ℕ) (R : ℤ[X]) (x : IntegralAdicH S l i) :
    reduction S l m i (aeval (integralAdicHPullback g l i) R x) =
      aeval (finiteAdicHPullback g l m i) R (reduction S l m i x) :=
  map_aeval_apply (reduction S l m i) (fun y => reduction_integralAdicHPullback g l m i y) R x

/-- **Uniform finite-level annihilation.** Let `S` be quasi-compact and quasi-separated with finite
groups `Hⁿ(S, ℤ/ℓᵐ)`, `g` an automorphism of `S`, and `R` an integer polynomial with
`R(g^*) = 0` on `Hⁱ(S, ℚ̄_ℓ)`. Then a single power `ℓᶜ` kills `R(g^*)` on `Hⁱ(S, ℤ/ℓᵐ)` for
every `m`. -/
theorem exists_pow_smul_aeval_finiteAdicH_eq_zero [CompactSpace S] [QuasiSeparatedSpace S]
    (hfin : ∀ m n, Finite (FiniteAdicH S l m n)) (i : ℕ) (R : ℤ[X])
    (hR : aeval (adicConstantHPullback l g i) R = 0) :
    ∃ c : ℕ, ∀ (m : ℕ) (y : FiniteAdicH S l m i),
      (l : ℤ_[l]) ^ c • aeval (finiteAdicHPullback g l m i) R y = 0 := by
  have hfg : ∀ n, Module.Finite ℤ_[l] (IntegralAdicH S l n) := fun n =>
    haveI := hfin 1 n
    module_finite_integralAdicH S l n (fun m k _ => hfin m k)
  obtain ⟨e₁, he₁⟩ := have := hfg (i + 1)
    exists_pow_smul_eq_zero_of_finite (p := l) (M := IntegralAdicH S l (i + 1))
  obtain ⟨e₀, he₀⟩ := have := hfg i
    exists_pow_smul_eq_zero_of_finite (p := l) (M := IntegralAdicH S l i)
  refine ⟨e₁ + e₀, fun m y => ?_⟩
  obtain ⟨x, hx⟩ := pow_smul_mem_range_reduction S l m i e₁ he₁ y
  have htors : ∃ k : ℕ, (l : ℤ_[l]) ^ k • aeval (integralAdicHPullback g l i) R x = 0 := by
    have := hfg i
    refine exists_pow_smul_eq_zero_of_isBaseChange (isBaseChange_integralToAdicConstantH l S i) ?_
    rw [integralToAdicConstantH_aeval, hR, LinearMap.zero_apply]
  have h0 := he₀ _ htors
  rw [pow_add, mul_comm, mul_smul, ← map_smul (aeval (finiteAdicHPullback g l m i) R), ← hx,
    ← reduction_aeval, ← map_smul (reduction S l m i), h0, map_zero]

/-- `R(g^*)` on `Hⁱ(S, ℤ/ℓᵐ)` computed as an endomorphism of the underlying abelian group. -/
theorem aeval_finiteAdicHPullback_apply (m i : ℕ) (R : ℤ[X]) (y : FiniteAdicH S l m i) :
    aeval (finiteAdicHPullback g l m i) R y =
      aeval (AddMonoidHom.toIntLinearMap (M := FiniteAdicH S l m i) (M₂ := FiniteAdicH S l m i)
        (continuousSheafHPullback g
          (ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l m : AddSubgroup ℤ_[l])) i)) R y := by
  refine aeval_apply_congr (fun _ => ?_) R y
  rfl

/-- **Uniform finite-level annihilation, additive form.** The conclusion of
`exists_pow_smul_aeval_finiteAdicH_eq_zero` for the pullback `continuousSheafHPullback` on the
groups `Hⁱ(S_proét, C(-, ℤ_ℓ / ℓᵐ))`, with `ℓᶜ` acting by `ℕ`-multiplication. -/
theorem exists_nsmul_aeval_continuousSheafHPullback_eq_zero [CompactSpace S]
    [QuasiSeparatedSpace S] (hfin : ∀ m n, Finite (FiniteAdicH S l m n)) (i : ℕ) (R : ℤ[X])
    (hR : aeval (adicConstantHPullback l g i) R = 0) :
    ∃ c : ℕ, ∀ (m : ℕ)
      (y : Sheaf.H (continuousSheaf S
        (ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l m : AddSubgroup ℤ_[l]))) i),
      (l ^ c) • aeval (continuousSheafHPullback g
        (ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l m : AddSubgroup ℤ_[l])) i).toIntLinearMap R y = 0 := by
  obtain ⟨c, hc⟩ := exists_pow_smul_aeval_finiteAdicH_eq_zero g hfin i R hR
  refine ⟨c, fun m (y : FiniteAdicH S l m i) => ?_⟩
  have h := hc m y
  rw [aeval_finiteAdicHPullback_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h
  exact h

section Product

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type) [∀ k, AddCommGroup (B k)]
  [∀ k, TopologicalSpace (B k)] [∀ k, DiscreteTopology (B k)] [∀ k, IsTopologicalAddGroup (B k)]

/-- **Finite products of coefficients.** If `N • R(g^*)` vanishes on `Hⁱ(S_proét, C(-, Bₖ))` for
each factor of a finite product `∏ₖ Bₖ` of discrete abelian groups, it vanishes on
`Hⁱ(S_proét, C(-, ∏ₖ Bₖ))`: a class splits along the projections and inclusions of the factors,
which commute with `g^*`. -/
theorem nsmul_aeval_continuousSheafHPullback_pi_eq_zero (i N : ℕ) (R : ℤ[X])
    (h : ∀ (k : ι) (y : Sheaf.H (continuousSheaf S (B k)) i),
      N • aeval (continuousSheafHPullback g (B k) i).toIntLinearMap R y = 0)
    (z : Sheaf.H (continuousSheaf S (∀ k, B k)) i) :
    N • aeval (continuousSheafHPullback g (∀ k, B k) i).toIntLinearMap R z = 0 := by
  let π : ∀ k, ContinuousAddMonoidHom (∀ k, B k) (B k) := fun k =>
    ⟨Pi.evalAddMonoidHom B k, continuous_apply k⟩
  let ι' : ∀ k, ContinuousAddMonoidHom (B k) (∀ k, B k) := fun k =>
    ⟨AddMonoidHom.single B k, continuous_of_discreteTopology⟩
  have hsum : ∑ k, (ι' k).comp (π k) = ContinuousAddMonoidHom.id (∀ k, B k) := by
    ext x k'
    let ev : ContinuousAddMonoidHom (∀ k, B k) (∀ k, B k) →+ (∀ k, B k) :=
      AddMonoidHom.mk' (fun φ => φ x) (fun φ ψ => ContinuousAddMonoidHom.add_apply φ ψ x)
    change ev (∑ k, (ι' k).comp (π k)) k' = x k'
    rw [map_sum, Finset.sum_apply]
    change ∑ j, (Pi.single j (x j) : ∀ k, B k) k' = x k'
    simp
  let Hz : (continuousSheaf S (∀ k, B k) ⟶ continuousSheaf S (∀ k, B k)) →+
      Sheaf.H (continuousSheaf S (∀ k, B k)) i :=
    AddMonoidHom.mk' (fun f => Sheaf.H.map f i z) (fun f f' => Sheaf.H.map_add_apply f f' z)
  have hz : z = ∑ k, Sheaf.H.map (continuousSheafMap S (ι' k)) i
      (Sheaf.H.map (continuousSheafMap S (π k)) i z) := by
    have h1 : z = Hz (continuousSheafMap S (ContinuousAddMonoidHom.id (∀ k, B k))) := by
      rw [continuousSheafMap_id]
      exact (Sheaf.H.map_id_apply z).symm
    rw [← hsum, continuousSheafMap_sum, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun k _ => ?_)
    change Sheaf.H.map (continuousSheafMap S ((ι' k).comp (π k))) i z = _
    rw [continuousSheafMap_comp, Sheaf.H.map_comp_apply]
  rw [hz, map_sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← map_aeval_apply (Sheaf.H.map (continuousSheafMap S (ι' k)) i)
      (a := (continuousSheafHPullback g (B k) i).toIntLinearMap)
      (b := (continuousSheafHPullback g (∀ k, B k) i).toIntLinearMap)
      (fun y => (continuousSheafHPullback_map g (ι' k) i y).symm) R, ← map_nsmul, h k, map_zero]

end Product

section Decomposition

variable (l) in
/-- `ℤ/ℓᵐ ≃ ℤ_ℓ / ℓᵐ` as additive groups. -/
noncomputable def zmodPowAddEquiv (m : ℕ) :
    ZMod (l ^ m) ≃+ ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l m : AddSubgroup ℤ_[l]) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (PadicInt.toZModPow (p := l) m).toAddMonoidHom
    (ZMod.ringHom_surjective _)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (by
      ext x
      change PadicInt.toZModPow m x = 0 ↔ x ∈ Ideal.span {(l : ℤ_[l]) ^ m}
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]))

variable (l) in
/-- **Finite abelian `ℓ`-groups.** A finite abelian group killed by a power of `ℓ` is isomorphic
to a finite product of groups `ℤ_ℓ / ℓᵐ`. -/
theorem exists_addEquiv_pi_quotient (G : Type*) [AddCommGroup G] [Finite G] (N : ℕ)
    (hN : ∀ x : G, l ^ N • x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ),
      Nonempty (G ≃+ ∀ k, ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l (m k) : AddSubgroup ℤ_[l])) := by
  classical
  obtain ⟨ι, fι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  have hpe : ∀ k, e k ≠ 0 → p k = l := by
    intro k hk
    have h1 := congrArg f (hN (f.symm (DirectSum.of (fun k => ZMod (p k ^ e k)) k 1)))
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero, ← map_nsmul] at h1
    have h2 : l ^ N • (1 : ZMod (p k ^ e k)) = 0 :=
      DirectSum.of_injective k (h1.trans (map_zero _).symm)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h2
    have h3 : p k ∣ l := (hp k).dvd_of_dvd_pow ((dvd_pow_self (p k) hk).trans h2)
    exact (Nat.prime_dvd_prime_iff_eq (hp k) (Fact.out : l.Prime)).1 h3
  let m : ι → ℕ := fun k => if p k = l then e k else 0
  have hm : ∀ k, p k ^ e k = l ^ m k := by
    intro k
    by_cases h : p k = l
    · simp [m, h]
    · have h' : e k = 0 := by
        by_contra h''
        exact h (hpe k h'')
      simp [m, h, h']
  exact ⟨ι, fι, m, ⟨f.trans ((DirectSum.linearEquivFunOnFintype ℤ ι _).toAddEquiv.trans
    (AddEquiv.piCongrRight fun k =>
      (ZMod.ringEquivCongr (hm k)).toAddEquiv.trans (zmodPowAddEquiv l (m k))))⟩⟩

end Decomposition

/-- **Uniform annihilation for all finite products of `ℤ_ℓ / ℓᵐ`.** Under the hypotheses of
`exists_pow_smul_aeval_finiteAdicH_eq_zero`, one natural number `ℓᶜ` kills `R(g^*)` on
`Hⁱ(S_proét, C(-, ∏ₖ ℤ_ℓ / ℓ^{mₖ}))` for every finite family `(mₖ)`. -/
theorem exists_nsmul_aeval_continuousSheafHPullback_pi_eq_zero [CompactSpace S]
    [QuasiSeparatedSpace S] (hfin : ∀ m n, Finite (FiniteAdicH S l m n)) (i : ℕ) (R : ℤ[X])
    (hR : aeval (adicConstantHPullback l g i) R = 0) :
    ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
      (z : Sheaf.H (continuousSheaf S
        (∀ k, ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l (m k) : AddSubgroup ℤ_[l]))) i),
      (l ^ c) • aeval (continuousSheafHPullback g
        (∀ k, ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l (m k) : AddSubgroup ℤ_[l]))
          i).toIntLinearMap R z = 0 := by
  obtain ⟨c, hc⟩ := exists_nsmul_aeval_continuousSheafHPullback_eq_zero g hfin i R hR
  exact ⟨c, fun ι _ _ m z => nsmul_aeval_continuousSheafHPullback_pi_eq_zero g
    (fun k => ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l (m k) : AddSubgroup ℤ_[l])) i _ R
    (fun k => hc (m k)) z⟩

end Langlands.Geometry.EtaleAdicFrobeniusPolynomial
