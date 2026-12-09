import Langlands.KTheory.NumberFieldIdelicHilbertArtin
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormOneCompact
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SUnitKummerNormRealization

/-!
# Orthogonality to the principal idèles

Hilbert reciprocity gives one inclusion in the orthogonality criterion. For the
other, an annihilating idèle has trivial Artin symbol in each full S-unit Kummer
extension. The resulting local power and unit conditions force its class to be
a power by compactness of the norm-one idèle classes and of the integral finite
idèles.
-/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain GlobalClassFieldTheory
open ClassFieldAxiom GlobalClassFields Reciprocity KummerTheory
open scoped NumberField IsMulCommutative NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- Trivial pairing with the principal idèles of the supported units forces membership
in the corresponding idele-class power-local-unit subgroup. -/
theorem mem_powerLocalUnit_of_hilbert_sUnit
    (n : ℕ+) [NeZero (n : ℕ)] (hn : 1 < (n : ℕ))
    (hζ : (primitiveRoots (n : ℕ) K).Nonempty) (a : IdeleGroup K)
    (seed : Finset (HeightOneSpectrum (𝓞 K)))
    (ha : ∀ b : SUnitGroup (K := K) (sUnitKummerNormSupport (K := K) n seed),
      ideleHilbertPairing hζ a (IdeleGroup.principalIdele K (b : Kˣ)) = 1) :
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a ∈
      ideleClassPowerLocalUnitSubgroup n (sUnitKummerNormSupport n seed) ∅ := by
  classical
  let Ω := AlgebraicClosure K
  let : IsSepClosure K Ω := IsSepClosure.of_isAlgClosure_of_perfectField K Ω
  have hnK : ((n : ℕ) : K) ≠ 0 := by exact_mod_cast n.ne_zero
  let S := sUnitKummerNormSupport (K := K) n seed
  let E := fullSUnitKummerExtension (K := K) (Omega := Ω) n S
  let : FiniteDimensional K E := fullSUnitKummerExtension_finiteDimensional n hnK hζ S
  let : IsGalois K E := fullSUnitKummerExtension_isGalois n S
  let : NumberField E := NumberField.of_module_finite K E
  let eG : Gal(E / K) ≃* (Fin (totalPlaceCard (K := K) S) → Multiplicative (ZMod (n : ℕ))) :=
    fullSUnitKummerExtensionGaloisEquivPiZMod (Omega := Ω) n hnK hζ S
  let : IsAbelianGalois K E :=
    { is_comm.comm := fun σ τ => eG.injective (by simpa only [map_mul] using mul_comm (eG σ) (eG τ)) }
  obtain ⟨T, hT, hgen⟩ :=
    exists_finset_fullSUnitKummerExtensionRoots_adjoin_eq_top (Omega := Ω) n hnK hζ S
  let σ : Gal(E / K) := (globalArtinMonoidHom (L := E) a)⁻¹
  have hfix : ∀ β ∈ (T : Set E), σ • β = β := by
    intro β hβT
    obtain ⟨b, hb⟩ := hT β hβT
    have hβ : β ^ (n : ℕ) = algebraMap K E (b.1 : K) := by
      apply (algebraMap E Ω).injective
      rw [map_pow, ← IsScalarTower.algebraMap_apply]
      exact hb
    have hbpair : ideleHilbertPairing hζ a (IdeleGroup.principalIdele K b.1) = 1 := by
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp b.property
      obtain ⟨c, rfl⟩ := (mem_unitNthPowersSubgroup_iff n).mp hz
      have hy' := ha (⟨y, hy⟩ : SUnitGroup (K := K) S)
      change ideleHilbertPairing hζ a (IdeleGroup.principalIdele K y) = 1 at hy'
      simp only [← hyz, map_mul, map_pow, hy', one_mul]
      apply Subtype.ext
      exact (mem_rootsOfUnity _ _).mp
        (ideleHilbertPairing hζ a (IdeleGroup.principalIdele K c)).property
    have hχ : kummerCharacter hζ hβ σ = 1 :=
      (ideleHilbertPairing_principalIdele_eq_kummerCharacter hζ a hβ).symm.trans hbpair
    have hβ₀ : β ≠ 0 := (pow_ne_zero_iff n.ne_zero).mp (hβ ▸
      (_root_.map_ne_zero (algebraMap K E)).2 b.1.ne_zero)
    have he := algebraMap_kummerCharacter hζ hβ σ
    rw [hχ] at he
    change 1 = σ β / β at he
    change σ β = β
    simpa only [one_mul] using (div_eq_iff hβ₀).mp he.symm
  have hall : ∀ β ∈ IntermediateField.adjoin K (T : Set E), σ • β = β :=
    (IntermediateField.forall_mem_adjoin_smul_eq_self_iff K σ).mpr hfix
  rw [hgen] at hall
  have hσ : σ = 1 := AlgEquiv.ext fun β => hall β (by trivial)
  have hnorm := (globalIdeleClassArtinMonoidHom_eq_one_iff (K := K) (L := E)
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a)).mp
    (by rw [globalIdeleClassArtinMonoidHom_mk]; exact inv_eq_one.mp hσ)
  rwa [fullSUnitKummerExtension_ideleClassNormRange_eq_powerLocalUnit (Omega := Ω) n hn hζ seed]
    at hnorm

private theorem exists_pow_mul_integral_of_mem_powerLocalUnit
    (n : ℕ+) (S : Finset (HeightOneSpectrum (𝓞 K))) (c : IdeleClassGroup K)
    (hc : c ∈ ideleClassPowerLocalUnitSubgroup n S ∅) :
    ∃ (z : IdeleClassGroup K) (u : FiniteIdeleGroup.integralSubgroup (K := K)),
      c = z ^ (n : ℕ) * QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (1, u.1) ∧
      ∀ v ∈ S, u.1 v = 1 := by
  classical
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  obtain ⟨a, ha, rfl⟩ := (mem_ideleClassPowerLocalUnitSubgroup_iff n S ∅ c).mp hc
  obtain ⟨hinf, hfin, hout⟩ := (mem_idelePowerLocalUnitSubgroup_iff n S ∅ a).mp ha
  choose x hx using hinf
  choose y hy using hfin
  let y' (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ :=
    if hv : v ∈ S then y v hv else 1
  let z : IdeleGroup K := (ContinuousMulEquiv.piUnits.symm x, ⟨y',
    S.eventually_cofinite_notMem.mono fun v hv => by
      rw [show y' v = 1 from dite_eq_right hv]
      exact Subgroup.one_mem _⟩)
  let w := a / z ^ (n : ℕ)
  have hinf' : w.1 = 1 := by
    apply (ContinuousMulEquiv.piUnits (M := fun v : InfinitePlace K => v.Completion)).injective
    funext v
    change IdeleGroup.infiniteComponent v w = IdeleGroup.infiniteComponent v 1
    rw [map_one, map_div, map_pow,
      show IdeleGroup.infiniteComponent v z = x v from
        congrFun (ContinuousMulEquiv.piUnits.apply_symm_apply x) v]
    exact div_eq_one.mpr (hx v).symm
  have hfin' (v : HeightOneSpectrum (𝓞 K)) :
      w.2 v = IdeleGroup.finiteComponent v a / y' v ^ (n : ℕ) := by
    change IdeleGroup.finiteComponent v w = _
    rw [map_div, map_pow]
    rfl
  have hS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) : w.2 v = 1 := by
    rw [hfin', show y' v = y v hv from dite_eq_left hv]
    exact div_eq_one.mpr (hy v hv).symm
  have hw : w.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) := by
    rw [FiniteIdeleGroup.mem_integralSubgroup_iff]
    intro v
    by_cases hv : v ∈ S
    · rw [hS v hv]
      exact Subgroup.one_mem _
    · rw [hfin', show y' v = 1 from dite_eq_right hv, one_pow, div_one]
      exact hout v (by simpa only [Finset.union_empty] using hv)
  have hprod : a = z ^ (n : ℕ) * (1, w.2) := by
    rw [← hinf', Prod.mk.eta]
    exact (mul_div_cancel _ _).symm
  refine ⟨q z, ⟨w.2, hw⟩, ?_, hS⟩
  change q a = q z ^ (n : ℕ) * q (1, w.2)
  rw [← map_pow, ← map_mul, ← hprod]

private theorem exists_pow_of_forall_approx
    (n : ℕ+) (c : IdeleClassGroup K)
    (h : ∀ seed : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (z : IdeleClassGroup K) (u : FiniteIdeleGroup.integralSubgroup (K := K)),
        c = z ^ (n : ℕ) * QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (1, u.1) ∧
        ∀ v ∈ seed, u.1 v = 1) :
    ∃ z : IdeleClassGroup K, z ^ (n : ℕ) = c := by
  classical
  let U := FiniteIdeleGroup.integralSubgroup (K := K)
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  let I (u : U) : IdeleClassGroup K := q (1, u.1)
  have hIc : Continuous I :=
    QuotientGroup.continuous_mk.comp (continuous_const.prodMk continuous_subtype_val)
  let N := IdeleClassGroup.absoluteNorm (K := K)
  have hN (u : U) : N (I u) = 1 := by
    change IdeleClassGroup.absoluteNorm (q (1, u.1)) = 1
    rw [IdeleClassGroup.absoluteNorm_mk, IdeleGroup.absoluteNorm_apply,
      IdeleGroup.finite_absoluteNorm_eq_one_of_integral u.1 u.2]
    simp
  obtain ⟨z₀, u₀, hz₀, _⟩ := h ∅
  have hNpow {z : IdeleClassGroup K} {u : U} (hz : c = z ^ (n : ℕ) * I u) :
      N z ^ (n : ℕ) = N c := by
    rw [hz, map_mul, map_pow, hN, mul_one]
  let T := (fun z : IdeleClassGroup K => (z₀ * z) ^ (n : ℕ)) ''
    (IdeleClassGroup.normOneSubgroup (K := K) : Set (IdeleClassGroup K))
  have hT : IsClosed T :=
    ((IdeleClassGroup.normOneSubgroup_isCompact (K := K)).image
      ((continuous_const.mul continuous_id).pow (n : ℕ))).isClosed
  let F (seed : Finset (HeightOneSpectrum (𝓞 K))) : Set U :=
    {u | c / I u ∈ T ∧ ∀ v ∈ seed, u.1 v = 1}
  have hF (seed) : IsClosed (F seed) := by
    change IsClosed ({u : U | c / I u ∈ T} ∩ {u : U | ∀ v ∈ seed, u.1 v = 1})
    refine (hT.preimage (continuous_const.div' hIc)).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq ((RestrictedProduct.continuous_eval v).comp continuous_subtype_val)
        continuous_const
  have hFne (seed) : (F seed).Nonempty := by
    obtain ⟨z, u, hz, hseed⟩ := h seed
    have hz' : c = z ^ (n : ℕ) * I u := hz
    have hNz : N z = N z₀ := by
      have he := (hNpow hz').trans (hNpow (u := u₀) hz₀).symm
      apply Units.ext
      exact pow_left_injective n.ne_zero (congrArg (fun t : ℝ≥0ˣ => (t : ℝ≥0)) he)
    refine ⟨u, ⟨⟨z₀⁻¹ * z, ?_, ?_⟩, hseed⟩⟩
    · change N (z₀⁻¹ * z) = 1
      rw [map_mul, map_inv, hNz, inv_mul_cancel]
    · change (z₀ * (z₀⁻¹ * z)) ^ (n : ℕ) = c / I u
      rw [mul_inv_cancel_left z₀ z, hz', mul_div_cancel_right]
  have hdir : Directed (· ⊇ ·) F := by
    intro seed seed'
    exact ⟨seed ∪ seed',
      fun _ hu => ⟨hu.1, fun v hv => hu.2 v (Finset.mem_union_left _ hv)⟩,
      fun _ hu => ⟨hu.1, fun v hv => hu.2 v (Finset.mem_union_right _ hv)⟩⟩
  let : CompactSpace U :=
    isCompact_iff_compactSpace.mp (FiniteIdeleGroup.isCompact_integralSubgroup (K := K))
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hdir hFne (fun seed => (hF seed).isCompact) hF
  have hu₁ : u.1 = 1 := by
    apply RestrictedProduct.ext
    intro v
    exact (Set.mem_iInter.mp hu {v}).2 v (Finset.mem_singleton_self v)
  have hc : c ∈ T := by
    have hc' := (Set.mem_iInter.mp hu ∅).1
    change c / q (1, u.1) ∈ T at hc'
    rw [hu₁, ← Prod.one_eq_mk, map_one, div_one] at hc'
    exact hc'
  obtain ⟨z, _, hz⟩ := hc
  exact ⟨z₀ * z, hz⟩

/-- An idèle pairs trivially with every principal idèle precisely when it is a
principal idèle times an `n`-th power. -/
theorem forall_ideleHilbertPairing_principalIdele_eq_one_iff
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (a : IdeleGroup K) :
    (∀ b : Kˣ, ideleHilbertPairing hζ a (IdeleGroup.principalIdele K b) = 1) ↔
      a ∈ IdeleGroup.principalSubgroup K ⊔ (powMonoidHom (α := IdeleGroup K) n).range := by
  constructor
  · intro ha
    by_cases hn : n = 1
    · subst n
      exact Subgroup.mem_sup.mpr ⟨1, Subgroup.one_mem _, a, ⟨a, pow_one a⟩, one_mul a⟩
    let m : ℕ+ := ⟨n, NeZero.pos n⟩
    have hm : 1 < (m : ℕ) := lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn)
    let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
    obtain ⟨z, hz⟩ := exists_pow_of_forall_approx m (q a) (fun seed => by
      obtain ⟨y, u, hy, hu⟩ :=
        exists_pow_mul_integral_of_mem_powerLocalUnit m (sUnitKummerNormSupport m seed) (q a)
          (mem_powerLocalUnit_of_hilbert_sUnit m hm hζ a seed (fun b => ha b))
      exact ⟨y, u, hy, fun v hv => hu v (subset_sUnitKummerNormSupport m seed hv)⟩)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup K) z
    have hx : a / x ^ n ∈ IdeleGroup.principalSubgroup K := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (a / x ^ n) = 1
      rw [map_div, map_pow, show q x ^ n = q a from hz, div_self']
    exact Subgroup.mem_sup.mpr ⟨a / x ^ n, hx, x ^ n, ⟨x, rfl⟩, div_mul_cancel _ _⟩
  · rintro ha b
    obtain ⟨_, ⟨c, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp ha
    rw [map_mul, MonoidHom.mul_apply, ideleHilbertPairing_principalIdele, one_mul]
    change ideleHilbertPairing hζ (x ^ n) (IdeleGroup.principalIdele K b) = 1
    rw [map_pow, MonoidHom.pow_apply]
    apply Subtype.ext
    exact (mem_rootsOfUnity _ _).mp (ideleHilbertPairing hζ x (IdeleGroup.principalIdele K b)).2

end Langlands.KTheory
