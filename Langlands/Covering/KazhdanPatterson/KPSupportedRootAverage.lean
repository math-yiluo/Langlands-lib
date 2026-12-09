import Langlands.KTheory.NumberFieldIdelicHilbertOrthogonality
import Mathlib.RingTheory.IntegralDomain

/-! # The finite average on supported root power classes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain GlobalClassFieldTheory
open ClassFieldAxiom GlobalClassFields KummerTheory Reciprocity Langlands.KTheory
open scoped NumberField

universe u

section FiniteAverage

variable {G : Type*} [CommGroup G] [Fintype G]

private theorem sum_eq_card_mul_of_pairing (P : Subgroup G) (B : G →* G →* ℂˣ)
    (horth : ∀ x : G, (∀ y ∈ P, B x y = 1) ↔ x ∈ P) (F : G → ℂ)
    (hF : ∀ (y : P) (x : G), F ((y : G) * x) = (B x y : ℂ) * F x) :
    ∑ x, F x = (Nat.card P : ℂ) * F 1 := by
  classical
  let : Fintype P := Fintype.ofFinite P
  have hP : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum (x : G) : ∑ y : P, F ((y : G) * x) =
      if x ∈ P then (Fintype.card P : ℂ) * F 1 else 0 := by
    by_cases hx : x ∈ P
    · have hFx : F x = F 1 := by
        simpa [map_one] using hF ⟨x, hx⟩ 1
      simp [hF, (horth x).mpr hx, hFx, hx, nsmul_eq_mul]
    · let χ := (Units.coeHom ℂ).comp ((B x).comp P.subtype)
      have hχ : χ ≠ 1 := by
        intro he
        apply hx
        apply (horth x).mp
        intro y hy
        exact Units.ext (DFunLike.congr_fun he (⟨y, hy⟩ : P))
      simp only [hF, ite_eq_right hx, ← Finset.sum_mul]
      change (∑ y : P, χ y) * F x = 0
      rw [sum_hom_units_eq_zero χ hχ, zero_mul]
  apply mul_left_cancel₀ hP
  calc
    (Fintype.card P : ℂ) * ∑ x, F x = ∑ _ : P, ∑ x, F x := by
      simp [nsmul_eq_mul]
    _ = ∑ y : P, ∑ x, F ((y : G) * x) :=
      Finset.sum_congr rfl fun y _ => (Equiv.sum_comp (Equiv.mulLeft (y : G)) F).symm
    _ = ∑ x : G, if x ∈ P then (Fintype.card P : ℂ) * F 1 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => hsum x
    _ = (Fintype.card P : ℂ) * ((Nat.card P : ℂ) * F 1) := by
      rw [← Finset.sum_filter]
      calc
        _ = ∑ _ : P, (Fintype.card P : ℂ) * F 1 :=
          Finset.sum_subtype _ (fun x => by simp) _
        _ = _ := by simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

end FiniteAverage

section Supported

variable {K : Type u} [Field K] [NumberField K]

/-- Idèles that are units outside the indicated finite places. -/
abbrev supportedRootIdeles (K : Type u) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) :=
  let T : Finset (HeightOneSpectrum (𝓞 K)) := ∅
  IdeleGroup.supportedAt (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))

/-- Local power classes at all infinite places and at the finite places of `S`. -/
abbrev SupportedRootClasses (K : Type u) [Field K] [NumberField K] (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  supportedRootIdeles K S ⧸ supportedIdelePowerLocalUnitSubgroup (K := K) n S ∅

/-- The image of principal idèles in the supported local power classes. -/
def supportedPrincipalRootClasses (n : ℕ+) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (SupportedRootClasses K n S) :=
  (supportedPrincipalIdeleSubgroup (K := K) S ∅).map
    (QuotientGroup.mk' (supportedIdelePowerLocalUnitSubgroup (K := K) n S ∅))

private theorem card_supportedPrincipalRootClasses (n : ℕ+)
    (hζ : (primitiveRoots (n : ℕ) K).Nonempty) (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let S := sUnitKummerNormSupport (K := K) n seed
    Nat.card (supportedPrincipalRootClasses (K := K) n S) =
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  intro S
  classical
  let U := supportedRootIdeles K S
  let H := supportedIdelePowerLocalUnitSubgroup (K := K) n S ∅
  let P := supportedPrincipalIdeleSubgroup (K := K) S ∅
  let f : P →* U ⧸ H := (QuotientGroup.mk' H).comp P.subtype
  have hker : f.ker = H.subgroupOf P := by
    ext p
    exact QuotientGroup.eq_one_iff _
  have hrange : f.range = supportedPrincipalRootClasses (K := K) n S := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    rfl
  have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [hker, hrange] at hcard
  have hLarge : U ⊔ IdeleGroup.principalSubgroup K = ⊤ := by
    simpa [U, supportedRootIdeles, S] using
      supportedAt_sUnitKummerNormSupport_sup_principalSubgroup_eq_top (K := K) n seed
  have hlocal : Nat.card (U ⧸ H) = (n : ℕ) ^ (2 * totalPlaceCard (K := K) S) :=
    card_supportedIdeleQuotient_eq_power_two_totalPlaceCard n hζ S ∅
      (fun v hv => mem_sUnitKummerNormSupport_of_asIdeal_dvd_natCast n seed hv)
  have hclass := card_ideleClassPowerLocalUnitQuotient_on_kummerNormSupport n hζ seed
  have h := card_supportedPrincipalQuotient_mul_card_ideleClassQuotient n S ∅ hLarge
  change Nat.card (P ⧸ H.subgroupOf P) * _ = Nat.card (U ⧸ H) at h
  rw [hcard, hclass, hlocal, two_mul, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos n.pos _) h

private theorem ideleHilbertPairing_eq_one_of_powerLocalUnit {n : ℕ+} [NeZero (n : ℕ)]
    (hζ : (primitiveRoots (n : ℕ) K).Nonempty) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ a ∈ placeUnits K (.inl v),
      ∀ b ∈ placeUnits K (.inl v), placeSteinbergSymbol hζ (.inl v) a b = 1)
    {a b : IdeleGroup K} (ha : a ∈ idelePowerLocalUnitSubgroup (K := K) n S ∅)
    (hb : b ∈ supportedRootIdeles K S) :
    ideleHilbertPairing hζ a b = 1 := by
  obtain ⟨hainf, haS, haout⟩ := (mem_idelePowerLocalUnitSubgroup_iff n S ∅ a).mp ha
  have hpow (v : NumberFieldPlace K) (x : (placeCompletion K v)ˣ)
      (hx : idelePlaceComponent v a = x ^ (n : ℕ)) : ideleHilbertFactor hζ a b v = 1 := by
    change placeHilbertPairing hζ v (idelePlaceComponent v a) (idelePlaceComponent v b) = 1
    rw [hx, map_pow, MonoidHom.pow_apply]
    apply Subtype.ext
    exact (mem_rootsOfUnity _ _).mp (placeHilbertPairing hζ v x (idelePlaceComponent v b)).property
  rw [ideleHilbertPairing_apply]
  apply finprod_eq_one_of_forall_eq_one
  rintro (v | w)
  · by_cases hv : v ∈ S
    · obtain ⟨x, hx⟩ := haS v hv
      apply hpow (.inl v) (finitePlaceLocalArtinInputMonoidHom v x)
      change finitePlaceLocalArtinInputMonoidHom v (IdeleGroup.finiteComponent v a) = _
      exact (congrArg (finitePlaceLocalArtinInputMonoidHom v) hx.symm).trans
        (map_pow (finitePlaceLocalArtinInputMonoidHom v) x (n : ℕ))
    · apply hS v hv
      · exact localArtinInput_mem_finitePlaceUnits v _ (haout v (by simpa using hv))
      · exact localArtinInput_mem_finitePlaceUnits v _ (hb v (by simpa using hv))
  · obtain ⟨x, hx⟩ := hainf w
    exact hpow (.inr w) x hx.symm

/-- On a sufficiently large finite support, the Hilbert pairing of power classes has the
principal classes as their own annihilator, with the indicated cardinality. A sum of a
coefficient with the corresponding translation law is that cardinality times its value at one. -/
def KPSupportedRootAverageStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ+) [NeZero (n : ℕ)],
    1 < (n : ℕ) → ∀ (hζ : (primitiveRoots (n : ℕ) K).Nonempty)
      (seed : Finset (HeightOneSpectrum (𝓞 K))),
      ∃ S : Finset (HeightOneSpectrum (𝓞 K)), seed ⊆ S ∧
        let U := supportedRootIdeles K S
        let H := supportedIdelePowerLocalUnitSubgroup (K := K) n S ∅
        let Q := SupportedRootClasses K n S
        let P := supportedPrincipalRootClasses (K := K) n S
        ∃ B : Q →* Q →* rootsOfUnity (n : ℕ) K,
          (∀ a b : U, B (QuotientGroup.mk' H a) (QuotientGroup.mk' H b) =
            ideleHilbertPairing hζ (a : IdeleGroup K) (b : IdeleGroup K)) ∧
          (∀ x : Q, (∀ y ∈ P, B x y = 1) ↔ x ∈ P) ∧
          Nat.card P = (n : ℕ) ^ totalPlaceCard (K := K) S ∧
          ∀ (ε : rootsOfUnity (n : ℕ) K →* ℂˣ), Function.Injective ε →
            ∀ F : Q → ℂ, (∀ (y : P) (x : Q), F ((y : Q) * x) = (ε (B x y) : ℂ) * F x) →
              ∑ᶠ x, F x = ((n : ℂ) ^ totalPlaceCard (K := K) S) * F 1

theorem kpSupportedRootAverage : KPSupportedRootAverageStatement.{u} := by
  intro K _ _ n _ hn hζ seed
  classical
  let bad : Set (NumberFieldPlace K) :=
    {v | ¬ ∀ a ∈ placeUnits K v, ∀ b ∈ placeUnits K v, placeSteinbergSymbol hζ v a b = 1}
  have hbad : bad.Finite := Filter.eventually_cofinite.mp (eventually_placeSteinbergSymbol_units hζ)
  let T := (hbad.preimage (f := Sum.inl) Sum.inl_injective.injOn).toFinset
  let seed' := seed ∪ T
  let S := sUnitKummerNormSupport (K := K) n seed'
  have hsub : seed' ⊆ S := subset_sUnitKummerNormSupport n seed'
  have hS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      ∀ a ∈ placeUnits K (.inl v), ∀ b ∈ placeUnits K (.inl v),
        placeSteinbergSymbol hζ (.inl v) a b = 1 := by
    by_contra hb
    have hvT : v ∈ T := Set.Finite.mem_toFinset _ |>.mpr hb
    exact hv (hsub (Finset.mem_union_right seed hvT))
  refine ⟨S, (Finset.subset_union_left (s₂ := T)).trans hsub, ?_⟩
  let U := supportedRootIdeles K S
  let H := supportedIdelePowerLocalUnitSubgroup (K := K) n S ∅
  let Q := SupportedRootClasses K n S
  let P := supportedPrincipalRootClasses (K := K) n S
  let B₀ : U →* U →* rootsOfUnity (n : ℕ) K :=
    ((ideleHilbertPairing hζ).compl₂ U.subtype).comp U.subtype
  have hleft (a : U) (ha : a ∈ H) (b : U) : B₀ a b = 1 :=
    ideleHilbertPairing_eq_one_of_powerLocalUnit hζ S hS ha b.property
  have hright (a b : U) (hb : b ∈ H) : B₀ a b = 1 := by
    change ideleHilbertPairing hζ (a : IdeleGroup K) (b : IdeleGroup K) = 1
    rw [ideleHilbertPairing_swap, show ideleHilbertPairing hζ (b : IdeleGroup K)
      (a : IdeleGroup K) = 1 from hleft b hb a, inv_one]
  let B₁ : U →* Q →* rootsOfUnity (n : ℕ) K := MonoidHom.mk'
    (fun a => QuotientGroup.lift H (B₀ a) (hright a)) (fun a b => by
      apply MonoidHom.ext
      intro x
      induction x using QuotientGroup.induction_on with
      | _ x => exact DFunLike.congr_fun (map_mul B₀ a b) x)
  let B : Q →* Q →* rootsOfUnity (n : ℕ) K := QuotientGroup.lift H B₁ (fun a ha => by
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ x => exact hleft a ha x)
  have horth (x : Q) : (∀ y ∈ P, B x y = 1) ↔ x ∈ P := by
    induction x using QuotientGroup.induction_on with
    | _ a =>
      constructor
      · intro ha
        have htest (b : SUnitGroup (K := K) S) :
            ideleHilbertPairing hζ (a : IdeleGroup K) (IdeleGroup.principalIdele K b) = 1 := by
          let b' : SUnitGroup (K := K) (S ∪ ∅) := ⟨b, by simp [b.property]⟩
          let p := sUnitEquivSupportedPrincipalIdeleSubgroup S ∅ b'
          exact ha (QuotientGroup.mk' H p.val) ⟨p.val, p.property, rfl⟩
        have haclass := mem_powerLocalUnit_of_hilbert_sUnit n hn hζ (a : IdeleGroup K) seed' htest
        obtain ⟨t, ht, hta⟩ := (mem_ideleClassPowerLocalUnitSubgroup_iff n S ∅ _).mp haclass
        let t' : U := ⟨t, idelePowerLocalUnitSubgroup_le_supportedAt n S ∅ ht⟩
        have hquo : QuotientGroup.mk' H t' = 1 := (QuotientGroup.eq_one_iff _).mpr ht
        refine ⟨a / t', ?_, by rw [map_div, hquo, div_one]; rfl⟩
        change ((a : IdeleGroup K) / t) ∈ IdeleGroup.principalSubgroup K
        apply (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup K) _).mp
        change QuotientGroup.mk' _ ((a : IdeleGroup K) / t) = 1
        rw [map_div, hta, div_self']
      · rintro ⟨b, hb, hba⟩ y ⟨c, hc, rfl⟩
        change B (QuotientGroup.mk' H a) (QuotientGroup.mk' H c) = 1
        change QuotientGroup.mk' H b = QuotientGroup.mk' H a at hba
        rw [← hba]
        change ideleHilbertPairing hζ (b : IdeleGroup K) (c : IdeleGroup K) = 1
        obtain ⟨b', hb'⟩ := hb
        obtain ⟨c', hc'⟩ := hc
        change IdeleGroup.principalIdele K b' = (b : IdeleGroup K) at hb'
        change IdeleGroup.principalIdele K c' = (c : IdeleGroup K) at hc'
        rw [← hb', ← hc']
        exact ideleHilbertPairing_principalIdele hζ b' c'
  have hcard : Nat.card P = (n : ℕ) ^ totalPlaceCard (K := K) S :=
    card_supportedPrincipalRootClasses n hζ seed'
  refine ⟨B, fun _ _ => rfl, horth, hcard, ?_⟩
  intro ε hε F hF
  have : Finite Q := Nat.finite_of_card_ne_zero (by
    change Nat.card (U ⧸ H) ≠ 0
    rw [card_supportedIdeleQuotient_eq_power_two_totalPlaceCard n hζ S ∅
      (fun v hv => mem_sUnitKummerNormSupport_of_asIdeal_dvd_natCast n seed' hv)]
    exact (pow_pos n.pos _).ne')
  let : Fintype Q := Fintype.ofFinite Q
  rw [finsum_eq_sum_of_fintype]
  have h := sum_eq_card_mul_of_pairing P (B.compr₂ ε) (fun x => ?_) F hF
  · simpa only [hcard, Nat.cast_pow, PNat.val_ofNat] using h
  · rw [← horth x]
    simp only [MonoidHom.compr₂_apply, ← map_one ε, hε.eq_iff]

end Supported

end Langlands.KazhdanPatterson
