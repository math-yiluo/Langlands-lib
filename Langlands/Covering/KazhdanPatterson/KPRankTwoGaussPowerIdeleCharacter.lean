import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussHeckeExtension

/-! # The character of the power ideles for the rank-two Gauss sum series -/

noncomputable section

set_option autoImplicit false

open Langlands.Global Langlands.Global.IdeleDensity
open Langlands.GaloisCohomology (mem_unitsPow unitsPow)
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussHecke

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The subgroup of `n`-th powers of ideles, with its subspace topology. -/
abbrev powerIdeleGroup (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Subgroup (Ideles K) :=
  (powMonoidHom n : Ideles K →* Ideles K).range

/-- The power map with codomain its range. -/
abbrev toPowerIdele (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Ideles K →* powerIdeleGroup K n :=
  (powMonoidHom n : Ideles K →* Ideles K).rangeRestrict

private theorem toPowerIdele_surjective : Function.Surjective (toPowerIdele K n) :=
  (powMonoidHom n : Ideles K →* Ideles K).rangeRestrict_surjective

/-- Read the components at the finite places of `S` and at infinity of a power idele. -/
def powerIdeleLocalComponents (S : Finset (FinitePlace K)) :
    powerIdeleGroup K n →ₜ* KPGaussLocalPowerGroup K S n where
  toFun x := by
    refine (fun v => ⟨(localComponentsHom S x.val).2 v, ?_⟩,
      fun w => ⟨(localComponentsHom S x.val).1 w, ?_⟩)
    · obtain ⟨y, hy⟩ := x.property
      change y ^ n = x.val at hy
      exact mem_unitsPow.mpr ⟨(localComponentsHom S y).2 v, by rw [← hy, map_pow]; rfl⟩
    · obtain ⟨y, hy⟩ := x.property
      change y ^ n = x.val at hy
      exact mem_unitsPow.mpr ⟨(localComponentsHom S y).1 w, by rw [← hy, map_pow]; rfl⟩
  map_one' := by
    refine Prod.ext (funext fun v => Subtype.ext ?_) (funext fun w => Subtype.ext ?_)
    · change (localComponentsHom S (1 : Ideles K)).2 v = 1
      rw [map_one]
      rfl
    · change (localComponentsHom S (1 : Ideles K)).1 w = 1
      rw [map_one]
      rfl
  map_mul' x y := by
    refine Prod.ext (funext fun v => Subtype.ext ?_) (funext fun w => Subtype.ext ?_)
    · change (localComponentsHom S (x.val * y.val)).2 v =
        (localComponentsHom S x.val).2 v * (localComponentsHom S y.val).2 v
      rw [map_mul]
      rfl
    · change (localComponentsHom S (x.val * y.val)).1 w =
        (localComponentsHom S x.val).1 w * (localComponentsHom S y.val).1 w
      rw [map_mul]
      rfl
  continuous_toFun := by
    have hc := (localComponentsHom S).continuous.comp
      (continuous_subtype_val : Continuous (Subtype.val : powerIdeleGroup K n → Ideles K))
    refine Continuous.prodMk (continuous_pi fun v => ?_) (continuous_pi fun w => ?_)
    · exact Continuous.subtype_mk ((continuous_apply v).comp (continuous_snd.comp hc)) _
    · exact Continuous.subtype_mk ((continuous_apply w).comp (continuous_fst.comp hc)) _

@[simp]
theorem powerIdeleLocalComponents_toPowerIdele (x : Ideles K) :
    powerIdeleLocalComponents S (toPowerIdele K n x) = powComponents S n x := by
  refine Prod.ext (funext fun v => Subtype.ext ?_) (funext fun w => Subtype.ext ?_)
  · change (localComponentsHom S (x ^ n)).2 v = (localComponentsHom S x).2 v ^ n
    rw [map_pow]
    rfl
  · change (localComponentsHom S (x ^ n)).1 w = (localComponentsHom S x).1 w ^ n
    rw [map_pow]
    rfl

private theorem mem_sIntegralIdeles_of_pow {x : Ideles K} (hn : n ≠ 0)
    (hx : x ^ n ∈ sIntegralIdeles S) : x ∈ sIntegralIdeles S := by
  intro v hv
  have h := hx v hv
  rw [map_pow, map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn).mp h

variable [IsPrincipalIdealRing R[K, S]]
variable {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}

private theorem onIdeles_eq_liftedCharacter (hχ : φ.IsHeckeExtension χ)
    {x : Ideles K} (hx : x ∈ sIntegralIdeles S) : χ.onIdeles x = liftedCharacter φ x := by
  rw [onIdeles_eq_of_mem hχ (isHeckeExtension_heckeExtension φ) hx]
  exact extendedCharacter_of_mem φ x hx

private theorem toPowerIdele_ker_le (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ) :
    (toPowerIdele K n).ker ≤ χ.onIdeles.toMonoidHom.ker := by
  intro x hx
  have hxpow : x ^ n = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  have hxint : x ∈ sIntegralIdeles S :=
    mem_sIntegralIdeles_of_pow hn (hxpow ▸ (sIntegralIdeles S).one_mem)
  rw [MonoidHom.mem_ker]
  change χ.onIdeles x = 1
  rw [onIdeles_eq_liftedCharacter hχ hxint, liftedCharacter_apply,
    ← powerIdeleLocalComponents_toPowerIdele]
  change toPowerIdele K n x = 1 at hx
  rw [hx, map_one, map_one]

private def powerIdeleCharacterHom (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ) :
    powerIdeleGroup K n →* ℂˣ :=
  (toPowerIdele K n).liftOfSurjective toPowerIdele_surjective
    ⟨χ.onIdeles.toMonoidHom, toPowerIdele_ker_le hn hχ⟩

private theorem powerIdeleCharacterHom_toPowerIdele (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ)
    (x : Ideles K) : powerIdeleCharacterHom hn hχ (toPowerIdele K n x) = χ.onIdeles x :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

private theorem powerIdeleCharacterHom_of_mem (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ)
    {x : powerIdeleGroup K n} (hx : x.val ∈ sIntegralIdeles S) :
    powerIdeleCharacterHom hn hχ x = φ.localCharacter (powerIdeleLocalComponents S x) := by
  obtain ⟨y, rfl⟩ := toPowerIdele_surjective x
  rw [powerIdeleCharacterHom_toPowerIdele, powerIdeleLocalComponents_toPowerIdele]
  exact onIdeles_eq_liftedCharacter hχ (mem_sIntegralIdeles_of_pow hn hx)

/-- The character on the group of power ideles whose pullback is the Hecke extension. -/
def powerIdeleCharacter (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ) :
    powerIdeleGroup K n →ₜ* ℂˣ where
  toMonoidHom := powerIdeleCharacterHom hn hχ
  continuous_toFun := by
    let N := (sIntegralIdeles S).comap (powerIdeleGroup K n).subtype
    have hN : IsOpen (N : Set (powerIdeleGroup K n)) :=
      (isOpen_sIntegralIdeles S).preimage continuous_subtype_val
    refine Langlands.Topology.continuous_monoidHom_of_open_subgroup N hN _ ?_
    let f := φ.localCharacter.comp (powerIdeleLocalComponents S)
    have hf : (powerIdeleCharacterHom hn hχ).comp N.subtype = f.toMonoidHom.comp N.subtype :=
      MonoidHom.ext fun x => powerIdeleCharacterHom_of_mem hn hχ x.property
    rw [hf]
    exact f.continuous.comp continuous_subtype_val

@[simp]
theorem powerIdeleCharacter_toPowerIdele (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ)
    (x : Ideles K) : powerIdeleCharacter hn hχ (toPowerIdele K n x) = χ.onIdeles x :=
  powerIdeleCharacterHom_toPowerIdele hn hχ x

theorem powerIdeleCharacter_of_mem (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ)
    {x : powerIdeleGroup K n} (hx : x.val ∈ sIntegralIdeles S) :
    powerIdeleCharacter hn hχ x = φ.localCharacter (powerIdeleLocalComponents S x) :=
  powerIdeleCharacterHom_of_mem hn hχ hx

private theorem powerIdeleCharacter_of_principal_mem (hn : n ≠ 0)
    (hχ : φ.IsHeckeExtension χ) {x : powerIdeleGroup K n} (a : Kˣ)
    (hxa : x.val = diagonalUnits K a) (ha : x.val ∈ sIntegralIdeles S) :
    powerIdeleCharacter hn hχ x = 1 := by
  rw [powerIdeleCharacter_of_mem hn hχ ha]
  have haS := (diagonalUnits_mem_sIntegralIdeles_iff (S := S) a).mp (hxa ▸ ha)
  let u := Set.unitEquivUnitsInteger (S : Set (FinitePlace K)) K ⟨a, haS⟩
  have hu : Units.map (algebraMap (R[K, S]) K).toMonoidHom u = a := by
    apply Units.ext
    rfl
  have hfin (v : ↥S) : ((powerIdeleLocalComponents S x).1 v).val =
      Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom a := by
    change (localComponents S x.val).2 v = _
    rw [hxa, localComponents_diagonalUnits]
    rfl
  have hinf (w : InfinitePlace K) : ((powerIdeleLocalComponents S x).2 w).val =
      Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom a := by
    change (localComponents S x.val).1 w = _
    rw [hxa, localComponents_diagonalUnits]
    rfl
  have hum : u ∈ kpGaussModulusUnits S n := by
    rw [kpGaussModulusUnits, Subgroup.mem_comap, hu, kpGaussLocallyNthPowers,
      Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_iInf]
    refine ⟨fun v => ?_, fun w => ?_⟩
    · change Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom a ∈
        unitsPow (FiniteCompletion K v.val) n
      rw [← hfin v]
      exact ((powerIdeleLocalComponents S x).1 v).property
    · change Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom a ∈
        unitsPow (InfiniteCompletion K w) n
      rw [← hinf w]
      exact ((powerIdeleLocalComponents S x).2 w).property
  have hlocal : powerIdeleLocalComponents S x =
      kpGaussLocalPowerDiagonal
        ⟨Units.map (algebraMap (R[K, S]) K).toMonoidHom u, hum⟩ := by
    refine Prod.ext (funext fun v => Subtype.ext ?_) (funext fun w => Subtype.ext ?_)
    · exact (hfin v).trans (congrArg _ hu.symm)
    · exact (hinf w).trans (congrArg _ hu.symm)
  rw [hlocal]
  exact φ.trivial_on_units ⟨u, hum⟩

/-- A principal idele in the power subgroup has trivial descended character. -/
theorem powerIdeleCharacter_of_principal (hn : n ≠ 0) (hχ : φ.IsHeckeExtension χ)
    {x : powerIdeleGroup K n} (a : Kˣ) (hxa : x.val = diagonalUnits K a) :
    powerIdeleCharacter hn hχ x = 1 := by
  obtain ⟨y, rfl⟩ := toPowerIdele_surjective x
  obtain ⟨k, hk⟩ := exists_mul_mem_sIntegralIdeles (S := S) y
  let z := (diagonalUnits K k)⁻¹ * y
  have hz : (toPowerIdele K n z).val = diagonalUnits K ((k ^ n)⁻¹ * a) := by
    change z ^ n = _
    change y ^ n = _ at hxa
    rw [show z = (diagonalUnits K k)⁻¹ * y by rfl, mul_pow, inv_pow, hxa, map_mul,
      map_inv, map_pow]
  have hzint : (toPowerIdele K n z).val ∈ sIntegralIdeles S :=
    (sIntegralIdeles S).pow_mem hk n
  have hzchar := powerIdeleCharacter_of_principal_mem hn hχ _ hz hzint
  rw [powerIdeleCharacter_toPowerIdele] at hzchar ⊢
  change χ.onIdeles ((diagonalUnits K k)⁻¹ * y) = 1 at hzchar
  rw [map_mul, map_inv, HeckeCharacter.onIdeles_diagonalUnits, inv_one, one_mul] at hzchar
  exact hzchar

end Langlands.KazhdanPatterson.KPRankTwoGaussHecke
