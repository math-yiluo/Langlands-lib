import Langlands.Global.RankinSelberg.ArchimedeanCentralSignProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceStatement
import Langlands.Global.IdeleClosedSubgroupDensity
import Langlands.Global.IdeleAbsoluteValue
import Langlands.Global.Arithmetic.SIntegerUniformizers
import Langlands.Topology.ComplexCharacterExtension

/-! # The Hecke extension of the quasicharacter of the rank-two Gauss sum series -/

noncomputable section

set_option autoImplicit false

open Langlands.Global Langlands.Global.IdeleDensity
open Langlands.GaloisCohomology (unitsPow mem_unitsPow unitsPowIn mem_unitsPowIn)
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussHecke

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Components

variable (S : Finset (FinitePlace K)) (n : ℕ)

/-- The archimedean and `S`-adic components of an idele, as a continuous homomorphism. -/
def localComponentsHom : Ideles K →ₜ* LocalUnits (K := K) S where
  toFun := localComponents S
  map_one' := by
    simp only [localComponents, map_one]
    rfl
  map_mul' x y := by
    simp only [localComponents, map_mul]
    rfl
  continuous_toFun :=
    ((ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace K =>
        InfiniteCompletion K w)).continuous.comp
      (continuous_fst.comp (ideleProductEquiv K).continuous)).prodMk
      (continuous_pi fun v => (finiteIdeleProjection K v.val).continuous)

theorem localComponentsHom_apply (x : Ideles K) :
    localComponentsHom S x = localComponents S x := rfl

/-- The `n`-th powers of the components at `S` and at infinity. -/
def powComponents : Ideles K →ₜ* KPGaussLocalPowerGroup K S n where
  toFun x := (fun v => ⟨(localComponents S x).2 v ^ n, mem_unitsPow.mpr ⟨_, rfl⟩⟩,
    fun w => ⟨(localComponents S x).1 w ^ n, mem_unitsPow.mpr ⟨_, rfl⟩⟩)
  map_one' := by
    refine Prod.ext (funext fun v => Subtype.ext ?_) (funext fun w => Subtype.ext ?_)
    · change ((localComponentsHom S (1 : Ideles K)).2 v) ^ n = 1
      rw [map_one]
      exact one_pow n
    · change ((localComponentsHom S (1 : Ideles K)).1 w) ^ n = 1
      rw [map_one]
      exact one_pow n
  map_mul' x y := by
    refine Prod.ext (funext fun v => Subtype.ext ?_) (funext fun w => Subtype.ext ?_)
    · change ((localComponentsHom S (x * y)).2 v) ^ n =
        (localComponentsHom S x).2 v ^ n * (localComponentsHom S y).2 v ^ n
      rw [map_mul]
      exact mul_pow _ _ n
    · change ((localComponentsHom S (x * y)).1 w) ^ n =
        (localComponentsHom S x).1 w ^ n * (localComponentsHom S y).1 w ^ n
      rw [map_mul]
      exact mul_pow _ _ n
  continuous_toFun := by
    have hc := (localComponentsHom S).continuous
    refine Continuous.prodMk (continuous_pi fun v => ?_) (continuous_pi fun w => ?_)
    · exact Continuous.subtype_mk
        (((continuous_apply v).comp (continuous_snd.comp hc)).pow n) _
    · exact Continuous.subtype_mk
        (((continuous_apply w).comp (continuous_fst.comp hc)).pow n) _

theorem powComponents_fst (x : Ideles K) (v : ↥S) :
    ((powComponents S n x).1 v : (FiniteCompletion K v.val)ˣ) = (localComponents S x).2 v ^ n :=
  rfl

theorem powComponents_snd (x : Ideles K) (w : InfinitePlace K) :
    ((powComponents S n x).2 w : (InfiniteCompletion K w)ˣ) = (localComponents S x).1 w ^ n :=
  rfl

/-- The `S`-integral ideles: the ideles whose components outside `S` are units. -/
def sIntegralIdeles : Subgroup (Ideles K) where
  carrier := {x | ∀ v ∉ S, Valued.v (coord v x) = 1}
  mul_mem' {x y} hx hy v hv := by
    rw [map_mul, map_mul, hx v hv, hy v hv, one_mul]
  one_mem' v _ := by
    rw [map_one, map_one]
  inv_mem' {x} hx v hv := by
    rw [map_inv, map_inv₀, hx v hv, inv_one]

theorem mem_sIntegralIdeles {x : Ideles K} :
    x ∈ sIntegralIdeles S ↔ ∀ v ∉ S, Valued.v (coord v x) = 1 := Iff.rfl

private theorem coord_ne_zero (v : FinitePlace K) (x : Ideles K) : coord v x ≠ 0 := by
  intro h
  have h1 : coord v x * coord v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private theorem valued_coord_eq_one (v : FinitePlace K) (x : Ideles K)
    (ha : Valued.v (coord v x) ≤ 1) (hb : Valued.v (coord v x⁻¹) ≤ 1) :
    Valued.v (coord v x) = 1 := by
  rw [map_inv, map_inv₀] at hb
  have h0 : Valued.v (coord v x) ≠ 0 := (map_ne_zero _).mpr (coord_ne_zero v x)
  have h3 : 1 ≤ Valued.v (coord v x) := by
    have h4 := mul_le_mul_right hb (Valued.v (coord v x))
    rwa [mul_inv_cancel₀ h0, mul_one] at h4
  exact le_antisymm ha h3

theorem isOpen_sIntegralIdeles : IsOpen (sIntegralIdeles S : Set (Ideles K)) := by
  let U : Subgroup (Ideles K) :=
    ((IdeleAbsoluteValue.allIntegral K : OpenSubgroup (FiniteIdeles K)) :
      Subgroup (FiniteIdeles K)).comap
      ((MonoidHom.snd _ _).comp (ideleProductEquiv K).toMonoidHom)
  have hU : IsOpen (U : Set (Ideles K)) :=
    ((IdeleAbsoluteValue.allIntegral K).isOpen).preimage
      (continuous_snd.comp (ideleProductEquiv K).continuous)
  refine Subgroup.isOpen_mono (H₁ := U) ?_ hU
  intro x hx v _
  obtain ⟨h1, h2⟩ := hx
  exact valued_coord_eq_one v x (h1 v) (h2 v)

/-- All but finitely many components of an idele are units. -/
theorem finite_valued_coord_ne_one (x : Ideles K) :
    {v : FinitePlace K | Valued.v (coord v x) ≠ 1}.Finite := by
  have hev := (IsDedekindDomain.FiniteAdeleRing.cofinite_mem_adicCompletionIntegers x.val.2).and
      (IsDedekindDomain.FiniteAdeleRing.cofinite_mem_adicCompletionIntegers (x⁻¹).val.2)
  refine (Filter.eventually_cofinite.mp hev).subset ?_
  intro v hv hP
  exact hv (valued_coord_eq_one v x hP.1 hP.2)

theorem localComponents_fst_val (x : Ideles K) (w : InfinitePlace K) :
    (((localComponents S x).1 w : (InfiniteCompletion K w)ˣ) : InfiniteCompletion K w) =
      infPart x w := rfl

theorem localComponents_snd_val (x : Ideles K) (v : ↥S) :
    (((localComponents S x).2 v : (FiniteCompletion K v.val)ˣ) : FiniteCompletion K v.val) =
      coord v.val x := rfl

open scoped Classical in
theorem infPart_infiniteIdeleInclusion (w : InfinitePlace K) (b : (InfiniteCompletion K w)ˣ) :
    infPart (infiniteIdeleInclusion K w b) =
      (Pi.mulSingle w (b : InfiniteCompletion K w) : InfiniteAdeles K) := rfl

theorem coord_infiniteIdeleInclusion (v : FinitePlace K) (w : InfinitePlace K)
    (b : (InfiniteCompletion K w)ˣ) : coord v (infiniteIdeleInclusion K w b) = 1 := rfl

open scoped Classical in
/-- The `n`-th power components of a local unit inserted at a place of `S`. -/
theorem powComponents_finiteIdeleInclusion (v : ↥S) (a : (FiniteCompletion K v.val)ˣ) :
    powComponents S n (finiteIdeleInclusion K v.val a) =
      (Pi.mulSingle v ⟨a ^ n, mem_unitsPow.mpr ⟨a, rfl⟩⟩, 1) := by
  refine Prod.ext (funext fun v' => Subtype.ext (Units.ext ?_))
    (funext fun w => Subtype.ext (Units.ext ?_))
  · rw [powComponents_fst, Units.val_pow_eq_pow_val, localComponents_snd_val,
      coord_finiteIdeleInclusion]
    by_cases h : v' = v
    · subst h
      simp
    · have h' : v'.val ≠ v.val := fun e => h (Subtype.ext e)
      rw [Pi.mulSingle_eq_of_ne h']
      simp [Pi.mulSingle_eq_of_ne h]
  · rw [powComponents_snd, Units.val_pow_eq_pow_val, localComponents_fst_val,
      infPart_finiteIdeleInclusion]
    change (1 : InfiniteCompletion K w) ^ n = _
    simp

/-- A local unit inserted at a finite place outside `S` has trivial components. -/
theorem powComponents_finiteIdeleInclusion_of_not_mem (v : FinitePlace K) (hv : v ∉ S)
    (a : (FiniteCompletion K v)ˣ) : powComponents S n (finiteIdeleInclusion K v a) = 1 := by
  classical
  refine Prod.ext (funext fun v' => Subtype.ext (Units.ext ?_))
    (funext fun w => Subtype.ext (Units.ext ?_))
  · rw [powComponents_fst, Units.val_pow_eq_pow_val, localComponents_snd_val,
      coord_finiteIdeleInclusion]
    have h' : v'.val ≠ v := fun e => hv (e ▸ v'.property)
    rw [Pi.mulSingle_eq_of_ne h']
    simp
  · rw [powComponents_snd, Units.val_pow_eq_pow_val, localComponents_fst_val,
      infPart_finiteIdeleInclusion]
    change (1 : InfiniteCompletion K w) ^ n = _
    simp

open scoped Classical in
/-- The `n`-th power components of a local unit inserted at an archimedean place. -/
theorem powComponents_infiniteIdeleInclusion (w : InfinitePlace K)
    (b : (InfiniteCompletion K w)ˣ) :
    powComponents S n (infiniteIdeleInclusion K w b) =
      (1, Pi.mulSingle w ⟨b ^ n, mem_unitsPow.mpr ⟨b, rfl⟩⟩) := by
  refine Prod.ext (funext fun v' => Subtype.ext (Units.ext ?_))
    (funext fun w' => Subtype.ext (Units.ext ?_))
  · rw [powComponents_fst, Units.val_pow_eq_pow_val, localComponents_snd_val,
      coord_infiniteIdeleInclusion]
    simp
  · rw [powComponents_snd, Units.val_pow_eq_pow_val, localComponents_fst_val,
      infPart_infiniteIdeleInclusion]
    by_cases h : w' = w
    · subst h
      simp
    · rw [Pi.mulSingle_eq_of_ne h]
      simp [Pi.mulSingle_eq_of_ne h]

theorem valued_eq_one_of_units (v : FinitePlace K) (a : (FiniteCompletion K v)ˣ)
    (ha : Valued.v (a : FiniteCompletion K v) ≤ 1)
    (hb : Valued.v ((a⁻¹ : (FiniteCompletion K v)ˣ) : FiniteCompletion K v) ≤ 1) :
    Valued.v (a : FiniteCompletion K v) = 1 := by
  rw [Units.val_inv_eq_inv_val, map_inv₀] at hb
  have h0 : Valued.v (a : FiniteCompletion K v) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have h3 : 1 ≤ Valued.v (a : FiniteCompletion K v) := by
    have h4 := mul_le_mul_right hb (Valued.v (a : FiniteCompletion K v))
    rwa [mul_inv_cancel₀ h0, mul_one] at h4
  exact le_antisymm ha h3

open scoped Classical in
theorem finiteIdeleInclusion_mem_sIntegralIdeles (v : FinitePlace K)
    (a : (FiniteCompletion K v)ˣ) (ha : v ∉ S → Valued.v (a : FiniteCompletion K v) = 1) :
    finiteIdeleInclusion K v a ∈ sIntegralIdeles S := by
  intro w hw
  rw [coord_finiteIdeleInclusion]
  by_cases h : w = v
  · subst h
    rw [Pi.mulSingle_eq_same]
    exact ha hw
  · rw [Pi.mulSingle_eq_of_ne h, map_one]

theorem infiniteIdeleInclusion_mem_sIntegralIdeles (w : InfinitePlace K)
    (b : (InfiniteCompletion K w)ˣ) : infiniteIdeleInclusion K w b ∈ sIntegralIdeles S := by
  intro v _
  rw [coord_infiniteIdeleInclusion, map_one]

end Components

section Lift

variable {S : Finset (FinitePlace K)} {n : ℕ}

theorem pow_mem_kpGaussModulusUnits (u : (R[K, S])ˣ) : u ^ n ∈ kpGaussModulusUnits S n := by
  rw [kpGaussModulusUnits, Subgroup.mem_comap, kpGaussLocallyNthPowers, Subgroup.mem_inf,
    Subgroup.mem_iInf, Subgroup.mem_iInf]
  refine ⟨fun v => mem_unitsPowIn.mpr ⟨algebraMap K _ ((u : R[K, S]) : K), ?_⟩,
    fun w => mem_unitsPowIn.mpr ⟨algebraMap K _ ((u : R[K, S]) : K), ?_⟩⟩
  · simp [map_pow]
  · simp [map_pow]

theorem powComponents_diagonalUnits (u : (R[K, S])ˣ) :
    powComponents S n (diagonalUnits K (Units.map (algebraMap (R[K, S]) K).toMonoidHom u)) =
      kpGaussLocalPowerDiagonal
        ⟨Units.map (algebraMap (R[K, S]) K).toMonoidHom (u ^ n), pow_mem_kpGaussModulusUnits u⟩ := by
  refine Prod.ext (funext fun v => Subtype.ext ?_) (funext fun w => Subtype.ext ?_)
  · rw [powComponents_fst, localComponents_diagonalUnits]
    apply Units.ext
    simp [kpGaussLocalPowerDiagonal, localDiagonal, map_pow]
  · rw [powComponents_snd, localComponents_diagonalUnits]
    apply Units.ext
    simp [kpGaussLocalPowerDiagonal, localDiagonal, map_pow]

/-- The pullback of `φ` along the `n`-th powers of the archimedean and `S`-adic components. -/
def liftedCharacter (φ : KPGaussSeriesCharacter K S n) : Ideles K →ₜ* ℂˣ :=
  φ.localCharacter.comp (powComponents S n)

theorem liftedCharacter_apply (φ : KPGaussSeriesCharacter K S n) (x : Ideles K) :
    liftedCharacter φ x = φ.localCharacter (powComponents S n x) := rfl

theorem liftedCharacter_sUnit (φ : KPGaussSeriesCharacter K S n) (u : (R[K, S])ˣ) :
    liftedCharacter φ (diagonalUnits K (Units.map (algebraMap (R[K, S]) K).toMonoidHom u)) = 1 := by
  rw [liftedCharacter_apply, powComponents_diagonalUnits]
  exact φ.trivial_on_units ⟨u ^ n, pow_mem_kpGaussModulusUnits u⟩

theorem coord_diagonalUnits (v : FinitePlace K) (a : Kˣ) :
    coord v (diagonalUnits K a) = algebraMap K (FiniteCompletion K v) (a : K) := rfl

theorem diagonalUnits_mem_sIntegralIdeles_iff (a : Kˣ) :
    diagonalUnits K a ∈ sIntegralIdeles S ↔ a ∈ (S : Set (FinitePlace K)).unit K := by
  rw [mem_sIntegralIdeles]
  refine forall₂_congr fun v hv => ?_
  rw [coord_diagonalUnits]
  exact Eq.congr_left (valuedAdicCompletion_eq_valuation' (R := 𝓞 K) v (a : K))

theorem liftedCharacter_diagonalUnits (φ : KPGaussSeriesCharacter K S n) (a : Kˣ)
    (ha : diagonalUnits K a ∈ sIntegralIdeles S) : liftedCharacter φ (diagonalUnits K a) = 1 := by
  rw [diagonalUnits_mem_sIntegralIdeles_iff] at ha
  have h := liftedCharacter_sUnit φ (Set.unitEquivUnitsInteger (S : Set (FinitePlace K)) K ⟨a, ha⟩)
  convert h using 3
  ext
  rfl

variable [IsPrincipalIdealRing R[K, S]]

/-- Every idele is a principal idele times an `S`-integral idele, since the ring of
`S`-integers is principal. -/
theorem exists_mul_mem_sIntegralIdeles (x : Ideles K) :
    ∃ k : Kˣ, (diagonalUnits K k)⁻¹ * x ∈ sIntegralIdeles S := by
  let d : FinitePlace K →₀ ℤ :=
    Finsupp.ofSupportFinite (fun v => WithZero.log (Valued.v (coord v x))) (by
      refine (finite_valued_coord_ne_one x).subset ?_
      intro v hv h
      apply hv
      change WithZero.log (Valued.v (coord v x)) = 0
      rw [h, WithZero.log_one])
  obtain ⟨k, hk⟩ := Langlands.Global.Arithmetic.SIntegerUniformizers.exists_valuation_eq_exp
    (S := (S : Set (FinitePlace K))) (K := K) inferInstance d
  refine ⟨k, fun v hv => ?_⟩
  have h0 : Valued.v (coord v x) ≠ 0 := (map_ne_zero _).mpr (coord_ne_zero v x)
  have hval : Valued.v (algebraMap K (FiniteCompletion K v) (k : K)) = v.valuation K (k : K) :=
    valuedAdicCompletion_eq_valuation' v (k : K)
  rw [map_mul, map_mul, map_inv, map_inv₀, coord_diagonalUnits, hval, hk v hv]
  change (WithZero.exp (WithZero.log (Valued.v (coord v x))))⁻¹ * Valued.v (coord v x) = 1
  rw [WithZero.exp_log h0, inv_mul_cancel₀ h0]

variable (S) in
/-- A choice of principal idele carrying an idele into the `S`-integral ideles. -/
def principalPart (x : Ideles K) : Kˣ := (exists_mul_mem_sIntegralIdeles (S := S) x).choose

theorem principalPart_spec (x : Ideles K) :
    (diagonalUnits K (principalPart S x))⁻¹ * x ∈ sIntegralIdeles S :=
  (exists_mul_mem_sIntegralIdeles x).choose_spec

omit [IsPrincipalIdealRing R[K, S]] in
theorem liftedCharacter_eq_of_mem (φ : KPGaussSeriesCharacter K S n) (x : Ideles K) (k₁ k₂ : Kˣ)
    (h₁ : (diagonalUnits K k₁)⁻¹ * x ∈ sIntegralIdeles S)
    (h₂ : (diagonalUnits K k₂)⁻¹ * x ∈ sIntegralIdeles S) :
    liftedCharacter φ ((diagonalUnits K k₁)⁻¹ * x) =
      liftedCharacter φ ((diagonalUnits K k₂)⁻¹ * x) := by
  have hq : diagonalUnits K (k₂ * k₁⁻¹) ∈ sIntegralIdeles S := by
    have := (sIntegralIdeles S).mul_mem h₁ ((sIntegralIdeles S).inv_mem h₂)
    convert this using 1
    rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_comm]
  have hsplit : (diagonalUnits K k₁)⁻¹ * x =
      diagonalUnits K (k₂ * k₁⁻¹) * ((diagonalUnits K k₂)⁻¹ * x) := by
    rw [map_mul, map_inv, mul_comm (diagonalUnits K k₂), mul_assoc, mul_inv_cancel_left]
  rw [hsplit, map_mul, liftedCharacter_diagonalUnits φ _ hq, one_mul]

/-- The extension of the pullback of `φ` to all ideles, trivial on principal ideles. -/
def extendedCharacter (φ : KPGaussSeriesCharacter K S n) : Ideles K →* ℂˣ where
  toFun x := liftedCharacter φ ((diagonalUnits K (principalPart S x))⁻¹ * x)
  map_one' := by
    rw [liftedCharacter_eq_of_mem φ 1 _ 1 (principalPart_spec 1) (by simp), map_one, inv_one,
      one_mul, map_one]
  map_mul' x y := by
    have hxy : (diagonalUnits K (principalPart S x * principalPart S y))⁻¹ * (x * y) =
        ((diagonalUnits K (principalPart S x))⁻¹ * x) *
          ((diagonalUnits K (principalPart S y))⁻¹ * y) := by
      rw [map_mul, mul_inv, mul_mul_mul_comm]
    have hmem : (diagonalUnits K (principalPart S x * principalPart S y))⁻¹ * (x * y) ∈
        sIntegralIdeles S := by
      rw [hxy]
      exact (sIntegralIdeles S).mul_mem (principalPart_spec x) (principalPart_spec y)
    change liftedCharacter φ _ = liftedCharacter φ _ * liftedCharacter φ _
    rw [liftedCharacter_eq_of_mem φ (x * y) _ _ (principalPart_spec _) hmem, hxy, map_mul]

theorem extendedCharacter_eq (φ : KPGaussSeriesCharacter K S n) (x : Ideles K) (k : Kˣ)
    (hk : (diagonalUnits K k)⁻¹ * x ∈ sIntegralIdeles S) :
    extendedCharacter φ x = liftedCharacter φ ((diagonalUnits K k)⁻¹ * x) :=
  liftedCharacter_eq_of_mem φ x _ k (principalPart_spec x) hk

theorem extendedCharacter_of_mem (φ : KPGaussSeriesCharacter K S n) (x : Ideles K)
    (hx : x ∈ sIntegralIdeles S) : extendedCharacter φ x = liftedCharacter φ x := by
  rw [extendedCharacter_eq φ x 1 (by simpa using hx), map_one, inv_one, one_mul]

theorem extendedCharacter_diagonalUnits (φ : KPGaussSeriesCharacter K S n) (a : Kˣ) :
    extendedCharacter φ (diagonalUnits K a) = 1 := by
  rw [extendedCharacter_eq φ _ a (by simp), inv_mul_cancel,
    map_one]

theorem continuous_extendedCharacter (φ : KPGaussSeriesCharacter K S n) :
    Continuous (extendedCharacter φ) := by
  refine Langlands.Topology.continuous_monoidHom_of_open_subgroup (sIntegralIdeles S)
    (isOpen_sIntegralIdeles S) _ ?_
  have h : (extendedCharacter φ).comp (sIntegralIdeles S).subtype =
      (liftedCharacter φ).toMonoidHom.comp (sIntegralIdeles S).subtype := by
    ext x
    exact congrArg Units.val (extendedCharacter_of_mem φ x x.property)
  rw [h]
  exact (liftedCharacter φ).continuous.comp continuous_subtype_val

/-- The Hecke character extending `φ`. -/
def heckeExtension (φ : KPGaussSeriesCharacter K S n) : HeckeCharacter K :=
  HeckeCharacter.ofIdeleCharacter
    { toMonoidHom := extendedCharacter φ, continuous_toFun := continuous_extendedCharacter φ }
    (extendedCharacter_diagonalUnits φ)

theorem heckeExtension_class (φ : KPGaussSeriesCharacter K S n) (x : Ideles K) :
    heckeExtension φ (ideleClassMap K x) = extendedCharacter φ x := rfl

theorem heckeExtension_finiteComponent (φ : KPGaussSeriesCharacter K S n) (v : FinitePlace K)
    (a : (FiniteCompletion K v)ˣ) (ha : finiteIdeleInclusion K v a ∈ sIntegralIdeles S) :
    (heckeExtension φ).finiteComponent v a = liftedCharacter φ (finiteIdeleInclusion K v a) :=
  extendedCharacter_of_mem φ _ ha

theorem heckeExtension_infiniteComponent (φ : KPGaussSeriesCharacter K S n)
    (w : InfinitePlace K) (b : (InfiniteCompletion K w)ˣ) :
    (heckeExtension φ).infiniteComponent w b =
      liftedCharacter φ (infiniteIdeleInclusion K w b) :=
  extendedCharacter_of_mem φ _ (infiniteIdeleInclusion_mem_sIntegralIdeles S w b)

omit [IsPrincipalIdealRing R[K, S]] in
open scoped Classical in
theorem prod_mulSingle_mul_prod_mulSingle
    (p : (v : ↥S) → unitsPow (FiniteCompletion K v.val) n)
    (q : (w : InfinitePlace K) → unitsPow (InfiniteCompletion K w) n) :
    (∏ v : ↥S, ((Pi.mulSingle v (p v), 1) : KPGaussLocalPowerGroup K S n)) *
        (∏ w : InfinitePlace K, ((1, Pi.mulSingle w (q w)) : KPGaussLocalPowerGroup K S n)) =
      (p, q) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_mul, Prod.fst_prod, Prod.fst_prod, Finset.univ_prod_mulSingle]
    simp
  · rw [Prod.snd_mul, Prod.snd_prod, Prod.snd_prod, Finset.univ_prod_mulSingle]
    simp

/-- The Hecke character `heckeExtension φ` is a Hecke extension of `φ`. -/
theorem isHeckeExtension_heckeExtension (φ : KPGaussSeriesCharacter K S n) :
    φ.IsHeckeExtension (heckeExtension φ) := by
  classical
  refine ⟨fun v hv a ha => ?_, fun a b => ?_⟩
  · rw [Submonoid.mem_units_iff] at ha
    have hval : Valued.v (a : FiniteCompletion K v) = 1 :=
      valued_eq_one_of_units v a ha.1 ha.2
    rw [heckeExtension_finiteComponent φ v a
      (finiteIdeleInclusion_mem_sIntegralIdeles S v a fun _ => hval), liftedCharacter_apply,
      powComponents_finiteIdeleInclusion_of_not_mem S n v hv, map_one]
  · have hfin : ∀ v : ↥S, (heckeExtension φ).finiteComponent v.val (a v) =
        liftedCharacter φ (finiteIdeleInclusion K v.val (a v)) := fun v =>
      heckeExtension_finiteComponent φ v.val (a v)
        (finiteIdeleInclusion_mem_sIntegralIdeles S v.val (a v) fun h => absurd v.property h)
    simp only [hfin, heckeExtension_infiniteComponent, ← map_prod, ← map_mul,
      liftedCharacter_apply, powComponents_finiteIdeleInclusion,
      powComponents_infiniteIdeleInclusion]
    rw [prod_mulSingle_mul_prod_mulSingle]
    rfl

end Lift

section Uniqueness

open Langlands.Global.HeckeFunctionalEquation

variable {S : Finset (FinitePlace K)} {n : ℕ}

variable (S) in
/-- The idele with the archimedean and `S`-adic components of `x` and all other components
equal to one. -/
def localPart (x : Ideles K) : Ideles K :=
  (∏ w : InfinitePlace K, infiniteIdeleInclusion K w (infiniteIdeleProjection K w x)) *
    ∏ v : ↥S, finiteIdeleInclusion K v.val (finiteIdeleProjection K v.val x)

theorem onIdeles_localPart (χ : HeckeCharacter K) (x : Ideles K) :
    χ.onIdeles (localPart S x) =
      (∏ v : ↥S, χ.finiteComponent v.val (finiteIdeleProjection K v.val x)) *
        ∏ w : InfinitePlace K, χ.infiniteComponent w (infiniteIdeleProjection K w x) := by
  rw [localPart, map_mul, map_prod, map_prod, mul_comm]
  rfl

/-- An `S`-integral idele is its local part times an idele of integral units that is one
on `S`. -/
theorem exists_eq_localPart_mul {x : Ideles K} (hx : x ∈ sIntegralIdeles S) :
    ∃ u : ∀ v : FinitePlace K, (v.adicCompletionIntegers K)ˣ, (∀ v ∈ S, u v = 1) ∧
      x = localPart S x * integralUnitIdeles K u := by
  classical
  let u : ∀ v : FinitePlace K, (v.adicCompletionIntegers K)ˣ := fun v =>
    if h : v ∈ S then 1 else
      { val := ⟨coord v x, (hx v h).le⟩
        inv := ⟨coord v x⁻¹, show Valued.v (coord v x⁻¹) ≤ 1 from
          le_of_eq (by rw [map_inv, map_inv₀, hx v h, inv_one])⟩
        val_inv := Subtype.ext (by
          change coord v x * coord v x⁻¹ = 1
          rw [← map_mul, mul_inv_cancel, map_one])
        inv_val := Subtype.ext (by
          change coord v x⁻¹ * coord v x = 1
          rw [← map_mul, inv_mul_cancel, map_one]) }
  refine ⟨u, fun v hv => by simp [u, hv], ?_⟩
  apply idele_ext
  · rw [localPart, map_mul, map_mul, map_prod, map_prod, infPart_integralUnitIdeles, mul_one]
    simp only [infPart_infiniteIdeleInclusion, infPart_finiteIdeleInclusion,
      Finset.prod_const_one, mul_one]
    rw [Finset.univ_prod_mulSingle]
    rfl
  · intro w
    rw [localPart, map_mul, map_mul, map_prod, map_prod, coord_integralUnitIdeles]
    simp only [coord_infiniteIdeleInclusion, coord_finiteIdeleInclusion, Finset.prod_const_one,
      one_mul]
    rw [Finset.prod_coe_sort S (fun v => (Pi.mulSingle v (finiteIdeleProjection K v x).val :
      ∀ w : FinitePlace K, FiniteCompletion K w) w), Finset.prod_pi_mulSingle]
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte, u, ↓reduceDIte, Units.val_one]
      rw [OneMemClass.coe_one, mul_one]
      rfl
    · simp only [hw, ↓reduceIte, u, ↓reduceDIte, one_mul]

theorem onIdeles_integralUnitIdeles {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) (u : ∀ v : FinitePlace K, (v.adicCompletionIntegers K)ˣ)
    (hu : ∀ v ∈ S, u v = 1) : χ.onIdeles (integralUnitIdeles K u) = 1 := by
  classical
  have hH : IsClosed ((χ.onIdeles.toMonoidHom.ker : Subgroup (Ideles K)) : Set (Ideles K)) :=
    (isClosed_singleton (x := (1 : ℂˣ))).preimage χ.onIdeles.continuous
  refine Langlands.Global.RankinSelbergGlobal.CentralSign.integralUnitIdeles_mem_of_units _ S hH (fun v hv a => ?_) u hu
  rw [MonoidHom.mem_ker]
  change χ.onIdeles (integralUnitIdeles K (Pi.mulSingle v a)) = 1
  rw [integralUnitIdeles_mulSingle]
  exact hχ.1 v hv _ ((Submonoid.mem_units_iff _ _).mpr ⟨a.val.property, a.inv.property⟩)

theorem onIdeles_eq_of_mem {φ : KPGaussSeriesCharacter K S n} {χ₁ χ₂ : HeckeCharacter K}
    (h₁ : φ.IsHeckeExtension χ₁) (h₂ : φ.IsHeckeExtension χ₂) {x : Ideles K}
    (hx : x ∈ sIntegralIdeles S) : χ₁.onIdeles x = χ₂.onIdeles x := by
  obtain ⟨u, hu, hdec⟩ := exists_eq_localPart_mul hx
  rw [hdec, map_mul, map_mul, onIdeles_integralUnitIdeles h₁ u hu,
    onIdeles_integralUnitIdeles h₂ u hu, onIdeles_localPart, onIdeles_localPart, h₁.2, h₂.2]

/-- A Hecke extension of `φ` is unique. -/
theorem eq_of_isHeckeExtension [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n}
    {χ₁ χ₂ : HeckeCharacter K} (h₁ : φ.IsHeckeExtension χ₁) (h₂ : φ.IsHeckeExtension χ₂) :
    χ₁ = χ₂ := by
  have h : ∀ x : Ideles K, χ₁.onIdeles x = χ₂.onIdeles x := by
    intro x
    obtain ⟨k, hk⟩ := exists_mul_mem_sIntegralIdeles (S := S) x
    have e : ∀ χ : HeckeCharacter K,
        χ.onIdeles x = χ.onIdeles ((diagonalUnits K k)⁻¹ * x) := by
      intro χ
      rw [map_mul, map_inv, HeckeCharacter.onIdeles_diagonalUnits, inv_one, one_mul]
    rw [e χ₁, e χ₂]
    exact onIdeles_eq_of_mem h₁ h₂ hk
  exact HeckeCharacter.ideleCharacterEquiv.injective (Subtype.ext (ContinuousMonoidHom.ext h))

/-- Existence and uniqueness of the Hecke extension of `φ`. -/
theorem existsUnique_isHeckeExtension [IsPrincipalIdealRing R[K, S]]
    (φ : KPGaussSeriesCharacter K S n) : ∃! χ : HeckeCharacter K, φ.IsHeckeExtension χ :=
  ⟨heckeExtension φ, isHeckeExtension_heckeExtension φ,
    fun _ hχ => eq_of_isHeckeExtension hχ (isHeckeExtension_heckeExtension φ)⟩

end Uniqueness

end Langlands.KazhdanPatterson.KPRankTwoGaussHecke
