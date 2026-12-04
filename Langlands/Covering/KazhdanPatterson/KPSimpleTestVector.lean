import Langlands.Covering.KazhdanPatterson.KPSimpleCongruence
import Mathlib.RingTheory.IntegralDomain

/-! # Test vectors for the composite of the two operators of a simple reflection -/

noncomputable section

open MeasureTheory
open scoped NNReal Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Finite sums of regularizable functions -/

section Sums

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {κ : Fˣ → ℂ}

theorem IsKPRegularizable.zero : IsKPRegularizable n κ (0 : F → ℂ) :=
  ⟨⟨1, one_pos, fun _ _ _ => rfl⟩, ⟨0, fun _ _ _ _ => by simp⟩⟩

/-- A finite sum of regularizable functions is regularizable. -/
theorem IsKPRegularizable.sum {ι : Type*} (s : Finset ι) {φ : ι → F → ℂ}
    (h : ∀ j ∈ s, IsKPRegularizable n κ (φ j)) :
    IsKPRegularizable n κ (fun c => ∑ j ∈ s, φ j c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsKPRegularizable.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
theorem kpRegularizedIntegral_zero : kpRegularizedIntegral μ n κ (0 : F → ℂ) = 0 := by
  unfold kpRegularizedIntegral
  split_ifs
  · simp [kpScaleDifference]
  · rfl

/-- The regularized integral of a finite sum of regularizable functions. -/
theorem kpRegularizedIntegral_sum {ι : Type*} (s : Finset ι) {φ : ι → F → ℂ}
    (h : ∀ j ∈ s, IsKPRegularizable n κ (φ j)) :
    kpRegularizedIntegral μ n κ (fun c => ∑ j ∈ s, φ j c) =
      ∑ j ∈ s, kpRegularizedIntegral μ n κ (φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact kpRegularizedIntegral_zero μ
  | @insert j s hj ih =>
    have hs : ∀ i ∈ s, IsKPRegularizable n κ (φ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    have e := kpRegularizedIntegral_add (μ := μ) (h j (Finset.mem_insert_self j s))
      (IsKPRegularizable.sum s hs)
    rw [ih hs] at e
    exact e

end Sums

/-! ### Conjugation in the covered diagonal torus -/

section Torus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Commutators in the covered diagonal torus lie over the identity. -/
theorem projection_commutator_leviPreimage (a b : leviPreimage (singletons (m + 1)) σ) :
    projection σ ((a * b * a⁻¹ * b⁻¹ : leviPreimage (singletons (m + 1)) σ) : σ.Extension) = 1 := by
  obtain ⟨τa, ha⟩ := exists_projection_eq_diagonalUnits a
  obtain ⟨τb, hb⟩ := exists_projection_eq_diagonalUnits b
  have hc : diagonalUnits τa * diagonalUnits τb =
      (diagonalUnits τb * diagonalUnits τa : GeneralLinear (m + 1) F) := by
    rw [← map_mul diagonalUnits τa τb, ← map_mul diagonalUnits τb τa, mul_comm τa τb]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
  rw [ha, hb, hc]
  group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Commutators in the covered diagonal torus are central in it. -/
theorem commutator_mem_center_leviPreimage (a b : leviPreimage (singletons (m + 1)) σ) :
    a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center (leviPreimage (singletons (m + 1)) σ) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  have h := σ.ker_projection_le_center (MonoidHom.mem_ker.mpr
    (projection_commutator_leviPreimage a b))
  exact Subgroup.mem_center_iff.mp h (y : σ.Extension)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The inducing subgroup is normal in the covered diagonal torus. -/
theorem conj_mem_subgroup (a : leviPreimage (singletons (m + 1)) σ)
    {b : leviPreimage (singletons (m + 1)) σ} (hb : b ∈ P.subgroup) : a * b * a⁻¹ ∈ P.subgroup := by
  have h := P.subgroup.mul_mem (P.maximal.center_le (commutator_mem_center_leviPreimage a b)) hb
  rwa [inv_mul_cancel_right] at h

theorem subgroup_normal : P.subgroup.Normal :=
  ⟨fun _ hb a => P.conj_mem_subgroup a hb⟩

/-- For `x` in the inducing subgroup, the character `a ↦ ω(a x a⁻¹ x⁻¹)` of the covered torus. -/
def conjCharacter (x : P.subgroup) : leviPreimage (singletons (m + 1)) σ →* ℂˣ where
  toFun a := P.character ⟨a * x * a⁻¹ * (x : leviPreimage (singletons (m + 1)) σ)⁻¹,
    P.maximal.center_le (commutator_mem_center_leviPreimage a x)⟩
  map_one' := by
    rw [← map_one P.character]
    congr 1
    apply Subtype.ext
    simp
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    obtain ⟨cb, hcb⟩ : ∃ cb, cb = b * (x : leviPreimage (singletons (m + 1)) σ) * b⁻¹ *
        (x : leviPreimage (singletons (m + 1)) σ)⁻¹ := ⟨_, rfl⟩
    have hc : ∀ y, y * cb = cb * y := fun y => by
      rw [hcb]
      exact Subgroup.mem_center_iff.mp (commutator_mem_center_leviPreimage b x) y
    change a * b * (x : leviPreimage (singletons (m + 1)) σ) * (a * b)⁻¹ *
        (x : leviPreimage (singletons (m + 1)) σ)⁻¹ =
      a * x * a⁻¹ * (x : leviPreimage (singletons (m + 1)) σ)⁻¹ *
        (b * x * b⁻¹ * (x : leviPreimage (singletons (m + 1)) σ)⁻¹)
    rw [← hcb]
    calc a * b * (x : leviPreimage (singletons (m + 1)) σ) * (a * b)⁻¹ *
          (x : leviPreimage (singletons (m + 1)) σ)⁻¹ =
        a * cb * ((x : leviPreimage (singletons (m + 1)) σ) * a⁻¹ *
          (x : leviPreimage (singletons (m + 1)) σ)⁻¹) := by rw [hcb]; group
      _ = cb * a * ((x : leviPreimage (singletons (m + 1)) σ) * a⁻¹ *
          (x : leviPreimage (singletons (m + 1)) σ)⁻¹) := by rw [hc a]
      _ = cb * (a * x * a⁻¹ * (x : leviPreimage (singletons (m + 1)) σ)⁻¹) := by group
      _ = a * x * a⁻¹ * (x : leviPreimage (singletons (m + 1)) σ)⁻¹ * cb := (hc _).symm

theorem conjCharacter_apply_of_mem (x : P.subgroup) {b : leviPreimage (singletons (m + 1)) σ}
    (hb : b ∈ P.subgroup) : P.conjCharacter x b = 1 := by
  have hcomm : (⟨b, hb⟩ : P.subgroup) * x = x * ⟨b, hb⟩ := P.maximal.prop.is_comm.comm _ _
  have hcomm' : b * (x : leviPreimage (singletons (m + 1)) σ) = x * b := congrArg Subtype.val hcomm
  change P.character _ = 1
  rw [← map_one P.character]
  congr 1
  apply Subtype.ext
  change b * (x : leviPreimage (singletons (m + 1)) σ) * b⁻¹ *
    (x : leviPreimage (singletons (m + 1)) σ)⁻¹ = 1
  rw [hcomm']
  group

/-- The commutator character is trivial exactly at central elements; the coefficient character
is faithful. -/
theorem conjCharacter_eq_one_iff (x : P.subgroup) :
    P.conjCharacter x = 1 ↔
      (x : leviPreimage (singletons (m + 1)) σ) ∈
        Subgroup.center (leviPreimage (singletons (m + 1)) σ) := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff]
    intro a
    have h1 : P.conjCharacter x a = 1 := by rw [h]; rfl
    have hker : ((a * x * a⁻¹ * (x : leviPreimage (singletons (m + 1)) σ)⁻¹ :
        leviPreimage (singletons (m + 1)) σ) : σ.Extension) ∈ (inl σ).range := by
      rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
      exact projection_commutator_leviPreimage a x
    obtain ⟨ζ, hζ⟩ := hker
    have h3 : P.conjCharacter x a = ε.val ζ := by
      rw [← P.coefficient ζ]
      exact congrArg P.character (Subtype.ext (Subtype.ext hζ.symm))
    have hζ1 : ζ = 1 := ε.property ((h3.symm.trans h1).trans (map_one ε.val).symm)
    subst hζ1
    rw [map_one] at hζ
    have he : a * (x : leviPreimage (singletons (m + 1)) σ) * a⁻¹ *
        (x : leviPreimage (singletons (m + 1)) σ)⁻¹ = 1 := Subtype.ext hζ.symm
    calc a * (x : leviPreimage (singletons (m + 1)) σ) =
        (a * x * a⁻¹ * (x : leviPreimage (singletons (m + 1)) σ)⁻¹) * (x * a) := by group
      _ = x * a := by rw [he, one_mul]
  · intro h
    refine MonoidHom.ext fun a => ?_
    rw [MonoidHom.one_apply]
    have hc : a * (x : leviPreimage (singletons (m + 1)) σ) = x * a :=
      Subgroup.mem_center_iff.mp h a
    change P.character _ = 1
    rw [← map_one P.character]
    congr 1
    apply Subtype.ext
    change a * (x : leviPreimage (singletons (m + 1)) σ) * a⁻¹ *
      (x : leviPreimage (singletons (m + 1)) σ)⁻¹ = 1
    rw [hc]
    group

/-- `ω(a x a⁻¹) = ω(a x a⁻¹ x⁻¹) ω(x)`. -/
theorem character_conj (a : leviPreimage (singletons (m + 1)) σ)
    {x : leviPreimage (singletons (m + 1)) σ} (hx : x ∈ P.subgroup) :
    P.character ⟨a * x * a⁻¹, P.conj_mem_subgroup a hx⟩ =
      P.conjCharacter ⟨x, hx⟩ a * P.character ⟨x, hx⟩ := by
  change _ = P.character _ * _
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change a * x * a⁻¹ = a * x * a⁻¹ * x⁻¹ * x
  group

open Classical in
/-- The trace over the cosets of the inducing subgroup of the conjugates of its character
vanishes away from the centre of the covered torus. -/
theorem sum_character_conj [Fintype (leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup)]
    {x : leviPreimage (singletons (m + 1)) σ} (hx : x ∈ P.subgroup) :
    ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        (P.character ⟨j.out * x * j.out⁻¹, P.conj_mem_subgroup j.out hx⟩ : ℂ) =
      if x ∈ Subgroup.center (leviPreimage (singletons (m + 1)) σ) then
        (Fintype.card (leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup) : ℂ) *
          (P.character ⟨x, hx⟩ : ℂ)
      else 0 := by
  classical
  have := P.subgroup_normal
  obtain ⟨χ, hχ⟩ : ∃ χ : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup →* ℂˣ,
      ∀ a, χ (QuotientGroup.mk a) = P.conjCharacter ⟨x, hx⟩ a :=
    ⟨QuotientGroup.lift P.subgroup (P.conjCharacter ⟨x, hx⟩)
      (fun b hb => MonoidHom.mem_ker.mpr (P.conjCharacter_apply_of_mem ⟨x, hx⟩ hb)),
      fun a => QuotientGroup.lift_mk _ _ a⟩
  have hj : ∀ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
      (P.character ⟨j.out * x * j.out⁻¹, P.conj_mem_subgroup j.out hx⟩ : ℂ) =
        ((Units.coeHom ℂ).comp χ) j * (P.character ⟨x, hx⟩ : ℂ) := by
    intro j
    have h1 : χ j = P.conjCharacter ⟨x, hx⟩ j.out := by
      rw [← hχ, QuotientGroup.out_eq']
    rw [MonoidHom.comp_apply, Units.coeHom_apply, h1, P.character_conj j.out hx, Units.val_mul]
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.sum_mul, sum_hom_units]
  have hiff : (Units.coeHom ℂ).comp χ = 1 ↔
      x ∈ Subgroup.center (leviPreimage (singletons (m + 1)) σ) := by
    rw [← P.conjCharacter_eq_one_iff ⟨x, hx⟩]
    constructor
    · intro h
      refine MonoidHom.ext fun a => Units.ext ?_
      have := DFunLike.congr_fun h (QuotientGroup.mk a)
      simpa [hχ] using this
    · intro h
      refine MonoidHom.ext fun j => ?_
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective j
      simp [hχ, h]
  by_cases hc : x ∈ Subgroup.center (leviPreimage (singletons (m + 1)) σ)
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    simp

end KPPrincipalSeriesCharacter

end Torus

/-! ### Test vectors supported on a conjugate of `Ñ Ω V` -/

section TestVector

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x
local notation "𝒱" => ValuativeRel.valuation F

omit [IsNonarchimedeanLocalField F] in
/-- The lifted principal congruence subgroups decrease with the level. -/
theorem kpLevelSubgroup_antitone {a b : ℕ} (hab : a ≤ b) :
    kpLevelSubgroup σ D b ≤ kpLevelSubgroup σ D a := by
  rintro x ⟨k, hk, rfl⟩
  exact ⟨k, Conductor.principalLevelSubgroup_antitone F m hab hk, rfl⟩

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

theorem mul_mem_cellSet {V : Set σ.Extension} {u y : σ.Extension}
    (hu : u ∈ kpWhittakerSubgroup σ D hn) (hy : y ∈ P.cellSet hn V) : u * y ∈ P.cellSet hn V := by
  obtain ⟨u', hu', b, v, hv, rfl⟩ := hy
  exact ⟨u * u', (kpWhittakerSubgroup σ D hn).mul_mem hu hu', b, v, hv, by group⟩

theorem torus_mul_mem_cellSet {V : Set σ.Extension} (b : P.subgroup) {y : σ.Extension}
    (hy : y ∈ P.cellSet hn V) :
    ((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * y ∈ P.cellSet hn V := by
  obtain ⟨u, hu, b', v, hv, rfl⟩ := hy
  refine ⟨((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * u *
      ((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension)⁻¹,
    conj_mem_kpWhittakerSubgroup hn (b : leviPreimage (singletons (m + 1)) σ).property hu,
    b * b', v, hv, ?_⟩
  simp only [Subgroup.coe_mul]
  group

theorem mul_mem_cellSet_right {V : Subgroup σ.Extension} {y v : σ.Extension}
    (hy : y ∈ P.cellSet hn V) (hv : v ∈ V) : y * v ∈ P.cellSet hn V := by
  obtain ⟨u, hu, b, v', hv', rfl⟩ := hy
  exact ⟨u, hu, b, v' * v, V.mul_mem hv' hv, by group⟩

theorem one_mem_cellSet (V : Subgroup σ.Extension) : (1 : σ.Extension) ∈ P.cellSet hn V :=
  ⟨1, one_mem _, 1, 1, one_mem V, by simp⟩

open Classical in
/-- The scalar function of a test vector: the scalar values of `f₀` cut off to the conjugate
`a (Ñ Ω V) a⁻¹`. -/
def cellTestScalar (V : Set σ.Extension) (a : σ.Extension)
    (f₀ : letI := D.topology; (P.principalSeries hn).obj) (y : σ.Extension) : ℂ :=
  if a⁻¹ * y * a ∈ P.cellSet hn V then P.scalarValue hn f₀ y else 0

/-- The cut-off scalar function is the scalar value function of a vector, when the conjugate of
`V` fixes `f₀`. -/
theorem exists_scalarValue_eq_cellTestScalar (f₀ : letI := D.topology; (P.principalSeries hn).obj)
    (K₀ : letI := D.topology; OpenSubgroup σ.Extension)
    (hK₀ : ∀ (k : K₀) (y : σ.Extension), P.scalarValue hn f₀ (y * k) = P.scalarValue hn f₀ y)
    (V : Subgroup σ.Extension) (hV : @IsOpen σ.Extension D.topology (V : Set σ.Extension))
    (a : leviPreimage (singletons (m + 1)) σ)
    (haV : ∀ v ∈ V, (a : σ.Extension) * v * (a : σ.Extension)⁻¹ ∈ K₀) :
    ∃ h : (letI := D.topology; (P.principalSeries hn).obj),
      P.scalarValue hn h = P.cellTestScalar hn V a f₀ := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hconj : ⇑(MulAut.conj ((a : σ.Extension)⁻¹)).toMonoidHom =
      fun k => (a : σ.Extension)⁻¹ * k * (a : σ.Extension) := by
    funext k
    simp
  let K : OpenSubgroup σ.Extension :=
    { toSubgroup := V.comap (MulAut.conj ((a : σ.Extension)⁻¹)).toMonoidHom
      isOpen' := by
        have hc : Continuous (MulAut.conj ((a : σ.Extension)⁻¹)).toMonoidHom := by
          rw [hconj]
          exact (continuous_const.mul continuous_id).mul continuous_const
        exact hV.preimage hc }
  refine P.exists_scalarValue_eq hn (P.cellTestScalar hn V a f₀) (fun u hu y => ?_)
    (fun b y => ?_) K (fun k y => ?_)
  · have hu' : (a : σ.Extension)⁻¹ * u * (a : σ.Extension) ∈ kpWhittakerSubgroup σ D hn := by
      have h := conj_mem_kpWhittakerSubgroup hn (inv_mem a.property) hu
      rwa [inv_inv] at h
    have hiff : (a : σ.Extension)⁻¹ * (u * y) * a ∈ P.cellSet hn V ↔
        (a : σ.Extension)⁻¹ * y * a ∈ P.cellSet hn V := by
      rw [show (a : σ.Extension)⁻¹ * (u * y) * a =
          ((a : σ.Extension)⁻¹ * u * a) * ((a : σ.Extension)⁻¹ * y * a) by group]
      refine ⟨fun h => ?_, P.mul_mem_cellSet hn hu'⟩
      have h' := P.mul_mem_cellSet hn ((kpWhittakerSubgroup σ D hn).inv_mem hu') h
      rwa [inv_mul_cancel_left] at h'
    simp only [cellTestScalar, hiff, P.scalarValue_unipotent_mul hn f₀ hu]
  · obtain ⟨b', hb'⟩ : ∃ b' : P.subgroup,
        ((b' : leviPreimage (singletons (m + 1)) σ) : σ.Extension) =
          (a : σ.Extension)⁻¹ * ((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * a := by
      have h := P.conj_mem_subgroup a⁻¹ b.property
      rw [inv_inv] at h
      exact ⟨⟨_, h⟩, by simp⟩
    have hiff : (a : σ.Extension)⁻¹ *
          (((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * y) * a ∈ P.cellSet hn V ↔
        (a : σ.Extension)⁻¹ * y * a ∈ P.cellSet hn V := by
      rw [show (a : σ.Extension)⁻¹ *
          (((b : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * y) * a =
          ((b' : leviPreimage (singletons (m + 1)) σ) : σ.Extension) *
            ((a : σ.Extension)⁻¹ * y * a) by rw [hb']; group]
      refine ⟨fun h => ?_, P.torus_mul_mem_cellSet hn b'⟩
      have h' := P.torus_mul_mem_cellSet hn b'⁻¹ h
      simp only [InvMemClass.coe_inv, inv_mul_cancel_left] at h'
      exact h'
    simp only [cellTestScalar, hiff]
    split_ifs
    · exact P.scalarValue_mul hn f₀ b y
    · rw [mul_zero]
  · have hv : (a : σ.Extension)⁻¹ * k * a ∈ V := by
      have h : (MulAut.conj ((a : σ.Extension)⁻¹)).toMonoidHom k ∈ V := k.property
      rwa [hconj] at h
    have hk0 : (k : σ.Extension) ∈ K₀ := by
      have h := haV _ hv
      rwa [show (a : σ.Extension) * ((a : σ.Extension)⁻¹ * k * a) * (a : σ.Extension)⁻¹ = k by
        group] at h
    have hk0' : P.scalarValue hn f₀ (y * k) = P.scalarValue hn f₀ y := hK₀ ⟨k, hk0⟩ y
    have hiff : (a : σ.Extension)⁻¹ * (y * k) * a ∈ P.cellSet hn V ↔
        (a : σ.Extension)⁻¹ * y * a ∈ P.cellSet hn V := by
      rw [show (a : σ.Extension)⁻¹ * (y * k) * a =
          ((a : σ.Extension)⁻¹ * y * a) * ((a : σ.Extension)⁻¹ * k * a) by group]
      refine ⟨fun h => ?_, fun h => P.mul_mem_cellSet_right hn h hv⟩
      have h' := P.mul_mem_cellSet_right hn h (V.inv_mem hv)
      rwa [mul_inv_cancel_right] at h'
    simp only [cellTestScalar, hiff, hk0']

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

open Classical in
/-- The conjugated cut-off kernel `S_{f₀}(a ū̃(t) ũ(s) a⁻¹)` on `ū̃(t) ũ(s) ∈ Ñ Ω V`, and `0`
elsewhere. -/
def cellKernel (g : σ.Extension) (V : Set σ.Extension) (a : σ.Extension)
    (f₀ : letI := D.topology; (P.principalSeries hn).obj) (t s : F) : ℂ :=
  if g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s ∈ P.cellSet hn V then
    P.scalarValue hn f₀
      (a * (g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s) * a⁻¹)
  else 0

variable {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

open Classical in
/-- The kernel of the composite constant: at `(t, s)` with `d = 1 + t s ≠ 0`, where the middle
factor `t̃ = t̃(t, s)` lies in the covered torus, the value `δ^{1/2}(t̃) ω(t̃)` when `t̃` is
central in the covered torus and `v(t / d) ≤ v(ϖ)^M`, and `0` otherwise. At `d = 0` the kernel
is `0`. -/
def simpleCompositeKernel (ϖ : Fˣ) (M : ℕ) (t s : F) : ℂ :=
  if hd : 1 + t * s = 0 then 0 else
    if hz : (⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ :
        leviPreimage (singletons (m + 1)) σ) ∈
          Subgroup.center (leviPreimage (singletons (m + 1)) σ) ∧
        𝒱 (t * (1 + t * s)⁻¹) ≤ 𝒱 (ϖ : F) ^ M then
      (((kpTorusHalfModulus σ D hn ⟨kpSimpleCompositeTorus hn hk g t s,
        kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ : ℝ≥0) : ℝ) : ℂ) *
        (P.centralCharacter ⟨_, hz.1⟩ : ℂ)
    else 0

variable {ϖ : Fˣ}
  (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

include hϖ hA hσ hg in
/-- The value of the conjugated cut-off kernel on the cell. -/
theorem cellKernel_eq_of_mem {M : ℕ} (hlev : IsKPGoodLevel σ D hn M)
    (hM : ∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M → ∃ w : Fˣ, (w : F) ^ n = x)
    (f₀ : letI := D.topology; (P.principalSeries hn).obj)
    (K₀ : letI := D.topology; OpenSubgroup σ.Extension)
    (hK₀ : ∀ (k : K₀) (y : σ.Extension), P.scalarValue hn f₀ (y * k) = P.scalarValue hn f₀ y)
    (a : leviPreimage (singletons (m + 1)) σ)
    (haV : ∀ v ∈ kpLevelSubgroup σ D M, (a : σ.Extension) * v * (a : σ.Extension)⁻¹ ∈ K₀)
    (t s : F) (hd : 1 + t * s ≠ 0) (hval : 𝒱 (t * (1 + t * s)⁻¹) ≤ 𝒱 (ϖ : F) ^ M)
    (hP : (⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ :
      leviPreimage (singletons (m + 1)) σ) ∈ P.subgroup) :
    P.cellKernel hn hk g (kpLevelSubgroup σ D M) a f₀ t s =
      (((kpTorusHalfModulus σ D hn ⟨kpSimpleCompositeTorus hn hk g t s,
        kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ : ℝ≥0) : ℝ) : ℂ) *
        (P.character ⟨a * ⟨kpSimpleCompositeTorus hn hk g t s,
          kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ * a⁻¹, P.conj_mem_subgroup a hP⟩ : ℂ) *
        P.scalarValue hn f₀ 1 := by
  have hmem := (P.mem_cellSet_iff hn hϖ H c hA hσ hk hg hlev hM t s).mpr ⟨hd, hval, hP⟩
  unfold cellKernel
  rw [ite_eq_left hmem]
  have hbr := kpSimpleComposite_bruhat hn hk g t s
  have hv : g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g ∈ kpLevelSubgroup σ D M := by
    rw [inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift hn hk hg]
    exact kpCanonicalRootLift_mem_kpLevelSubgroup hn hk hϖ hlev hval
  have hu : (a : σ.Extension) * kpTransvectionLift σ hn hk (s * (1 + t * s)⁻¹) *
      (a : σ.Extension)⁻¹ ∈ kpWhittakerSubgroup σ D hn :=
    conj_mem_kpWhittakerSubgroup hn a.property (kpUpperUnipotentLift_mem σ D hn _)
  have hK' : ∀ z : σ.Extension, P.scalarValue hn f₀ (z * ((a : σ.Extension) *
      (g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g) * (a : σ.Extension)⁻¹)) =
        P.scalarValue hn f₀ z := fun z => hK₀ ⟨_, haV _ hv⟩ z
  set T : leviPreimage (singletons (m + 1)) σ :=
    ⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ with hT
  set x : P.subgroup := ⟨a * T * a⁻¹, P.conj_mem_subgroup a hP⟩ with hx
  have he : (a : σ.Extension) *
      (g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s) *
        (a : σ.Extension)⁻¹ =
      ((a : σ.Extension) * kpTransvectionLift σ hn hk (s * (1 + t * s)⁻¹) * (a : σ.Extension)⁻¹) *
        ((((x : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * 1) *
          ((a : σ.Extension) * (g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g) *
            (a : σ.Extension)⁻¹)) := by
    rw [hbr]
    change _ = ((a : σ.Extension) * kpTransvectionLift σ hn hk (s * (1 + t * s)⁻¹) *
        (a : σ.Extension)⁻¹) *
      (((a : σ.Extension) * kpSimpleCompositeTorus hn hk g t s * (a : σ.Extension)⁻¹ * 1) *
        ((a : σ.Extension) * (g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g) *
          (a : σ.Extension)⁻¹))
    group
  rw [he, P.scalarValue_unipotent_mul hn f₀ hu, hK', P.scalarValue_mul hn f₀ x 1]
  have hδ : kpTorusHalfModulus σ D hn (x : leviPreimage (singletons (m + 1)) σ) =
      kpTorusHalfModulus σ D hn T := by
    rw [hx]
    change kpTorusHalfModulus σ D hn (a * T * a⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_comm (kpTorusHalfModulus σ D hn a), mul_inv_cancel_right]
  rw [hδ]

include hϖ hA hσ hg in
/-- The trace over the cosets of `Ω` of the conjugated cut-off kernels is a multiple of the kernel
of the composite constant. -/
theorem sum_cellKernel [Fintype (leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup)] {M : ℕ}
    (hlev : IsKPGoodLevel σ D hn M)
    (hM : ∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M → ∃ w : Fˣ, (w : F) ^ n = x)
    (f₀ : letI := D.topology; (P.principalSeries hn).obj)
    (K₀ : letI := D.topology; OpenSubgroup σ.Extension)
    (hK₀ : ∀ (k : K₀) (y : σ.Extension), P.scalarValue hn f₀ (y * k) = P.scalarValue hn f₀ y)
    (haV : ∀ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup, ∀ v ∈ kpLevelSubgroup σ D M,
      ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * v *
        ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension)⁻¹ ∈ K₀)
    (t s : F) :
    ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        P.cellKernel hn hk g (kpLevelSubgroup σ D M)
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s =
      (Fintype.card (leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup) : ℂ) *
        P.scalarValue hn f₀ 1 * P.simpleCompositeKernel hn hk hg ϖ M t s := by
  by_cases hmem : g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s ∈
      P.cellSet hn (kpLevelSubgroup σ D M)
  · obtain ⟨hd, hval, hP⟩ := (P.mem_cellSet_iff hn hϖ H c hA hσ hk hg hlev hM t s).mp hmem
    have hj : ∀ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        P.cellKernel hn hk g (kpLevelSubgroup σ D M)
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s =
        ((((kpTorusHalfModulus σ D hn ⟨kpSimpleCompositeTorus hn hk g t s,
          kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ : ℝ≥0) : ℝ) : ℂ) * P.scalarValue hn f₀ 1) *
          (P.character ⟨j.out * ⟨kpSimpleCompositeTorus hn hk g t s,
            kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ * j.out⁻¹,
              P.conj_mem_subgroup j.out hP⟩ : ℂ) := by
      intro j
      have h1 := P.cellKernel_eq_of_mem hn hk hg H c hA hσ hϖ hlev hM f₀ K₀ hK₀
        (j.out : leviPreimage (singletons (m + 1)) σ) (haV j) t s hd hval hP
      rw [h1]
      ring
    rw [Finset.sum_congr rfl fun j _ => hj j]
    rw [← Finset.mul_sum, P.sum_character_conj hP]
    unfold simpleCompositeKernel
    rw [dite_eq_right hd]
    by_cases hz : (⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ :
        leviPreimage (singletons (m + 1)) σ) ∈ Subgroup.center (leviPreimage (singletons (m + 1)) σ)
    · rw [ite_eq_left hz, dite_eq_left ⟨hz, hval⟩]
      rw [show (P.centralCharacter ⟨_, hz⟩ : ℂ) = (P.character ⟨_, hP⟩ : ℂ) from rfl]
      ring
    · rw [ite_eq_right hz, dite_eq_right (fun h => hz h.1)]
      ring
  · have h0 : ∀ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        P.cellKernel hn hk g (kpLevelSubgroup σ D M)
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s = 0 := fun j => by
      unfold cellKernel
      exact ite_eq_right hmem
    simp only [h0, Finset.sum_const_zero]
    unfold simpleCompositeKernel
    split_ifs with hd hz
    · ring
    · exact absurd ((P.mem_cellSet_iff hn hϖ H c hA hσ hk hg hlev hM t s).mpr
        ⟨hd, hz.2, P.maximal.center_le hz.1⟩) hmem
    · ring

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The scalar function of the first operator, along `g ũ(s) x`, is regularizable for the
multiplier of the second operator. -/
theorem isKPRegularizable_regularizedSimpleScalar
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    IsKPRegularizable n
      ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
      (fun s => P.regularizedSimpleScalar hn hk hg H c hA hσ μ f
        (g * kpTransvectionLift σ hn hk s * x)) := by
  obtain ⟨I, hI⟩ := P.exists_regularized_simple_intertwiner hn hk hg H c hA hσ μ
  have h := (P.weylTwist hg).isKPRegularizable_simpleIntegrand hn hk
    (projection_inv_of_simpleReflection hg) H c hA hσ (I f) x
  convert h using 1
  funext s
  simp only [simpleIntegrand, inv_inv, hI]

/-- The composite scalar function of a test vector at the identity is the double regularized
integral of the conjugated cut-off kernel. The conjugation by `a` is undone by the change of
variables `(t, s) ↦ (β t, β⁻¹ s)`, whose two Jacobians cancel. -/
theorem cellKernel_regularized (V : Set σ.Extension) (a : leviPreimage (singletons (m + 1)) σ)
    (f₀ h : letI := D.topology; (P.principalSeries hn).obj)
    (hh : P.scalarValue hn h = P.cellTestScalar hn V a f₀) :
    (∀ s, IsKPRegularizable n (P.simpleMultiplier hn hg H c hA hσ)
      (fun t => P.cellKernel hn hk g V a f₀ t s)) ∧
    IsKPRegularizable n
      ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
      (fun s => kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
        (fun t => P.cellKernel hn hk g V a f₀ t s)) ∧
    kpRegularizedIntegral μ n
      ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
      (fun s => kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
        (fun t => P.cellKernel hn hk g V a f₀ t s)) =
      P.compositeSimpleScalar hn hk hg H c hA hσ μ h 1 := by
  obtain ⟨τ, hτ⟩ := exists_projection_eq_diagonalUnits a⁻¹
  have hτ' : projection σ ((a : σ.Extension)⁻¹) = diagonalUnits τ := hτ
  set β : F := ((τ k' : Fˣ) : F)⁻¹ * (τ k : F) with hβdef
  set β' : F := ((τ k : Fˣ) : F)⁻¹ * (τ k' : F) with hβ'def
  have hβ : β ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _)
  have hβ' : β' ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _)
  have hββ : ‖β‖ₐ * ‖β'‖ₐ = 1 := by
    rw [← map_mul]
    have h1 := Units.ne_zero (τ k)
    have h2 := Units.ne_zero (τ k')
    have : β * β' = 1 := by
      rw [hβdef, hβ'def]
      field_simp
    rw [this, map_one]
  have e₁ : ∀ x : F, (a : σ.Extension) * (g⁻¹ * kpTransvectionLift σ hn hk x * g) *
      (a : σ.Extension)⁻¹ = g⁻¹ * kpTransvectionLift σ hn hk (β * x) * g := by
    intro x
    have h := inv_mul_lowerLift_mul hn hk hg hτ' x
    rwa [inv_inv] at h
  have e₂ : ∀ x : F, (a : σ.Extension) * kpTransvectionLift σ hn hk x * (a : σ.Extension)⁻¹ =
      kpTransvectionLift σ hn hk (β' * x) := by
    intro x
    have h := inv_mul_kpTransvectionLift_mul hn hk hτ' x
    rwa [inv_inv] at h
  have hK : ∀ t s, P.cellKernel hn hk g V a f₀ t s =
      P.simpleIntegrand hn hk g h (g * kpTransvectionLift σ hn hk (β' * s) * 1) (β * t) := by
    intro t s
    have hY : g⁻¹ * kpTransvectionLift σ hn hk (β * t) *
        (g * kpTransvectionLift σ hn hk (β' * s) * 1) =
        (a : σ.Extension) * (g⁻¹ * kpTransvectionLift σ hn hk t * g *
          kpTransvectionLift σ hn hk s) * (a : σ.Extension)⁻¹ := by
      rw [show g⁻¹ * kpTransvectionLift σ hn hk (β * t) *
          (g * kpTransvectionLift σ hn hk (β' * s) * 1) =
          (g⁻¹ * kpTransvectionLift σ hn hk (β * t) * g) * kpTransvectionLift σ hn hk (β' * s) by
        group]
      rw [← e₁, ← e₂]
      group
    have hY' : (a : σ.Extension)⁻¹ * ((a : σ.Extension) * (g⁻¹ * kpTransvectionLift σ hn hk t * g *
        kpTransvectionLift σ hn hk s) * (a : σ.Extension)⁻¹) * (a : σ.Extension) =
        g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s := by
      group
    simp only [simpleIntegrand, hY, hh, cellTestScalar, cellKernel]
    rw [hY']
  have hreg := fun s => P.isKPRegularizable_simpleIntegrand hn hk hg H c hA hσ h
    (g * kpTransvectionLift σ hn hk (β' * s) * 1)
  have hG := P.isKPRegularizable_regularizedSimpleScalar hn hk hg H c hA hσ μ h 1
  have hinner : ∀ s, kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
      (fun t => P.cellKernel hn hk g V a f₀ t s) =
        (((‖β‖ₐ)⁻¹ : ℝ) : ℂ) * P.regularizedSimpleScalar hn hk hg H c hA hσ μ h
          (g * kpTransvectionLift σ hn hk (β' * s) * 1) := by
    intro s
    rw [show (fun t => P.cellKernel hn hk g V a f₀ t s) = fun t =>
        P.simpleIntegrand hn hk g h (g * kpTransvectionLift σ hn hk (β' * s) * 1) (β * t) from
      funext fun t => hK t s]
    exact kpRegularizedIntegral_comp_mul (hreg s) hβ
  have houter : (fun s => kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
      (fun t => P.cellKernel hn hk g V a f₀ t s)) = fun s =>
        (((‖β‖ₐ)⁻¹ : ℝ) : ℂ) * (fun s => P.regularizedSimpleScalar hn hk hg H c hA hσ μ h
          (g * kpTransvectionLift σ hn hk s * 1)) (β' * s) :=
    funext hinner
  refine ⟨fun s => ?_, ?_, ?_⟩
  · rw [show (fun t => P.cellKernel hn hk g V a f₀ t s) = fun t =>
        P.simpleIntegrand hn hk g h (g * kpTransvectionLift σ hn hk (β' * s) * 1) (β * t) from
      funext fun t => hK t s]
    exact (hreg s).comp_mul hβ
  · rw [houter]
    exact (hG.comp_mul hβ').const_mul _
  · rw [houter, kpRegularizedIntegral_const_mul (hG.comp_mul hβ'),
      kpRegularizedIntegral_comp_mul hG hβ']
    unfold compositeSimpleScalar
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, hββ, inv_one, Complex.ofReal_one, one_mul]

include hϖ in
/-- The constant of the composite of the two regularized operators of a simple reflection is the
double regularized integral of `simpleCompositeKernel` at a level index `M` chosen large enough.
The proof fixes a seed vector `f₀` with `S_{f₀}(1) ≠ 0` and an open subgroup `K₀` under which
`S_{f₀}` is right invariant, and a representative `a` of each coset of the finite quotient of the
covered torus by `Ω`. It takes `M` at least a good level with `a V_M a⁻¹ ⊆ K₀` for each of these
finitely many representatives `a`, and at least the Hensel level of `n`-th powers. It evaluates the
composite on test vectors supported on the conjugates `a (Ñ Ω V_M) a⁻¹` for these `a`, and sums:
the trace of the conjugates of `ω` vanishes away from the centre. -/
theorem exists_compositeSimpleScalar_eq_kernel
    (hP : kpWeylTwist σ hg P.centralCharacter ≠ P.centralCharacter) :
    ∃ C : ℂ, (∀ f x, P.compositeSimpleScalar hn hk hg H c hA hσ μ f x =
        C * P.scalarValue hn f x) ∧
      ∃ M : ℕ, 0 < M ∧ (∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M → ∃ w : Fˣ, (w : F) ^ n = x) ∧
        (∀ s, IsKPRegularizable n (P.simpleMultiplier hn hg H c hA hσ)
          (fun t => P.simpleCompositeKernel hn hk hg ϖ M t s)) ∧
        IsKPRegularizable n
          ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
          (fun s => kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
            (fun t => P.simpleCompositeKernel hn hk hg ϖ M t s)) ∧
        C = kpRegularizedIntegral μ n
          ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
          (fun s => kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
            (fun t => P.simpleCompositeKernel hn hk hg ϖ M t s)) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨C, hC⟩ := P.exists_compositeSimpleScalar_eq hn hk hg H c hA hσ μ hP
  refine ⟨C, hC, ?_⟩
  obtain ⟨f₁, y₁, hf₁⟩ := P.exists_scalarValue_ne_zero hn
  set f₀ := (P.principalSeries hn).obj.representation y₁ f₁ with hf₀
  have hc₀ : P.scalarValue hn f₀ 1 ≠ 0 := by
    rw [hf₀, P.scalarValue_action hn y₁ 1 f₁, one_mul]
    exact hf₁
  obtain ⟨K₀, hK₀⟩ := P.scalarValue_exists_openSubgroup hn f₀
  have := P.finite_quotient hn
  let : Fintype (leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup) := Fintype.ofFinite _
  have hU : (⋂ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
      {v : σ.Extension | ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * v *
        ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension)⁻¹ ∈ K₀}) ∈
      𝓝 (1 : σ.Extension) := by
    rw [Filter.iInter_mem]
    intro j
    have hc : Continuous fun v : σ.Extension =>
        ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * v *
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension)⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h1 : (K₀ : Set σ.Extension) ∈ 𝓝 (((j.out : leviPreimage (singletons (m + 1)) σ) :
        σ.Extension) * 1 * ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension)⁻¹) := by
      rw [mul_one, mul_inv_cancel]
      exact K₀.isOpen.mem_nhds (one_mem K₀)
    exact hc.continuousAt.preimage_mem_nhds h1
  obtain ⟨a₀, hgood, hsub⟩ := exists_isKPGoodLevel_subset σ D hn hU
  obtain ⟨M₁, hM₁⟩ := exists_pow_eq_of_valuation_sub_one_le hϖ hn
  set M := max a₀ M₁ with hMdef
  have hlev : IsKPGoodLevel σ D hn M := IsKPGoodLevel.mono σ D hn hgood (le_max_left _ _)
  have hM : ∀ x : F, 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ M → ∃ w : Fˣ, (w : F) ^ n = x :=
    hM₁ M (le_max_right _ _)
  have haV : ∀ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup, ∀ v ∈ kpLevelSubgroup σ D M,
      ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) * v *
        ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension)⁻¹ ∈ K₀ := by
    intro j v hv
    have h := hsub (kpLevelSubgroup_antitone (le_max_left a₀ M₁) hv)
    exact Set.mem_iInter.mp h j
  have hex : ∀ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
      ∃ h : (P.principalSeries hn).obj, P.scalarValue hn h =
        P.cellTestScalar hn (kpLevelSubgroup σ D M)
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ :=
    fun j => P.exists_scalarValue_eq_cellTestScalar hn f₀ K₀ hK₀ (kpLevelSubgroup σ D M)
      (isOpen_kpLevelSubgroup σ D M) j.out (haV j)
  choose h hh using hex
  have hper := fun j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup =>
    P.cellKernel_regularized hn hk hg H c hA hσ μ (kpLevelSubgroup σ D M)
    j.out f₀ (h j) (hh j)
  have hval : ∀ j, P.compositeSimpleScalar hn hk hg H c hA hσ μ (h j) 1 =
      C * P.scalarValue hn f₀ 1 := by
    intro j
    rw [hC, hh j]
    unfold cellTestScalar
    rw [ite_eq_left (by rw [mul_one, inv_mul_cancel]; exact P.one_mem_cellSet hn _)]
  set N : ℂ := (Fintype.card (leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup) : ℂ) with hNdef
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNc : N * P.scalarValue hn f₀ 1 ≠ 0 := mul_ne_zero hN hc₀
  have hΦ : ∀ t s, P.simpleCompositeKernel hn hk hg ϖ M t s =
      (N * P.scalarValue hn f₀ 1)⁻¹ *
        ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
          P.cellKernel hn hk g (kpLevelSubgroup σ D M)
            ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s := by
    intro t s
    rw [P.sum_cellKernel hn hk hg H c hA hσ hϖ hlev hM f₀ K₀ hK₀ haV t s, ← hNdef, ← mul_assoc,
      inv_mul_cancel₀ hNc, one_mul]
  have hsum_reg : ∀ s, IsKPRegularizable n (P.simpleMultiplier hn hg H c hA hσ)
      (fun t => ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        P.cellKernel hn hk g (kpLevelSubgroup σ D M)
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s) :=
    fun s => IsKPRegularizable.sum Finset.univ (fun j _ => (hper j).1 s)
  have hsum_L : ∀ s, kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
      (fun t => ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        P.cellKernel hn hk g (kpLevelSubgroup σ D M)
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s) =
      ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
          (fun t => P.cellKernel hn hk g (kpLevelSubgroup σ D M)
            ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s) :=
    fun s => kpRegularizedIntegral_sum μ Finset.univ (fun j _ => (hper j).1 s)
  have hout_reg : IsKPRegularizable n
      ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
      (fun s => ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
          (fun t => P.cellKernel hn hk g (kpLevelSubgroup σ D M)
            ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s)) :=
    IsKPRegularizable.sum Finset.univ (fun j _ => (hper j).2.1)
  have hout_L : kpRegularizedIntegral μ n
      ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
      (fun s => ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
          (fun t => P.cellKernel hn hk g (kpLevelSubgroup σ D M)
            ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s)) =
      N * (C * P.scalarValue hn f₀ 1) := by
    rw [kpRegularizedIntegral_sum μ Finset.univ (fun j _ => (hper j).2.1)]
    rw [Finset.sum_congr rfl fun j _ => ((hper j).2.2.trans (hval j)), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hinner : ∀ s, (fun t => P.simpleCompositeKernel hn hk hg ϖ M t s) = fun t =>
      (N * P.scalarValue hn f₀ 1)⁻¹ * ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
        P.cellKernel hn hk g (kpLevelSubgroup σ D M)
          ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s :=
    fun s => funext fun t => hΦ t s
  have hfun : (fun s => kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
      (fun t => P.simpleCompositeKernel hn hk hg ϖ M t s)) = fun s =>
        (N * P.scalarValue hn f₀ 1)⁻¹ * ∑ j : leviPreimage (singletons (m + 1)) σ ⧸ P.subgroup,
          kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ)
            (fun t => P.cellKernel hn hk g (kpLevelSubgroup σ D M)
              ((j.out : leviPreimage (singletons (m + 1)) σ) : σ.Extension) f₀ t s) := by
    funext s
    rw [hinner s, kpRegularizedIntegral_const_mul (hsum_reg s), hsum_L s]
  refine ⟨M, hlev.pos, hM, fun s => ?_, ?_, ?_⟩
  · rw [hinner s]
    exact (hsum_reg s).const_mul _
  · rw [hfun]
    exact hout_reg.const_mul _
  · rw [hfun, kpRegularizedIntegral_const_mul hout_reg, hout_L, eq_inv_mul_iff_mul_eq₀ hNc]
    ring

end KPPrincipalSeriesCharacter

end TestVector

end Langlands.KazhdanPatterson
