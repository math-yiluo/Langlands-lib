import Langlands.Global.GeneralLinearAdjacentSwapSectionSlice

/-! # Restriction to two adjacent blocks with the other Levi arguments fixed -/
noncomputable section

universe u v

open NumberField
open scoped Classical BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Global.GeneralLinearResidual

open GeneralLinearIntertwiningLevi
open private normalizedLeviSlice normalizedLeviSlice_twistedRestriction adjacentSwapCompactArgument
  from Langlands.Global.GeneralLinearAdjacentSwapSectionSlice
open Automorphic AdelicBlockParabolic AdelicBlockDeterminantCharacter PrimitiveAdelicHeight
open GeneralLinear (BlockShape)
open GeneralLinearBlockSection
open CuspidalPairEisenstein (dualRealization IsSection IsSphericalSectionOutside)
variable {F : Type u} [Field F] [NumberField F]
variable {k n : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = n + 1)
variable (j : ℕ) (h : j + 1 < k)

local notation "B" => CuspidalBlockInduction.blockShape hm
local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin k)
local notation "i₁" => (Fin.mk (j + 1) h : Fin k)
local notation "P" => CuspidalPairEisenstein.blockShape (m i₀) (m i₁)
local notation "s₀" => adjacentSwapRestrictionExponent B j
local notation "N" => n + 1
local notation "ψ" => adjacentSwapTwistedRestriction B j h (r := m i₀) (t := m i₁) rfl rfl s₀

/-- Restriction to the merged block after left translation by the block diagonal
matrix of `M`. The two active entries of `M` will be the identity. -/
def adjacentOuterSection (M : FullLevi F B) (φ : AdelicGL F (n + 1) → ℂ)
    (l : standardCompact F (n + 1)) : AdelicGL F (m i₀ + m i₁ + 2) → ℂ :=
  ψ (fun x => φ ((B).leviEmbedding (Adeles F) M * x)) l.val

private def outerPullback (M : FullLevi F B) : (FullLevi F B → ℂ) →ₗ[ℂ] FullLevi F P → ℂ :=
  LinearMap.funLeft ℂ ℂ (fun z : FullLevi F P => M * adjacentSwapLeviPair B j h z)

variable (M : FullLevi F (CuspidalBlockInduction.blockShape hm))

private theorem outerPullback_mem_span {V : Fin k → Type v}
    (h₀M : M i₀ = 1) (h₁M : M i₁ = 1)
    (ev : ∀ i, V i → AdelicGL F (m i + 1) → ℂ) {f : FullLevi F B → ℂ}
    (hf : f ∈ Submodule.span ℂ (Set.range fun v : ∀ i, V i =>
      fun z : FullLevi F B => ∏ i, ev i (v i) (z i))) :
    outerPullback hm j h M f ∈ Submodule.span ℂ (Set.range fun v : V i₀ × V i₁ =>
      fun z : FullLevi F P => ev i₀ v.1 (z (0 : Fin 2)) * ev i₁ v.2 (z (1 : Fin 2))) := by
  have hf' := Submodule.mem_map_of_mem (f := outerPullback hm j h M) hf
  rw [Submodule.map_span] at hf'
  refine (Submodule.span_le.mpr ?_) hf'
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  let rest : Finset (Fin k) := (Finset.univ.erase i₀).erase i₁
  let c : ℂ := ∏ i ∈ rest, ev i (v i) (M i)
  have he :
      outerPullback hm j h M (fun z => ∏ i, ev i (v i) (z i)) =
        c • (fun z : FullLevi F P => ev i₀ (v i₀) (z (0 : Fin 2)) *
          ev i₁ (v i₁) (z (1 : Fin 2))) := by
    funext z
    let g (i : Fin k) := ev i (v i) (M i * adjacentSwapLeviPair B j h z i)
    have hne : i₁ ≠ i₀ := fun e => Nat.ne_of_gt (Nat.lt_succ_self j) (congrArg Fin.val e)
    have hmem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hrest : (∏ i ∈ rest, g i) = c := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have h₁ := Finset.ne_of_mem_erase hi
      have h₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      unfold g
      rw [adjacentSwapLeviPair_of_ne B j h z i
        (fun e => h₀ (Fin.ext e)) (fun e => h₁ (Fin.ext e)), mul_one]
    change (∏ i, g i) = c * _
    rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ g hmem]
    change g i₀ * (g i₁ * ∏ i ∈ rest, g i) = _
    rw [hrest]
    simp only [g, adjacentSwapLeviPair_zero, adjacentSwapLeviPair_one, h₀M, h₁M, one_mul]
    ac_rfl
  rw [he]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(v i₀, v i₁), rfl⟩)

variable [CompactSpace (AdeleQuotient F)]
  {T : ∀ i, CuspidalOperatorRealization F (m i)} {φ : AdelicGL F (n + 1) → ℂ}

private theorem outer_uniform (hφ : IsBlockSection hm T φ) (L : AdelicGL F N) :
    (∀ b : FiniteAdelicGL F N, (fun a => φ (L * AdelicGL.pair F N a b)) ∈
      ArchimedeanGL.smoothFunctions F N) ∧
    (∃ J : OpenSubgroup (FiniteAdelicGL F N), ∀ (c : J) (g : AdelicGL F N),
      φ (L * (g * AdelicGL.ofFinite F N c.val)) = φ (L * g)) ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun c : standardCompact F N => fun g => φ (L * (g * c.val))))) := by
  refine ⟨fun b => ?_, ?_, ?_⟩
  · rw [← AdelicGL.pair_projections F N L]
    simp only [AdelicGL.pair_mul]
    exact CuspidalPairEisenstein.ArchimedeanJacquet.smoothFunctions_mul_left
      ⟨_, hφ.1 (AdelicGL.finite F N L * b)⟩ (AdelicGL.infinite F N L)
  · obtain ⟨J, hJ⟩ := hφ.2.1
    exact ⟨J, fun c g => by rw [← mul_assoc, hJ]⟩
  · let V := Submodule.span ℂ (Set.range (fun c : standardCompact F N => fun g => φ (g * c.val)))
    let D := LinearMap.funLeft ℂ ℂ (fun x => L * x)
    let : FiniteDimensional ℂ V := hφ.2.2.1
    let : FiniteDimensional ℂ (V.map D) := inferInstance
    apply FiniteDimensional.of_injective _ (Submodule.inclusion_injective
      (show Submodule.span ℂ _ ≤ V.map D from Submodule.span_le.mpr ?_))
    rintro _ ⟨c, rfl⟩
    exact ⟨_, Submodule.subset_span (Set.mem_range_self c), funext fun x =>
      congrArg φ (mul_assoc L x c.val)⟩

private theorem outer_unipotent (hφ : IsBlockSection hm T φ)
    (u : (B).unipotentSubgroup (Adeles F)) (x : AdelicGL F N) :
    φ ((B).leviEmbedding (Adeles F) M * (u.val * x)) = φ ((B).leviEmbedding (Adeles F) M * x) := by
  let L := (B).leviEmbedding (Adeles F) M
  have hu : L * u.val * L⁻¹ ∈ (B).unipotentSubgroup (Adeles F) := by
    obtain ⟨u, a, ha, rfl⟩ := u
    let q := (B).leviInParabolic (Adeles F) M
    refine ⟨q * a * q⁻¹, ((B).unipotentRadicalNormal (Adeles F)).conj_mem a ha q, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
    rfl
  rw [show L * (u.val * x) = (L * u.val * L⁻¹) * (L * x) by group]
  exact hφ.2.2.2.1 ⟨_, hu⟩ _

set_option maxHeartbeats 1600000 in
/-- Fixing arbitrary complementary Levi coordinates preserves the two inducing
realizations of the normalized restriction. -/
theorem adjacentOuterSection_isSection (h₀M : M i₀ = 1) (h₁M : M i₁ = 1)
    (l : standardCompact F N) (hφ : IsBlockSection hm T φ) :
    IsSection (T i₀) (dualRealization (T i₁)) (adjacentOuterSection hm j h M φ l) := by
  let L := (B).leviEmbedding (Adeles F) M
  let f := fun x => φ (L * x)
  obtain ⟨hs, hf, hK⟩ := outer_uniform hm hφ L
  obtain ⟨hs', hf', hK'⟩ :=
    adjacentSwapTwistedRestriction_regularity B j h rfl rfl s₀ (φ := f) l hs hf hK
  refine ⟨hs', hf', hK',
    adjacentSwapTwistedRestriction_unipotent_mul B j h rfl rfl s₀ l.val (outer_unipotent hm M hφ), ?_⟩
  intro κ
  let c := adjacentSwapCompactArgument hm j h κ l
  have he : normalizedLeviSlice P (ψ f l.val) κ.val = (leviHalfCharacter F B M : ℂ) •
      outerPullback hm j h M (AdelicBlockScalarSections.normalizedSlice F B φ c) := by
    rw [normalizedLeviSlice_twistedRestriction]
    funext z
    simp only [adjacentSwapLeviPullback, outerPullback, LinearMap.funLeft_apply,
      normalizedLeviSlice, AdelicBlockScalarSections.normalizedSlice, f, L, c, Pi.smul_apply,
      smul_eq_mul, map_mul, Units.val_mul, mul_assoc, mul_inv_rev]
    rw [mul_left_comm, ← mul_assoc (leviHalfCharacter F B M : ℂ),
      mul_inv_cancel₀ (Units.ne_zero _), one_mul]
  change normalizedLeviSlice P (ψ f l.val) κ.val ∈ _
  rw [he, GeneralLinearIntertwiningLevi.dualRealization_dualRealization]
  apply Submodule.smul_mem
  exact outerPullback_mem_span hm j h M h₀M h₁M
    (fun i x => ContinuousRationalFunctions.evaluate F (m i + 1)
      ((T i).realization.toContinuous x)) (hφ.2.2.2.2 c)

end Langlands.Global.GeneralLinearResidual
