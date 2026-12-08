import Langlands.Global.GeneralLinearAdjacentSwapRestrictionGeometry
import Langlands.Global.GeneralLinearBlockSectionRestriction
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetFinite
import Langlands.Automorphic.RealPlaceParameterNormPowerTwist

/-! # Symmetries of the twisted adjacent-swap restriction -/

noncomputable section

universe u v w

open NumberField IsDedekindDomain
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Automorphic (blockShapeSingleEmbedding)
open Automorphic.RealPlaceNormPowerTwist (normPower_adelicDeterminant)
open GeneralLinear (BlockShape)
open PrimitiveAdelicHeight FiniteAdelicGL
open GeneralLinearBlockSection
open CuspidalPairEisenstein (blockShape)
open CuspidalPairEisenstein.Oneplace (adelicAt adelic_ext adelicAt_mem_standardCompact
  comp_eq_map comp_adelicAt comp_adelicAt_of_ne infinite_adelicAt map_reindex)

variable {F : Type u} [Field F] [NumberField F]
variable {N : ℕ} (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length) {r t : ℕ}

local notation "C" => B.permute (B.adjacentSwap j h)
local notation "D" => BlockShape.adjacentMerge C j h
local notation "iₘ" => BlockShape.adjacentMergeIndex C j h
variable (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1)
  (ht : B.size ⟨j + 1, h⟩ = t + 1)

/-- Restriction to the merged block with a determinant norm power on the
two-block source group. -/
def adjacentSwapTwistedRestriction (s : ℂ) (φ : AdelicGL F N → ℂ) (k : AdelicGL F N) :
    AdelicGL F (r + t + 2) → ℂ :=
  twistedBlockRestriction D iₘ (HeckeCharacter.normPower F s) φ k ∘
    GeneralLinear.reindex (finCongr (adjacentSwap_merged_size_eq B j h hr ht))

private theorem adelicDeterminant_reindex_finCongr {d e : ℕ} (he : d = e)
    (χ : HeckeCharacter F) (x : AdelicGL F d) :
    χ.adelicDeterminant e (GeneralLinear.reindex (finCongr he) x) =
      χ.adelicDeterminant d x := by
  subst e
  rfl

theorem adjacentSwapTwistedRestriction_apply (s : ℂ) (φ : AdelicGL F N → ℂ)
    (k : AdelicGL F N) (x : AdelicGL F (r + t + 2)) :
    adjacentSwapTwistedRestriction B j h hr ht s φ k x =
      ((HeckeCharacter.normPower F s).adelicDeterminant (r + t + 2) x : ℂ) *
        φ (adjacentSwapMatrixEmbedding B j h hr ht x * k) := by
  simp only [adjacentSwapTwistedRestriction, Function.comp_apply, twistedBlockRestriction,
    adelicDeterminant_reindex_finCongr]
  rfl

private theorem twistedBlockRestriction_reindex_regularity (E : BlockShape N) (i : Fin E.length)
    {d : ℕ} (hd : d = E.size i) (χ : HeckeCharacter F) {φ : AdelicGL F N → ℂ}
    (k : standardCompact F N)
    (hs : ∀ b : FiniteAdelicGL F N,
      (fun a => φ (AdelicGL.pair F N a b)) ∈ ArchimedeanGL.smoothFunctions F N)
    (hf : ∃ J : OpenSubgroup (FiniteAdelicGL F N),
      ∀ (c : J) (g : AdelicGL F N), φ (g * AdelicGL.ofFinite F N c.val) = φ g)
    (hK : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun c : standardCompact F N => fun g => φ (g * c.val))))) :
    let ψ := twistedBlockRestriction E i χ φ k.val ∘ GeneralLinear.reindex (finCongr hd)
    (∀ b : FiniteAdelicGL F d,
      (fun a => ψ (AdelicGL.pair F d a b)) ∈ ArchimedeanGL.smoothFunctions F d) ∧
    (∃ J : OpenSubgroup (FiniteAdelicGL F d),
      ∀ (c : J) (g : AdelicGL F d), ψ (g * AdelicGL.ofFinite F d c.val) = ψ g) ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun c : standardCompact F d => fun g => ψ (g * c.val)))) := by
  subst d
  exact ⟨twistedBlockRestriction_smooth E i χ k.val hs,
    twistedBlockRestriction_openSubgroup E i χ k.val hf,
    twistedBlockRestriction_compactFinite E i χ k hK⟩

/-- The twisted restriction is archimedean smooth, finite smooth and right
compact finite under the corresponding ambient hypotheses. -/
theorem adjacentSwapTwistedRestriction_regularity (s : ℂ) {φ : AdelicGL F N → ℂ}
    (k : standardCompact F N)
    (hs : ∀ b : FiniteAdelicGL F N,
      (fun a => φ (AdelicGL.pair F N a b)) ∈ ArchimedeanGL.smoothFunctions F N)
    (hf : ∃ J : OpenSubgroup (FiniteAdelicGL F N),
      ∀ (c : J) (g : AdelicGL F N), φ (g * AdelicGL.ofFinite F N c.val) = φ g)
    (hK : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun c : standardCompact F N => fun g => φ (g * c.val))))) :
    let ψ := adjacentSwapTwistedRestriction B j h hr ht s φ k.val
    (∀ b : FiniteAdelicGL F (r + t + 2),
      (fun a => ψ (AdelicGL.pair F (r + t + 2) a b)) ∈
        ArchimedeanGL.smoothFunctions F (r + t + 2)) ∧
    (∃ J : OpenSubgroup (FiniteAdelicGL F (r + t + 2)),
      ∀ (c : J) (g : AdelicGL F (r + t + 2)),
        ψ (g * AdelicGL.ofFinite F (r + t + 2) c.val) = ψ g) ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun c : standardCompact F (r + t + 2) => fun g => ψ (g * c.val)))) :=
  twistedBlockRestriction_reindex_regularity D iₘ (adjacentSwap_merged_size_eq B j h hr ht)
    (HeckeCharacter.normPower F s) k hs hf hK

private theorem reindex_finCongr_mem_standardCompact {d e : ℕ} (he : d = e)
    {x : AdelicGL F d} (hx : x ∈ standardCompact F d) :
    GeneralLinear.reindex (finCongr he) x ∈ standardCompact F e := by
  subst e
  exact hx

theorem adjacentSwapMatrixEmbedding_mem_standardCompact
    {x : AdelicGL F (r + t + 2)} (hx : x ∈ standardCompact F (r + t + 2)) :
    adjacentSwapMatrixEmbedding B j h hr ht x ∈ standardCompact F N :=
  blockShapeSingleEmbedding_mem_standardCompact D iₘ
    (reindex_finCongr_mem_standardCompact (adjacentSwap_merged_size_eq B j h hr ht) hx)

private theorem map_adjacentSwapMatrixEmbedding {A : Type v} {R : Type w}
    [CommRing A] [CommRing R] (f : A →+* R) (x : Langlands.GeneralLinear (r + t + 2) A) :
    Matrix.GeneralLinearGroup.map f (adjacentSwapMatrixEmbedding B j h hr ht x) =
      adjacentSwapMatrixEmbedding B j h hr ht (Matrix.GeneralLinearGroup.map f x) := by
  simp only [adjacentSwapMatrixEmbedding, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_blockShapeSingleEmbedding, map_reindex]

private theorem adjacentSwapMatrixEmbedding_adelicAt (v : FinitePlace F)
    (x : FiniteLocalGL F (r + t + 2) v) :
    adjacentSwapMatrixEmbedding B j h hr ht (adelicAt F (r + t + 2) v x) =
      adelicAt F N v (adjacentSwapMatrixEmbedding B j h hr ht x) := by
  apply adelic_ext
  · have hm : AdelicGL.infinite F N
        (adjacentSwapMatrixEmbedding B j h hr ht (adelicAt F (r + t + 2) v x)) =
      adjacentSwapMatrixEmbedding B j h hr ht
        (AdelicGL.infinite F (r + t + 2) (adelicAt F (r + t + 2) v x)) :=
      map_adjacentSwapMatrixEmbedding B j h hr ht
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeles F)) _
    rw [hm, infinite_adelicAt, infinite_adelicAt, map_one]
  · intro w
    by_cases hw : w = v
    · subst w
      rw [comp_adelicAt, comp_eq_map, map_adjacentSwapMatrixEmbedding,
        ← comp_eq_map, comp_adelicAt]
    · rw [comp_adelicAt_of_ne _ hw, comp_eq_map, map_adjacentSwapMatrixEmbedding,
        ← comp_eq_map, comp_adelicAt_of_ne _ hw, map_one]

private theorem adjacentSwapMatrixEmbedding_mem_localIntegral (v : FinitePlace F)
    {x : FiniteLocalGL F (r + t + 2) v} (hx : x ∈ localIntegral F (r + t + 2) v) :
    adjacentSwapMatrixEmbedding B j h hr ht x ∈ localIntegral F N v := by
  have hentry (y : FiniteLocalGL F (r + t + 2) v)
      (hy : ∀ a b, y a b ∈ v.adicCompletionIntegers F) (a b : Fin N) :
      adjacentSwapMatrixEmbedding B j h hr ht y a b ∈ v.adicCompletionIntegers F := by
    change blockShapeSingleEmbedding D (FiniteCompletion F v) iₘ
      (GeneralLinear.reindex (finCongr (adjacentSwap_merged_size_eq B j h hr ht)) y) a b ∈ _
    by_cases he : (∀ q, a ≠ (D).index iₘ q) ∨ (∀ q, b ≠ (D).index iₘ q)
    · rw [blockShapeSingleEmbedding_apply_of_not_mem D iₘ _ _ _ _ he]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    · push Not at he
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := he
      rw [blockShapeSingleEmbedding_apply_same]
      exact hy _ _
  obtain ⟨hpos, hinv⟩ := (mem_localIntegral F (r + t + 2) v x).mp hx
  refine (mem_localIntegral F N v _).mpr ⟨hentry x hpos, fun a b => ?_⟩
  rw [← map_inv]
  exact hentry x⁻¹ hinv a b

/-- A determinant norm power is trivial on the full standard compact. -/
theorem normPower_adelicDeterminant_eq_one_of_mem_standardCompact (s : ℂ) {d : ℕ}
    {x : AdelicGL F d} (hx : x ∈ standardCompact F d) :
    (HeckeCharacter.normPower F s).adelicDeterminant d x = 1 := by
  have hnorm := continuousMonoidHom_eq_one_on_compactSubgroup
    (AdelicBlockDeterminantCharacter.determinantNorm F d) (standardCompact F d)
    (isCompact_standardCompact F d) hx
  apply Units.ext
  rw [normPower_adelicDeterminant, hnorm]
  simp

/-- An adelic determinant character is trivial on the unipotent radical of a
standard block parabolic. -/
theorem adelicDeterminant_eq_one_of_mem_unipotent (χ : HeckeCharacter F)
    {x : AdelicGL F N} (hx : x ∈ B.unipotentSubgroup (Adeles F)) :
    χ.adelicDeterminant N x = 1 := by
  obtain ⟨hp, hd⟩ := (B.mem_unipotentSubgroup_iff (Adeles F) x).mp hx
  let p : B.parabolic (Adeles F) := ⟨x, hp⟩
  have hp' : B.leviProjection (Adeles F) p = 1 :=
    (B.mem_unipotentRadical_iff (Adeles F) p).mpr hd
  change χ.onIdeles (GeneralLinear.determinant p.val) = 1
  rw [GeneralLinear.determinant_blockParabolic B p, hp']
  simp

theorem adjacentSwapTwistedRestriction_unipotent_mul (s : ℂ) {φ : AdelicGL F N → ℂ}
    (k : AdelicGL F N)
    (hφ : ∀ (u : B.unipotentSubgroup (Adeles F)) (g : AdelicGL F N), φ (u.val * g) = φ g)
    (u : (blockShape r t).unipotentSubgroup (Adeles F)) (x : AdelicGL F (r + t + 2)) :
    adjacentSwapTwistedRestriction B j h hr ht s φ k (u.val * x) =
      adjacentSwapTwistedRestriction B j h hr ht s φ k x := by
  have hu := adjacentSwapMatrixEmbedding_mem_unipotent B j h hr ht u.property
  simp only [adjacentSwapTwistedRestriction_apply, map_mul,
    adelicDeterminant_eq_one_of_mem_unipotent (blockShape r t) _ u.property,
    one_mul, mul_assoc]
  rw [hφ ⟨_, hu⟩]

/-- Restriction preserves right invariance at a finite place where the
ambient section is invariant under the local integral subgroup. -/
theorem adjacentSwapTwistedRestriction_mul_adelicAt (s : ℂ) {φ : AdelicGL F N → ℂ}
    (k : standardCompact F N) (v : FinitePlace F)
    (hφ : ∀ c ∈ localIntegral F N v, ∀ g : AdelicGL F N, φ (g * adelicAt F N v c) = φ g)
    (c : FiniteLocalGL F (r + t + 2) v) (hc : c ∈ localIntegral F (r + t + 2) v)
    (x : AdelicGL F (r + t + 2)) :
    adjacentSwapTwistedRestriction B j h hr ht s φ k.val (x * adelicAt F (r + t + 2) v c) =
      adjacentSwapTwistedRestriction B j h hr ht s φ k.val x := by
  let kₛ := localProjection F N v (AdelicGL.finite F N k.val)
  let cₑ := adjacentSwapMatrixEmbedding B j h hr ht c
  have hkₛ : kₛ ∈ localIntegral F N v :=
    (mem_standardIntegral_iff_local F N _).mp
      ((mem_standardCompact_iff F N k.val).mp k.property).2 v
  have hcₑ : cₑ ∈ localIntegral F N v :=
    adjacentSwapMatrixEmbedding_mem_localIntegral B j h hr ht v hc
  have hc' : kₛ⁻¹ * cₑ * kₛ ∈ localIntegral F N v :=
    mul_mem (mul_mem (inv_mem hkₛ) hcₑ) hkₛ
  have hconj : k.val⁻¹ * adelicAt F N v cₑ * k.val =
      adelicAt F N v (kₛ⁻¹ * cₑ * kₛ) :=
    (AdelicGL.finite_conjugation F N k.val (localInclusion F N v cₑ)).trans
      (congrArg (AdelicGL.ofFinite F N)
        (CuspidalPairEisenstein.ArchimedeanJacquet.localInclusion_conj
          N (AdelicGL.finite F N k.val) v cₑ))
  have he : adelicAt F N v cₑ * k.val =
      k.val * adelicAt F N v (kₛ⁻¹ * cₑ * kₛ) := by
    rw [← hconj, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  simp only [adjacentSwapTwistedRestriction_apply, map_mul,
    normPower_adelicDeterminant_eq_one_of_mem_standardCompact s (adelicAt_mem_standardCompact v hc),
    mul_one, adjacentSwapMatrixEmbedding_adelicAt, mul_assoc]
  change _ * φ (adjacentSwapMatrixEmbedding B j h hr ht x * (adelicAt F N v cₑ * k.val)) = _
  rw [he, ← mul_assoc, hφ _ hc']

end Langlands.Global.GeneralLinearIntertwiningLevi
