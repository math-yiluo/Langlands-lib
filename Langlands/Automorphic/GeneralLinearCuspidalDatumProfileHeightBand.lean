import Langlands.Automorphic.GeneralLinearCuspidalDatumWavePacket
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Group.GL.BlockDeterminant
import Langlands.Global.AdelicWeylParameterEquivalence

/-! # Character-height bounds from compact profiles -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints GeneralLinearStandardFamily
open Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.PrimitiveAdelicHeight Langlands.Global.PositiveRealTorus
  Langlands.Global.AdelicBlockEisensteinGeometry

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F n
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "l" => StandardParabolicFamily.l (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "K" => standardCompactPoints F n
local notation "MB" => blockLeviScheme (Fin n) (CommRingCat.of F) (blockShapeWeight B)

private local instance profileHeightGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance profileHeightGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- Every rational parabolic character height is a fixed real linear functional of the
block determinant height vector. -/
theorem exists_cuspidalDatumCharacterHeightLinear (hK : IsIwasawaCompact p K)
    (χ : rationalCharacters P) :
    ∃ ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∀ g : AdelicGroupPoints F GLG,
      hK.height g χ = ℓ (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) := by
  classical
  let e := leviIso F B
  let eP := parabolicIso F B
  let χB := characterRestrict e.inv (characterRestrict l χ)
  let b : Module.Basis (Fin k) ℤ (rationalCharacters MB) :=
    blockDeterminantBasis B (CommRingCat.of F)
  let θ (j : Fin k) := blockCharacter F B j
  let z (j : Fin k) := b.repr χB j
  let ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j : Fin k, (z j : ℝ) • LinearMap.proj j
  have hl : l ≫ eP.hom = e.hom ≫ blockLeviInclusion F B := by
    let pB := blockParabolicHom (Fin n) (CommRingCat.of F) (blockShapeWeight B)
    have hMono : Mono pB.hom.hom :=
      (isClosedSubgroup_blockParabolicHom (Fin n) (CommRingCat.of F) (blockShapeWeight B)).mono_overHom
    let : Mono pB := (Grp.forget _).mono_of_mono_map hMono
    apply (cancel_mono pB).mp
    have hp₁ : eP.hom ≫ pB = p := parabolicIso_hom_comp F B
    have hp₂ : e.hom ≫ blockLeviInclusion F B ≫ pB = l ≫ p := leviIso_hom_comp F B
    rw [Category.assoc, hp₁, Category.assoc, hp₂]
  have hblock (j : Fin k) :
      characterRestrict e.hom (b j) = characterRestrict l (θ j) := by
    rw [show b j = _ from blockDeterminantBasis_apply B (CommRingCat.of F) j,
      ← characterRestrict_blockLeviInclusion_parabolicBlockCharacter F B j]
    change _ = characterRestrict l (characterRestrict eP.hom
      (parabolicBlockCharacter B (CommRingCat.of F) j))
    simpa only [characterRestrict_comp, AddMonoidHom.comp_apply] using
      congrArg (fun f => characterRestrict f (parabolicBlockCharacter B (CommRingCat.of F) j)) hl.symm
  have hχ : χ = ∑ j, z j • θ j := by
    apply ((fam).isCompatible J).levi.characterRestrict_bijective.injective
    have hsum : ∑ j, z j • b j = χB := b.sum_repr χB
    calc
      characterRestrict l χ = characterRestrict e.hom χB := by
        change _ = ((characterRestrict e.hom).comp (characterRestrict e.inv)) (characterRestrict l χ)
        rw [← characterRestrict_comp, e.hom_inv_id, characterRestrict_id]
        rfl
      _ = characterRestrict e.hom (∑ j, z j • b j) := congrArg _ hsum.symm
      _ = characterRestrict l (∑ j, z j • θ j) := by
        simp only [map_sum, map_zsmul, hblock]
  refine ⟨ℓ, fun g => ?_⟩
  let H : rationalCharacters P →+ ℝ := hK.height g
  have hcoords : cuspidalDatumHeight d hd (adelicHomeomorph F n g) = fun j => H (θ j) :=
    cuspidalDatumHeight_adelicHomeomorph d hd hK g
  change H χ = _
  calc
    H χ = H (∑ j, z j • θ j) := congrArg _ hχ
    _ = ∑ j, (z j : ℝ) * H (θ j) := by
      simp only [map_sum, map_zsmul, zsmul_eq_mul]
    _ = ℓ (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) := by
      rw [hcoords]
      simp [ℓ]

/-- On the determinant-norm-one subgroup the sum of the block heights is zero. -/
theorem sum_cuspidalDatumHeight_normOne (g : normOneSubgroup F GLG) :
    (∑ j, cuspidalDatumHeight d hd (adelicHomeomorph F n g.val) j) = 0 := by
  classical
  let hKb := isIwasawaCompact_p_blockIndex F n B
  obtain ⟨q₀, c, hc, hqc⟩ := hKb.exists_eq g.val
  let q : AdelicBlockParabolic.Full F B :=
    ⟨adelicHomeomorph F n (map F P GLG p q₀),
      (mem_range_map_p_blockIndex_iff B _).mp ⟨q₀, rfl⟩⟩
  have hfac : q.val * adelicHomeomorph F n c = adelicHomeomorph F n g.val := by
    change adelicHomeomorph F n (map F P GLG p q₀) * _ = _
    rw [← map_mul, hqc]
  have hcN := (mem_normOneSubgroup_iff_determinantNorm F n c).mp
    (compactSubgroup_le_normOneSubgroup F GLG K hKb.isCompact hc)
  have hg := (mem_normOneSubgroup_iff_determinantNorm F n g.val).mp g.property
  change determinantNorm F n (adelicHomeomorph F n c) = 1 at hcN
  change determinantNorm F n (adelicHomeomorph F n g.val) = 1 at hg
  have hq : determinantNorm F n q.val = 1 := by
    rw [← hfac, map_mul, hcN, mul_one] at hg
    exact hg
  let D (j : Fin k) := blockDeterminantNorm F B j ((B).leviProjection (Adeles F) q)
  have hprod : ∏ j, D j = 1 := by
    rw [← hq]
    change (∏ j, IdeleAbsoluteValue.full F
      (Langlands.GeneralLinear.determinant ((B).leviProjection (Adeles F) q j))) =
        IdeleAbsoluteValue.full F (Langlands.GeneralLinear.determinant q.val)
    rw [Langlands.GeneralLinear.determinant_blockParabolic, map_prod]
  have hpos (j : Fin k) : ((D j : ℝ≥0) : ℝ) ≠ 0 := by
    exact_mod_cast (D j).ne_zero
  have hprod' := congrArg (fun t : ℝ≥0ˣ => ((t : ℝ≥0) : ℝ)) hprod
  simp only [Units.coe_prod, NNReal.coe_prod, Units.val_one, NNReal.coe_one] at hprod'
  have hcoords : cuspidalDatumHeight d hd (adelicHomeomorph F n g.val) = fun j : Fin k =>
      Real.log ((D j : ℝ≥0) : ℝ) := by
    refine (cuspidalDatumHeight_adelicHomeomorph d hd hKb g.val).trans ?_
    funext j
    exact height_blockCharacter hKb g.val q hc hfac j
  rw [hcoords]
  rw [← Real.log_prod (fun j _ => hpos j), hprod', Real.log_one]

/-- Compact sets of projected profile coordinates on the norm-one group give lower bounds
for every rational parabolic character height. -/
def CuspidalDatumProfileHeightBandStatement (hK : IsIwasawaCompact p K) : Prop :=
  ∀ (χ : rationalCharacters P) (S : Set (Fin k → ℝ)), IsCompact S →
    ∃ L : ℝ, ∀ g : normOneSubgroup F GLG,
      cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g.val)) ∈ S →
        L ≤ (hK).height g.val χ

theorem cuspidalDatumProfileHeightBand (hK : IsIwasawaCompact p K) :
    CuspidalDatumProfileHeightBandStatement d hd hK := by
  classical
  intro χ S hS
  obtain ⟨ℓ, hℓ⟩ := exists_cuspidalDatumCharacterHeightLinear d hd hK χ
  by_cases hn : S.Nonempty
  · have hc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    obtain ⟨x, _, hmin⟩ := hS.exists_isMinOn hn hc.continuousOn
    refine ⟨ℓ x, fun g hg => ?_⟩
    have hproj : cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g.val)) =
        cuspidalDatumHeight d hd (adelicHomeomorph F n g.val) := by
      simp [cuspidalDatumCentreProjection, sum_cuspidalDatumHeight_normOne d hd g]
    rw [hproj] at hg
    rw [hℓ]
    exact hmin hg
  · exact ⟨0, fun _ hg => (hn ⟨_, hg⟩).elim⟩

end Langlands.Automorphic.DiscreteHeckeIsolation
