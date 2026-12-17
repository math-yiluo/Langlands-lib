import Langlands.Covering.KazhdanPatterson.KPCompactUnitTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceTameUnitMatch
import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Covering.KazhdanPatterson.KPSectionCalibration
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeUnrestrictedProof

/-! # Compact matching pairs at tame finite places -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Global GlobalClassFieldTheory.Reciprocity KTheory IsDedekindDomain Filter
open NumberField hiding FinitePlace InfinitePlace
open GeneralLinear GeneralLinear.Iwasawa
open HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)
open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings w)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "τ" => C.datum.localCocycle (.inl v)
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "e" => kpFinitePlaceCoefficientEquiv hζ v
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "f₁" => kpTraceLinearTailUnit (r := r+1) w
local notation "u₁" => kpTraceTailUnit C.datum C.ε.val w

/-- The finite test conditions for an auxiliary place, including scalar
invariance on the linear side before averaging. -/
structure KPSectionFinitePair (f : G → ℂ) (u : (τ).Extension → ℂ) : Prop where
  test : C.LocalTest w f u
  linear : IsLocallyConstant f
  cover : letI := C.topology; IsLocallyConstant u
  scalar_invariant : ∀ a : (F)ˣ, a ^ n = 1 → ∀ g, f (scalar a * g) = f g
  matches_star : kpTraceFiniteMatch C v f u

namespace KPSectionFinitePair

private theorem coefficient_eq (a : rootsOfUnity n K) :
    ((ε)).val ((e) a) = C.ε.val a := by
  simp only [kpFinitePlaceCoefficientCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

private theorem compactCoordinate (hv : w ∈ kpNumberFieldTamePlaces (K := K) n)
    (z : ((τ)).Extension) (hz : z.right ∈ I)
    (hp : projection ((σ)) ((j) z) ∈ (C.tameSplit v hv).base) :
    (j) z * ((C.tameSplit v hv).lift ⟨_,hp⟩)⁻¹ = inl ((σ)) ((e) z.left) := by
  let D := C.tameSplit v hv
  let T := (j)
  have hproj : projection ((σ)) (T z) = z.right :=
    WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v z
  let k : D.base := ⟨_, hp⟩
  have hs : sectionMap ((τ)) z.right ∈ C.datum.liftedLevel w := by
    rw [C.datum.mem_liftedLevel_iff, adelicTameLinearLevel, ite_eq_left hv]
    exact ⟨rfl,hz⟩
  have hlev : T (sectionMap ((τ)) z.right) ∈ D.lift.range := by
    apply (C.traceLocalEquiv_level v hv _).mp
    change T.symm (T _) ∈ _
    rwa [T.symm_apply_apply]
  obtain ⟨b, hb'⟩ := hlev
  have hbk : b = k := Subtype.ext (by
    rw [← D.projects, hb']
    exact (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v _).trans hproj.symm)
  subst b
  rw [hb', ← map_inv, ← map_mul]
  have hh : z * (sectionMap ((τ)) z.right)⁻¹ = inl ((τ)) z.left :=
    eq_mul_inv_iff_mul_eq.mpr (inl_mul_sectionMap _ z) |>.symm
  rw [hh]
  exact map_inl C v _

/-- Pulling the compact covered unit back to the adelic local factor gives the tail unit. -/
theorem covered_unit_eq (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpTraceTailUnit C.datum C.ε.val w ∘ ((j)).symm =
      kpCoveredIntegralUnitFunction ((σ)) (C.tameSplit v hv) ((ε)).val := by
  let D := C.tameSplit v hv
  let T := (j)
  have hb : D.base.toSubgroup = I := by
    rw [kpNumberFieldIntegralRings_finite_eq v]
    exact (C.tameSplit_normalized v hv).1
  funext x
  obtain ⟨z, rfl⟩ := T.surjective x
  have hproj : projection ((σ)) (T z) = z.right :=
    WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v z
  change kpTraceTailUnit C.datum C.ε.val w (T.symm (T z)) =
    kpCoveredIntegralUnitFunction ((σ)) D ((ε)).val (T z)
  rw [T.symm_apply_apply, kpCoveredIntegralUnitFunction]
  by_cases hz : z.right ∈ I
  · have hp : projection ((σ)) (T z) ∈ D.base := by
      change projection ((σ)) (T z) ∈ D.base.toSubgroup
      rwa [hb, hproj]
    let k : D.base := ⟨_, hp⟩
    have he := compactCoordinate C v hv z hz hp
    rw [dite_eq_left hp, kpTraceTailUnit, ite_eq_left hz]
    change _ = (((((ε)).val (T z * (D.lift k)⁻¹).left)⁻¹ : ℂˣ) : ℂ)
    rw [he, ← coefficient_eq C v z.left]
    rfl
  · have hp : projection ((σ)) (T z) ∉ D.base := by
      change projection ((σ)) (T z) ∉ D.base.toSubgroup
      rwa [hb, hproj]
    rw [dite_eq_right hp, kpTraceTailUnit, ite_eq_right hz]

private theorem unit_match (hu : C.kpTraceTameUnitTransfer)
    (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpTraceFiniteMatch C v (kpTraceLinearTailUnit w) (kpTraceTailUnit C.datum C.ε.val w) := by
  have hσ (a b : Fin (r+1) → ((F))ˣ) : (σ) (diagonalUnits a, diagonalUnits b) =
      torusPairing ((H)) c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  have hlin : kpTraceLinearTailUnit (r := r+1) w = kpIntegralUnitFunction («F» := F) := by
    funext x
    change (if x ∈ I then (1 : ℂ) else 0) = _
    rw [kpNumberFieldIntegralRings_finite_eq v]
    rfl
  intro x hx
  rw [covered_unit_eq C v hv, hlin]
  exact kpCompactUnitTransfer (r := r) (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    ((H)) c (C.hc w) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    hσ (C.tameSplit v hv) (C.tameSplit_normalized v hv) ((ε)) (hu v hv) x hx

/-- The compact integral units are a finite pair in every positive rank. -/
theorem unit (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) : KPSectionFinitePair C v f₁ u₁ := by
  let := C.topology
  obtain ⟨hl,hk⟩ := kpTraceLinearTailUnit_test (r := r+1) v
  obtain ⟨hu,hs⟩ := C.tameUnit_test v hv
  refine ⟨⟨hl.continuous, hk, hu.continuous, hs, kpTraceTailUnit_genuine _ _ _⟩, hl, hu, ?_,
    unit_match C v (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) hv⟩
  intro a ha g
  have hm : (scalar a : G) ∈ I := by
    rw [kpNumberFieldIntegralRings_finite_eq v]
    change (scalar a : G) ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
    rw [← diagonalUnits_const_eq_scalar, diagonalUnits_mem_integralSubgroup_iff]
    intro i
    exact mem_unitGroup_of_pow_mem (NeZero.ne n) (by rw [ha]; exact Subgroup.one_mem _)
  simp only [kpTraceLinearTailUnit, (I).mul_mem_cancel_left hm]

/-- The linear unit detects every integral matrix. -/
theorem unit_detects {x : G} (hx : x ∈ I) : KPSectionDetectsAt x f₁ := by
  apply kpSectionDetectsAt_of_constant
  · simp [kpTraceLinearTailUnit, hx]
  intro g hg
  rw [kpTraceLinearTailUnit, kpTraceLinearTailUnit, ite_eq_left hx]
  exact ite_eq_left (by_contra fun h => hg (ite_eq_right h))

end KPSectionFinitePair
end Langlands.KazhdanPatterson
