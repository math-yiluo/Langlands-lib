import Langlands.Shimura.Unitary.ClozelFixedLevelRestrictionMap
import Langlands.Global.AdelicGroupProductNaturality

/-! # Equivariance of bounded unitary restriction between finite levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))

set_option quotPrecheck false
set_option maxHeartbeats 650000

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "T" => Gm (Spec R)
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Sₐ" => AdelicGroupPoints ℚ (T).toGrp
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Γ" => canonicalRationalSubgroup ℚ G
local notation "Δ" => canonicalRationalSubgroup ℚ U
local notation "X" => CanonicalQuotient ℚ G
local notation "Y" => CanonicalQuotient ℚ U
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)

variable (hG : IsConnectedReductive D.rationalGroupScheme) (ψ : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp →ₜ* ℂˣ)
  (L L' : Subgroup (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme))

local notation "π" => canonicalL2RightAction ℚ G centralSplitTorusCharacter.{0} hG
local notation "R₂" => canonicalL2BoundedRightAction hG
local notation "K" => L.map (ofFinite ℚ G).toMonoidHom
local notation "K'" => L'.map (ofFinite ℚ G).toMonoidHom

private theorem mem_fixedScalarL2_translate (g : Gₐ)
    (hg : ∀ k : K', g⁻¹ * (k : Gₐ) * g ∈ K) (v : D.ClozelFixedScalarL2 hG ψ L) :
    R₂ g v.val ∈ D.ClozelFixedScalarL2 hG ψ L' := by
  obtain ⟨hv, hvχ⟩ := (D.mem_clozelFixedScalarL2 hG ψ L v.val).mp v.property
  refine (D.mem_clozelFixedScalarL2 hG ψ L' _).mpr ⟨?_, D.clozelScalarL2_invariant hG ψ g hvχ⟩
  intro k
  change π (k : Gₐ) (π g v.val) = π g v.val
  let k₀ : K := ⟨g⁻¹ * (k : Gₐ) * g, hg k⟩
  have h : (k : Gₐ) * g = g * (k₀ : Gₐ) := by
    change (k : Gₐ) * g = g * (g⁻¹ * (k : Gₐ) * g)
    simp [mul_assoc]
  rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, hv]

/-- Right translation between scalar-character spaces at levels related by conjugation. -/
def clozelFixedScalarRightTranslate (g : Gₐ)
    (hg : ∀ k : K', g⁻¹ * (k : Gₐ) * g ∈ K) :
    D.ClozelFixedScalarL2 hG ψ L →L[ℂ] D.ClozelFixedScalarL2 hG ψ L' :=
  ((R₂ g).comp (D.ClozelFixedScalarL2 hG ψ L).subtypeL).codRestrict _
    (D.mem_fixedScalarL2_translate hG ψ L L' g hg)

theorem clozelFixedScalarRightTranslate_val (g : Gₐ)
    (hg : ∀ k : K', g⁻¹ * (k : Gₐ) * g ∈ K) (v : D.ClozelFixedScalarL2 hG ψ L) :
    (D.clozelFixedScalarRightTranslate hG ψ L L' g hg v).val = π g v.val :=
  rfl

variable (hU : IsConnectedReductive D.rationalUnitaryGroupScheme) (hD : D.IsDivision) [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] [CompactSpace (CanonicalQuotient ℚ D.rationalUnitaryGroupScheme)]

local notation "R₀" => canonicalContinuousRightAction («G» := G)
local notation "Rᵤ" => canonicalL2BoundedRightAction hU

/-- Bounded restriction commutes with unitary right translation, using any two compact
levels with the required conjugation inclusion. -/
theorem clozelFixedScalarRestriction_rightTranslate
    (hL : IsCompact (L : Set Gf))
    (res : D.ClozelFixedScalarL2 hG ψ L →L[ℂ] H₀)
    (res' : D.ClozelFixedScalarL2 hG ψ L' →L[ℂ] H₀)
    (hr : ∀ f, res (D.clozelFixedScalarToL2 hG ψ L f) =
      D.clozelFixedScalarContinuousRestriction ψ L hU hD f)
    (hr' : ∀ f, res' (D.clozelFixedScalarToL2 hG ψ L' f) =
      D.clozelFixedScalarContinuousRestriction ψ L' hU hD f)
    (u : Uₐ) (hu : ∀ k : K', (unitary u)⁻¹ * (k : Gₐ) * unitary u ∈ K)
    (v : D.ClozelFixedScalarL2 hG ψ L) :
    res' (D.clozelFixedScalarRightTranslate hG ψ L L' (unitary u) hu v) = Rᵤ u (res v) := by
  let a := D.clozelFixedScalarRightTranslate hG ψ L L' (unitary u) hu
  let B := canonicalContinuousToL2 hG
  let j := D.clozelFixedScalarToL2 hG ψ L
  let j' := D.clozelFixedScalarToL2 hG ψ L'
  let m : C(Y, X) :=
    ⟨D.clozelUnitaryQuotientMap hD, D.continuous_clozelUnitaryQuotientMap hD⟩
  have hd := D.denseRange_clozelFixedScalarToL2 hG ψ L hL
  refine hd.induction_on v (isClosed_eq (res'.continuous.comp a.continuous)
    ((Rᵤ u).continuous.comp res.continuous)) (fun f => ?_)
  have hmem : B (R₀ (unitary u) f.val) ∈ D.ClozelFixedScalarL2 hG ψ L' := by
    rw [canonicalContinuousToL2_intertwines]
    exact (a (j f)).property
  let f' : D.ClozelFixedScalarContinuous ψ L' := ⟨_,
    (D.canonicalContinuousToL2_mem_clozelFixedScalarL2_iff hG ψ L' _).mp hmem⟩
  have ha : a (j f) = j' f' := by
    apply Subtype.ext
    change R₂ (unitary u) (B f.val) = B (R₀ (unitary u) f.val)
    exact (canonicalContinuousToL2_intertwines hG _ _).symm
  change res' (a (j f)) = Rᵤ u (res (j f))
  rw [ha, hr, hr']
  change canonicalContinuousToL2 hU (f'.val.comp m) =
    Rᵤ u (canonicalContinuousToL2 hU (f.val.comp m))
  rw [← canonicalContinuousToL2_intertwines]
  congr 1
  exact ContinuousMap.ext fun q => (congrArg f.val (D.clozelUnitaryQuotientMap_rightTranslate hD u q)).symm

/-- The two bounded restrictions give the same value on a vector belonging to nested levels. -/
theorem clozelFixedScalarRestriction_agree
    (hL : IsCompact (L : Set Gf)) (hle : L' ≤ L)
    (res : D.ClozelFixedScalarL2 hG ψ L →L[ℂ] H₀)
    (res' : D.ClozelFixedScalarL2 hG ψ L' →L[ℂ] H₀)
    (hr : ∀ f, res (D.clozelFixedScalarToL2 hG ψ L f) =
      D.clozelFixedScalarContinuousRestriction ψ L hU hD f)
    (hr' : ∀ f, res' (D.clozelFixedScalarToL2 hG ψ L' f) =
      D.clozelFixedScalarContinuousRestriction ψ L' hU hD f)
    (v : D.ClozelFixedScalarL2 hG ψ L) (v' : D.ClozelFixedScalarL2 hG ψ L')
    (hv : v'.val = v.val) :
    res' v' = res v := by
  have hone : ∀ k : K', (unitary (1 : Uₐ))⁻¹ * (k : Gₐ) * unitary (1 : Uₐ) ∈ K := by
    intro k
    simpa only [map_one, inv_one, one_mul, mul_one] using
      (Subgroup.map_mono hle k.property : k.val ∈ K)
  have hv' : D.clozelFixedScalarRightTranslate hG ψ L L' (unitary 1) hone v = v' := by
    apply Subtype.ext
    rw [D.clozelFixedScalarRightTranslate_val, map_one, map_one, Module.End.one_apply, hv]
  have h := D.clozelFixedScalarRestriction_rightTranslate hG ψ L L' hU hD
    hL res res' hr hr' 1 hone v
  rw [hv'] at h
  simpa only [map_one, ContinuousLinearMap.one_apply] using h

/-- The included infinite unitary points preserve every finite level, so the preceding
equivariance applies with the same level on both sides. -/
theorem clozelUnitaryOfInfinite_conjugation_mem_level
    (u : InfiniteAdelicGroupPoints ℚ U) (k : K) :
    (unitary (ofInfinite ℚ U u))⁻¹ * (k : Gₐ) * unitary (ofInfinite ℚ U u) ∈ K := by
  obtain ⟨k, l, hl, rfl⟩ := k
  rw [AdelicGroupPoints.map_ofInfinite]
  change _ * ((ofFinite ℚ G) l) * _ ∈ K
  rw [mul_assoc, ← (factors_commute ℚ G _ l).eq, inv_mul_cancel_left]
  exact ⟨l, hl, rfl⟩

end Langlands.Shimura.CentralSimpleUnitaryData
