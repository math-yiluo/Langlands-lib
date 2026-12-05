import Langlands.Shimura.Unitary.ClozelFiniteScalarRestriction

/-! # Archimedean derivatives and projected unitary restriction -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre AdelicGroupPoints
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)
local notation "ι" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion

variable (hG : IsConnectedReductive D.rationalGroupScheme)
  (ψ : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp →ₜ* ℂˣ)
  (hU : IsConnectedReductive D.rationalUnitaryGroupScheme) (hD : D.IsDivision)
  [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]
  [CompactSpace (CanonicalQuotient ℚ D.rationalUnitaryGroupScheme)] [Module.Finite ℚ A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  (hpos : 3 ≤ r + 1 ∨ ∃ i, i ≠ C.distinguished) (hψ : ∀ s, ‖(ψ s : ℂ)‖ = 1)
  (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter hU)) (hT₀ : IsClosedIrreducible T₀)

local notation "π" => canonicalL2RightAction ℚ G centralSplitTorusCharacter hG
local notation "πU" => canonicalL2RightAction ℚ U centralSplitTorusCharacter hU
local notation "P" => D.clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀

/-- At a compact open finite level, restriction followed by orthogonal projection
to the unitary summand is a continuous linear map. -/
def clozelFixedProjectedScalarRestriction (L : CompactOpenLevel Gf) :
    D.ClozelFixedScalarL2 hG ψ L.subgroup →L[ℂ] H₀ :=
  letI : CompleteSpace T₀.toSubmodule := hT₀.2.1.completeSpace_coe
  T₀.toSubmodule.starProjection.comp
    (D.exists_clozelFixedScalarRestriction hG ψ L.subgroup hU hD C hpos
      L.openSubgroup.isOpen L.isCompact hψ).choose

theorem clozelProjectedFiniteScalarRestriction_eq_at_level (L : CompactOpenLevel Gf)
    (w : D.ClozelFixedScalarL2 hG ψ L.subgroup)
    (hw : w.val ∈ D.ClozelFiniteScalarL2 hG ψ) :
    P ⟨w.val, hw⟩ = D.clozelFixedProjectedScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀ L w := by
  let : CompleteSpace T₀.toSubmodule := hT₀.2.1.completeSpace_coe
  let h := D.exists_clozelFixedScalarRestriction hG ψ L.subgroup hU hD C hpos
    L.openSubgroup.isOpen L.isCompact hψ
  exact congrArg T₀.toSubmodule.starProjection
    (D.clozelFiniteScalarRestriction_eq_at_level hG ψ hU hD C hpos hψ L h.choose h.choose_spec w)

private theorem hasDerivAt_submodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ X) {f : ℝ → M} {v : M}
    (hf : HasDerivAt (fun t => (f t : X)) (v : X) 0) : HasDerivAt f v 0 := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hf
  refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_subtype_rng.mpr ?_)
  exact hs.congr fun t => by simp [slope, vsub_eq_sub]

set_option maxHeartbeats 1500000 in
/-- Along an infinite adelic unitary curve the projected restriction transports
an ambient Hilbert-space derivative between finite-smooth scalar-character vectors. -/
theorem hasDerivAt_clozelProjectedFiniteScalarRestriction
    (c : ℝ → InfiniteAdelicGroupPoints ℚ U)
    (w z : D.ClozelFiniteScalarL2 hG ψ)
    (hd : HasDerivAt (fun t => π (ι (ofInfinite ℚ U (c t))) w.val) z.val 0) :
    HasDerivAt (fun t => πU (ofInfinite ℚ U (c t)) (P w)) (P z) 0 := by
  obtain ⟨Lw, hw⟩ := w.property.2
  obtain ⟨Lz, hz⟩ := z.property.2
  have hb := (finiteAdelicGroupCompactOpenBasis ℚ G).2
  obtain ⟨L, hLc, hL⟩ := hb.mem_iff.mp (Filter.inter_mem Lw.mem_nhds_one Lz.mem_nhds_one)
  let lev : CompactOpenLevel Gf := ⟨L, hLc⟩
  let M := D.ClozelFixedScalarL2 hG ψ lev.subgroup
  let wL : M := ⟨w.val, (D.mem_clozelFixedScalarL2 hG ψ lev.subgroup w.val).mpr
    ⟨by
      rintro ⟨_, l, hl, rfl⟩
      exact hw ⟨l, (hL hl).1⟩, w.property.1⟩⟩
  let zL : M := ⟨z.val, (D.mem_clozelFixedScalarL2 hG ψ lev.subgroup z.val).mpr
    ⟨by
      rintro ⟨_, l, hl, rfl⟩
      exact hz ⟨l, (hL hl).2⟩, z.property.1⟩⟩
  let a (t : ℝ) := ι (ofInfinite ℚ U (c t))
  let levelImage := lev.subgroup.map (ofFinite ℚ G).toMonoidHom
  have hcomm (t : ℝ) (k : levelImage) : Commute (a t) (k : Gₐ) := by
    obtain ⟨l, hl, hk⟩ := k.property
    change (ofFinite ℚ G l) = (k : Gₐ) at hk
    rw [← hk]
    change (ι (ofInfinite ℚ U (c t))) * (ofFinite ℚ G l) =
      (ofFinite ℚ G l) * (ι (ofInfinite ℚ U (c t)))
    rw [AdelicGroupPoints.map_ofInfinite]
    simp only [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, one_mul, mul_one]
  let orbitAtLevel : ℝ → M := fun t =>
    D.clozelFixedScalarRightTranslate hG ψ lev.subgroup lev.subgroup (a t) (fun k => by
      rw [mul_assoc, ← (hcomm t k).eq, ← mul_assoc, inv_mul_cancel, one_mul]
      exact k.property) wL
  have hOrbit : HasDerivAt orbitAtLevel zL 0 := hasDerivAt_submodule M hd
  let Q := D.clozelFixedProjectedScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀ lev
  have hQ : HasDerivAt (Q ∘ orbitAtLevel) (Q zL) 0 :=
    (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hOrbit
  have hval (v : M) (hv : v.val ∈ D.ClozelFiniteScalarL2 hG ψ) :
      P ⟨v.val, hv⟩ = Q v :=
    D.clozelProjectedFiniteScalarRestriction_eq_at_level hG ψ hU hD C hpos hψ T₀ hT₀ lev v hv
  have he (t : ℝ) : πU (ofInfinite ℚ U (c t)) (P w) = Q (orbitAtLevel t) :=
    (D.clozelProjectedFiniteScalarRestriction_unitaryTranslate hG ψ hU hD C hpos hψ
      T₀ hT₀ (ofInfinite ℚ U (c t)) w).symm.trans (hval (orbitAtLevel t) _)
  rw [show (fun t => πU (ofInfinite ℚ U (c t)) (P w)) = Q ∘ orbitAtLevel from funext he,
    hval zL z.property]
  exact hQ

end Langlands.Shimura.CentralSimpleUnitaryData
