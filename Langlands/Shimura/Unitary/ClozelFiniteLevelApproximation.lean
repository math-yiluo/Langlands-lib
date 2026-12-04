import Langlands.Shimura.Unitary.ClozelFiniteLevelContinuousExtension
import Langlands.Analysis.Local.ContinuousCompactRightAverage
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! # Finite-level approximation of continuous functions on Clozel's intermediate group -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Set Topology MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Analysis

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) [Module.Finite ℚ A]
  (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)

set_option quotPrecheck false

local notation "G" => D.rationalGroupScheme
local notation "J" => D.clozelIntermediateAdelicSubgroup
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G

private theorem exists_small_finite_level (V : Set J) (hV : V ∈ 𝓝 (1 : J)) :
    ∃ L : OpenSubgroup Gf, IsCompact (L : Set Gf) ∧
      ∀ j : J, (j : Gₐ) ∈ L.toSubgroup.map (ofFinite ℚ G).toMonoidHom → j ∈ V := by
  obtain ⟨W, hWV, hWo, h1⟩ := mem_nhds_iff.mp hV
  obtain ⟨U, hUo, hUW⟩ := isOpen_induced_iff.mp hWo
  have hU1 : (1 : Gₐ) ∈ U := by
    change (1 : J) ∈ (Subtype.val : J → Gₐ) ⁻¹' U
    rwa [hUW]
  have hU : (ofFinite ℚ G) ⁻¹' U ∈ 𝓝 (1 : Gf) := by
    apply (hUo.preimage (ofFinite ℚ G).continuous).mem_nhds
    change (ofFinite ℚ G) (1 : Gf) ∈ U
    rwa [map_one]
  have hb := (finiteAdelicGroupCompactOpenBasis ℚ G).2
  obtain ⟨L, hLc, hL⟩ := hb.mem_iff.mp hU
  refine ⟨L, hLc, fun j hj => hWV ?_⟩
  rw [← hUW]
  obtain ⟨k, hk, hkj⟩ := hj
  change (j : Gₐ) ∈ U
  rw [← hkj]
  exact hL hk

private theorem isCompact_finiteFactorIntersection (L : OpenSubgroup Gf) (hL : IsCompact (L : Set Gf)) :
    IsCompact (((L.toSubgroup.map (ofFinite ℚ G).toMonoidHom).comap (J).subtype : Subgroup J) :
      Set J) := by
  let K := L.toSubgroup.map (ofFinite ℚ G).toMonoidHom
  have hK : IsCompact (K : Set Gₐ) := hL.image (ofFinite ℚ G).continuous
  have hEq : Subtype.val '' (K.comap (J).subtype : Set J) = (K : Set Gₐ) ∩ (J : Set Gₐ) := by
    ext g
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.property⟩
    · intro hg
      exact ⟨⟨g, hg.2⟩, hg.1, rfl⟩
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [hEq]
  exact hK.inter_right D.isClosed_clozelIntermediateAdelicSubgroup

include C hpos in
/-- Averaging on the intersection with a sufficiently small finite level gives
a continuous extension to the full group, with arbitrarily small error on a
given compact subset of the intermediate group. All its left scalar covariance
relations under intermediate elements persist. -/
theorem exists_clozelContinuousFiniteLevelApproximation
    (f : C(J, ℂ)) (Q : Set J) (hQ : IsCompact Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : OpenSubgroup Gf) (_ : IsCompact (L : Set Gf)) (F₀ : C(Gₐ, ℂ)),
      (∀ y : Gₐ, ∀ k : L, F₀ (y * ofFinite ℚ G k) = F₀ y) ∧
      (∀ x ∈ Q, ‖F₀ (x : Gₐ) - f x‖ ≤ ε) ∧
      ∀ (a : J) (c : ℂ), (∀ x : J, f (a * x) = c * f x) →
        ∀ y : Gₐ, F₀ ((a : Gₐ) * y) = c * F₀ y := by
  obtain ⟨V, hV, hbound⟩ := exists_identityNeighborhood_norm_rightTranslate_sub_lt f Q hQ ε hε
  obtain ⟨L, hLc, hLV⟩ := D.exists_small_finite_level V hV
  let K := L.toSubgroup.map (ofFinite ℚ G).toMonoidHom
  let N := K.comap (J).subtype
  have hN : IsCompact (N : Set J) := D.isCompact_finiteFactorIntersection L hLc
  letI : CompactSpace N := isCompact_iff_compactSpace.mp hN
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  let favg := continuousCompactRightAverage f N
  have hfavg (j t : J) (ht : (t : Gₐ) ∈ K) : favg (j * t) = favg j :=
    continuousCompactRightAverage_right f N j (⟨t, ht⟩ : N)
  let F₀ := D.clozelContinuousExtensionAtFiniteLevel C hpos L.toSubgroup L.isOpen hLc favg hfavg
  refine ⟨L, hLc, F₀, ?_, ?_, ?_⟩
  · intro y k
    exact D.clozelContinuousExtensionAtFiniteLevel_right C hpos L.toSubgroup L.isOpen hLc favg
      hfavg y ⟨k.val, k.property⟩
  · intro x hx
    change ‖D.clozelContinuousExtensionAtFiniteLevel C hpos L.toSubgroup L.isOpen hLc favg hfavg x -
      f x‖ ≤ ε
    rw [D.clozelContinuousExtensionAtFiniteLevel_restrict]
    exact norm_continuousCompactRightAverage_sub_le f N
      (fun x hx y hy => (hbound x hx y hy).le) hLV x hx
  · intro a c h y
    exact D.clozelContinuousExtensionAtFiniteLevel_left C hpos L.toSubgroup L.isOpen hLc favg
      hfavg a c (fun x => continuousCompactRightAverage_left f N x a c h) y

end Langlands.Shimura.CentralSimpleUnitaryData
