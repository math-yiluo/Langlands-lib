import Langlands.Covering.CentralCoverBoundaryModelConstruction
import Langlands.Global.AdelicLocalFinitenessProof

/-! # Local finiteness of the covering equations -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSiegelFactors
open RepresentationGrowth

set_option maxHeartbeats 1500000 in
/-- Local finiteness of the covering convolution and translation equations at each
compact finite level, uniformly for sufficiently large growth exponents. -/
theorem coverLocalFiniteness : CoverLocalFinitenessStatement.{u,v} := by
  intro F _ _ G T _ _ _ iT ν hG hT hν E _ _ _ π σ hπ hσ
    Ua hUa uMap huMap t r z D N d rho hN hrho hsmooth hcalc n W X hX L hL hLc s₀
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG iT hT ν hν
  have : ∀ α : simpleRelativeRoots 𝓕.i 𝓕.ν, IsAffine (Ua α).X.left := hUa
  have : ∀ α : simpleRelativeRoots 𝓕.i 𝓕.ν, IsClosedImmersion (uMap α).hom.hom.left := huMap
  have : Finite (simpleRelativeRoots 𝓕.i 𝓕.ν) := 𝓕.finite_simpleRoots.to_subtype
  have : Fintype (simpleRelativeRoots 𝓕.i 𝓕.ν) := Fintype.ofFinite _
  have : IsClosedImmersion (Standard.parabolicHom iT ν ∅).hom.hom.left :=
    Standard.isClosedSubgroup_parabolicHom iT ν ∅
  have : IsAffine (Standard.parabolicScheme iT ν ∅).X.left :=
    isAffine_of_isAffineHom (Standard.parabolicHom iT ν ∅).hom.hom.left
  let J₀ : StandardIndex F G 𝓕.i 𝓕.ν := ⟨∅, empty_subset _⟩
  let rP : ParabolicRootPresentation (𝓕.p J₀) (𝓕.l J₀) (𝓕.a J₀) :=
    ⟨⟨𝓕.T, 𝓕.i, 𝓕.ν, J₀.val, 𝓕.f J₀⟩, 𝓕.isCompatible J₀⟩
  have hfree := @ParabolicRootPresentation.rationalCharacters_free_finite _ _ _ _ _ _ _ _ _ _ rP
    hG (𝓕.affineP J₀)
  have : Module.Free ℤ (rationalCharacters (Standard.parabolicScheme 𝓕.i 𝓕.ν ∅)) := hfree.1
  have : Module.Finite ℤ (rationalCharacters (Standard.parabolicScheme 𝓕.i 𝓕.ν ∅)) := hfree.2
  obtain ⟨T₀, rT, hS⟩ := exists_siegelAlgebraicSetup_of_generic F iT ν hG hT hν
  obtain ⟨K, hKpar, -⟩ := adelicCompatibleIwasawaCompactStatement_of_local
    InfinitePlaceGroupPoints.leviCompatibleIwasawaStatement
    FinitePlaceGroupPoints.parabolicIwasawaStatement IntegralIwasawaFamily.existenceStatement
    F G hG T iT ν T₀ rT hS
  obtain ⟨C, t₀, hCK, hcover⟩ := exists_isSiegelCover_of_chamber centralSplitCompactQuotient
    adelicSiegelChamberReduction F G hG T iT ν T₀ rT hS K hKpar
  subst hCK
  have hK : IsIwasawaCompact (Standard.parabolicHom iT ν ∅) C.compactSubgroup :=
    hKpar.isIwasawaCompact
  have hdata := D.groupData
  obtain ⟨dT, e, hd, hRoot, hCen, hstep, hez⟩ :=
    adelicLocalFinitenessChamberCoordinates F iT ν hG hT hν uMap t z hdata
  obtain ⟨Lsec, hLsec, hLroot⟩ := exists_rootTrivialSection iT (simpleRelativeRoots iT ν) z
    (fun k β hβ => hdata.2.2.2.2.2.2.1 k ⟨β, hβ⟩)
    hdata.2.2.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2.2
  obtain ⟨Ω, M, r', hΩ, hM, hr', hrep⟩ := exists_siegelRepresentatives rho hN hrho hG hS C t₀
    hcover hK Lsec hLsec hLroot (𝓕.commute_of_rootTrivial positiveTorusSplitComponent)
  let step : simpleRelativeRoots iT ν → ℝ := fun α => localFinitenessRootStep iT ν t α
  let θ : simpleRelativeRoots iT ν → ℝ := fun α => Real.log ((t₀ : NNReal) : ℝ) / step α
  have hY (x : AdelicGroupPoints F G) : ∃ q : rationalSubgroup F G,
      finite F G (q.val * x) ∈ Ω ∧ (∀ α, θ α ≤ (e (hK.height (q.val * x))).1 α) ∧
      adelicHeight F G rho (q.val * x) ≤ M * adelicHeight F G rho x ^ r' := by
    obtain ⟨q, hqΩ, hqht, h, hqH, hqθ⟩ := hrep x
    refine ⟨⟨rational F G q, ⟨q, rfl⟩⟩, hqΩ, fun α => ?_, hqht⟩
    rw [hqH, ← hd h, hRoot h α]
    exact div_le_div_of_nonneg_right (hqθ α.val α.property) (hstep α).1.le
  have hlifts : Nonempty (CoverStandardRadicalLifts 𝓕 π σ) :=
    nonempty_coverStandardRadicalLifts 𝓕 hπ hσ
  obtain ⟨i₀, hi₀, B, hB, hBinner, hBcomplete, Cbound, hCbound, hCinner, hCcomplete, ⟨model⟩⟩ :=
    CoverStandardRadicalLifts.exists_boundaryModel (𝓕 := 𝓕) hπ hK e D hsmooth rho hcalc hN hrho X
      L rT dT step hlifts hσ hX hL hLc hS hd (fun α => (hstep α).1) hRoot
      (fun h hh => (hCen h).mp hh) (fun α => (hstep α).2) hez θ Ω hΩ M r' hM hr' hY s₀
  let := hB
  let := hBinner
  let := hBcomplete
  let := hCbound
  let := hCinner
  let := hCcomplete
  obtain ⟨U, hU, hs, hfinite⟩ :=
    X.finiteType_on_of_boundaryModel hπ D rho hN hrho hsmooth hcalc L hX hi₀ model
  exact ⟨U, hU, hs, model.R₀, hfinite⟩

end Langlands.Covering.CentralCover
