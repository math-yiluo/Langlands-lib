import Langlands.Global.AdelicLeviRegularizedPairingCentreAdjointStatement
import Langlands.Global.AdelicLeviRegularizedCentreAdjunction
import Langlands.Global.AdelicLeviRegularizedCentreZeroSize
import Langlands.Global.AdelicIntertwiningModerateGrowthProof
import Langlands.GroupScheme.HomogeneousQuotientDimension

/-! # Adjointness of the Levi centre for the regularized Levi integral -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurTruncation ArthurParabolicSpaces

private theorem hasLeviCentreLeftAction_of_standard_formula {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    (S : Set (characterLattice T)) [IsAffine (Standard.leviScheme i ν S).X.left]
    {dM : ℕ} (hs : SmoothOfRelativeDimension dM (Standard.leviScheme i ν S).X.hom)
    (hc : AdelicDifferentialCommutator F (Standard.leviScheme i ν S) hs)
    (z : AdelicEnvelopingCenter F (Standard.leviScheme i ν S) hs)
    {φ φ' : AdelicGroupPoints F G → ℂ}
    (h : ∀ g : AdelicGroupPoints F G,
      ∃ hsm : (fun m => φ (map F _ G (Standard.parabolicHom i ν S)
        (map F _ _ (Standard.leviToParabolic i ν S) (ofInfinite F _ m)) * g)) ∈
          InfinitePlotSmoothFunctions F (Standard.leviScheme i ν S),
        φ' g = (plotSmoothEnvelopingAction F _ hs hc z.val ⟨_, hsm⟩).val 1) :
    HasLeviCentreLeftAction hs hc
      ((map F _ G (Standard.leviToParabolic i ν S ≫ Standard.parabolicHom i ν S)).toMonoidHom.comp
        (ofInfinite F _).toMonoidHom) z φ φ' := by
  let j := (map F _ G (Standard.leviToParabolic i ν S ≫ Standard.parabolicHom i ν S)).toMonoidHom.comp
    (ofInfinite F _).toMonoidHom
  have he (m : InfiniteAdelicGroupPoints F (Standard.leviScheme i ν S)) :
      j m = map F _ G (Standard.parabolicHom i ν S)
        (map F _ _ (Standard.leviToParabolic i ν S) (ofInfinite F _ m)) :=
    map_comp_apply_of_hom (p := Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) _
  change HasLeviCentreLeftAction hs hc j z φ φ'
  intro g
  simpa only [he, plotSmoothCenterAction, AlgHom.comp_apply, Subalgebra.val_apply] using h g

set_option maxHeartbeats 3000000 in
/-- The Hermitian adjoint on the Levi centre passes across the weighted
regularized Levi pairing at `ω = 0`, above one uniform truncation threshold, for automorphic
inputs with balanced split exponents `x + x̄' = 0` whose polynomial-orbit constant terms pass
the normalized relative edge test. -/
theorem leviRegularizedPairingCentreAdjoint : LeviRegularizedPairingCentreAdjointStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hmax hK hKstd hKpos N d rho hsmooth hClosed Kinf
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · let : Subsingleton (AdelicGroupPoints F G) := subsingleton_adelicGroupPoints_of_closed_zeroMatrix rho hClosed
    refine ⟨0, ?_⟩
    intro S μM _ n e β _ _ x x' _ Tp _ _ dM hsM hcM z lev φ ψ φ' ψ' _ _ _ _ J
      k k' b lam lam' f f' _ _ _ _ _ hz hz' v v' hv hv'
    have hz0 := hasLeviCentreLeftAction_of_standard_formula S.roots hsM hcM z (by simpa only [lev] using hz)
    have hz1 := hasLeviCentreLeftAction_of_standard_formula S.roots hsM hcM (adelicCenterAdjoint hsM z)
      (by simpa only [lev] using hz')
    exact eq_regularizedLeviCentre_of_subsingleton hG hi D hK hρ S.1 μM Tp e β x x' hsM hcM z hz0 hz1 hv hv'
  · choose c hc using fun S : ArthurTruncation.StandardIndex hG hi ν =>
      exists_regularizedLeviCentreAdjoint hG hi hν D hK hρ rho hsmooth S.1 (Finset.mem_powerset.mp S.2)
        hmax hClosed hN hKstd hKpos
    let empty : ArthurTruncation.StandardIndex hG hi ν := ⟨∅, Finset.empty_mem_powerset _⟩
    let c₀ := (Finset.univ : Finset (ArthurTruncation.StandardIndex hG hi ν)).sup'
      ⟨empty, Finset.mem_univ _⟩ c
    refine ⟨c₀, ?_⟩
    intro S μM hμM n e β hβc hβs x x' hxx' Tp hTp _ dM hsM hcM z lev φ ψ φ' ψ' hφ hψ hφx hψx J
      k k' b lam lam' f f' hf hf' hdec hdec' hedge hz hz' v v' hv hv'
    have hS : S.1 ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
    have hReg (α : characterLattice T) (ha : α ∈ simpleRelativeRoots i ν) : c S < eval T α Tp :=
      (Finset.le_sup' c (Finset.mem_univ S)).trans_lt (hTp α ha)
    have hCovφ : HasLeviSplitCovariance (i := i) (ν := ν) (S.1 : Set (characterLattice T)) φ x := by
      simpa only [HasLeviSplitCovariance, map_comp_apply_of_hom, lev] using hφx
    have hCovψ : HasLeviSplitCovariance (i := i) (ν := ν) (S.1 : Set (characterLattice T)) ψ x' := by
      simpa only [HasLeviSplitCovariance, map_comp_apply_of_hom, lev] using hψx
    have hz0 := hasLeviCentreLeftAction_of_standard_formula S.roots hsM hcM z (by simpa only [lev] using hz)
    have hz1 := hasLeviCentreLeftAction_of_standard_formula S.roots hsM hcM (adelicCenterAdjoint hsM z)
      (by simpa only [lev] using hz')
    let M := fam.M J
    let hs := fam.leviSmooth J
    let hcalc := adelicDifferentialCommutator_of_smooth F M hs
    let jₐ := map F M G (fam.l J ≫ fam.p J)
    let jI := jₐ.toMonoidHom.comp (ofInfinite F M).toMonoidHom
    let : IsAffineHom M.X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
    let : IsAffine M.X.left := fam.affineM J
    have hTransport (S₀ : Set (characterLattice T)) (hEq : S₀ = J.val)
        [IsAffine (Standard.leviScheme i ν S₀).X.left] {d₀ : ℕ}
        (hs₀ : SmoothOfRelativeDimension d₀ (Standard.leviScheme i ν S₀).X.hom)
        (hc₀ : AdelicDifferentialCommutator F (Standard.leviScheme i ν S₀) hs₀)
        (u : AdelicEnvelopingCenter F (Standard.leviScheme i ν S₀) hs₀)
        (hact : HasLeviCentreLeftAction hs₀ hc₀
          ((map F _ G (Standard.leviToParabolic i ν S₀ ≫ Standard.parabolicHom i ν S₀)).toMonoidHom.comp
            (ofInfinite F _).toMonoidHom) u φ φ')
        (hact' : HasLeviCentreLeftAction hs₀ hc₀
          ((map F _ G (Standard.leviToParabolic i ν S₀ ≫ Standard.parabolicHom i ν S₀)).toMonoidHom.comp
            (ofInfinite F _).toMonoidHom) (adelicCenterAdjoint hs₀ u) ψ ψ') :
        ∃ a : AdelicEnvelopingCenter F M hs,
          HasLeviCentreLeftAction hs hcalc jI a φ φ' ∧
          HasLeviCentreLeftAction hs hcalc jI (adelicCenterAdjoint hs a) ψ ψ' := by
      subst S₀
      have hd := (GroupScheme.Lie.dimension_eq_of_smoothOfRelativeDimension M hs₀).symm.trans
        (GroupScheme.Lie.dimension_eq_of_smoothOfRelativeDimension M hs)
      subst d₀
      exact ⟨u, hact, hact'⟩
    have hJs : S.roots = J.val := (finsetIndex_val_eq hG hi hν hS).symm
    obtain ⟨a, ha, ha'⟩ := hTransport S.roots hJs hsM hcM z hz0 hz1
    have hle (R : S.1.powerset) : fam.finsetIndex R.val ≤ J := lowerLeviFinsetIndex_le hG hi hν R
    let qi (R : S.1.powerset) := fam.finsetIndex R.val
    have hRoots (R : S.1.powerset) : (qi R).val = (R.val : Set (characterLattice T)) :=
      finsetIndex_val_eq hG hi hν ((Finset.mem_powerset.mp R.property).trans hS)
    have hEdge (R : S.1.powerset) : HasRegularRelativePairLabels hG hi hν D (SQ := S.1)
        (lam (qi R)) (lam' (qi R)) := by
      intro j j' α hα hn H hr hzero hupper
      exact hedge (qi R) (hle R) j j' α hα (by simpa only [hRoots R, Finset.mem_coe] using hn) H
        (fun β hβ => hr β (by simpa only [hRoots R, Finset.mem_coe] using hβ)) hzero
        (by simpa only [hRoots R, Finset.mem_coe] using hupper)
    exact hc S Tp hReg μM hμM e β hβc hβs x x' hxx' hφ hψ hCovφ hCovψ a ha ha'
      (fun R => k (qi R)) (fun R => k' (qi R)) b (fun R => lam (qi R)) (fun R => lam' (qi R))
      (fun R => f (qi R)) (fun R => f' (qi R))
      (fun R => hf (qi R) (hle R)) (fun R => hf' (qi R) (hle R))
      (fun R => hdec (qi R) (hle R)) (fun R => hdec' (qi R) (hle R)) hEdge v v' hv hv'

end Langlands.Global
