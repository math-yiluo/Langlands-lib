import Langlands.Global.AdelicEisensteinStandardizationProof
import Langlands.Global.AdelicEisensteinFamilyCompacts
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicIntertwiningElementaryChainStatement
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicSquareIntegrableCompactTwists
import Langlands.Global.AdelicSquareIntegrablePresentationTransport

/-! # Standardization of Eisenstein series with square-integrable inducing data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- Passage to a standard family and a good compact preserves square integrability
of the inducing forms of the finite comparison. -/
def SquareIntegrableEisensteinStandardizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    haveI : LocallyOfFiniteType P.X.hom :=
      IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
      ∃ (fam : StandardParabolicFamily F G) (I : StandardIndex F G fam.i fam.ν)
        (L : Subgroup (AdelicGroupPoints F G))
        (h₀ : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) L)
        (t : InfiniteAdelicGroupPoints F G) (e : fam.P I ≅ P)
        (m : ℕ) (v : Fin m → AdelicGroupPoints F G → ℂ)
        (ell : Fin m → ComplexCharacterParameter F P →ₗ[ℂ] ℂ),
        IsMaximalCompactSubgroup F G L ∧
        (∀ J : StandardIndex F G fam.i fam.ν,
          IsMaximalCompactSubgroup F (fam.M J)
            (L.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) ∧
        (∀ i, IsSquareIntegrableInducedForm L h₀.isCompact rho hsmooth hcalc
          (fam.p I) (fam.iU I) (fam.l I) (v i)) ∧
        ∃ (_ : Fintype (relativeWeylGroup fam.i))
          (_ : ∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left),
          (∀ (R : ℝ) (lam : ComplexCharacterParameter F P), r.IsRegularParameter hA hT R lam →
            (fam.rootPresentation I).IsRegularParameter
              (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 R (parameterRestrict e.hom lam)) ∧
          ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R lam →
            let hL := fam.isIwasawaCompact_of_minimal h₀ I
            (∀ i, Continuous (hL.eisensteinSeries (v i) (parameterRestrict e.hom lam))) ∧
            ∀ g : AdelicGroupPoints F G,
              hK.eisensteinSeries φ lam (g * ofInfinite F G t) =
                ∑ i, Complex.exp (ell i lam) * hL.eisensteinSeries (v i) (parameterRestrict e.hom lam) g

set_option maxHeartbeats 4500000 in
theorem squareIntegrableEisensteinStandardization : SquareIntegrableEisensteinStandardizationStatement := by
  classical
  intro F _ _ G P M U A _ _ _ _ _ _ p _ iU l a r hi instW hf hA hT hG hU K hK N d rho hsmooth
    hcalc φ hKmax hrho hφ
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG r.data.i r.isCompatible.maximalSplit
    r.data.ν r.isCompatible.generic
  let I : StandardIndex F G fam.i fam.ν := ⟨r.data.J, r.isCompatible.subset_simpleRoots⟩
  have hP := r.isCompatible.parabolic.isClosedSubgroup
  have hPI := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hPrange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p :=
    (fam.isCompatible I).parabolic_eq.trans r.isCompatible.parabolic_eq.symm
  let eP : fam.P I ≅ P := hPI.sourceIsoOfRangeEq hP hPrange
  have heP : eP.hom ≫ p = fam.p I := hPI.sourceIsoOfRangeEq_hom_comp hP hPrange
  have hM := r.isCompatible.levi.isClosedSubgroup.comp hP
  have hMI := (fam.isCompatible I).levi.isClosedSubgroup.comp hPI
  let : LocallyOfFiniteType P.X.hom := hP.locallyOfFiniteType
  have hMrange : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p) :=
    (fam.isCompatible I).levi_eq.trans r.isCompatible.levi_eq.symm
  let eM : fam.M I ≅ M := hMI.sourceIsoOfRangeEq hM hMrange
  have heM : eM.hom ≫ l ≫ p = fam.l I ≫ fam.p I := hMI.sourceIsoOfRangeEq_hom_comp hM hMrange
  let : Mono p.hom.hom.left := hP.mono
  have : Mono p.hom.hom := Over.mono_of_mono_left _
  let : Mono p := (Grp.forget _).mono_of_mono_map (f := p) ‹Mono p.hom.hom›
  have hLevi : fam.l I ≫ eP.hom = eM.hom ≫ l := by
    apply (cancel_mono p).mp
    rw [Category.assoc, heP, Category.assoc, heM]
  have hUrange : SubgroupFunctor.range (fam.iU I ≫ fam.p I) = SubgroupFunctor.range (iU ≫ p) :=
    (IsUnipotentRadical.range_comp_eq_of_iso eP heP hU.1 (fam.isUnipotentRadical I).1).symm
  let hKI := hK.of_range_eq hPrange.symm
  have hφI := squareIntegrablePresentationTransport p (fam.p I) iU (fam.iU I) l (fam.l I)
    eP eM heP.symm hLevi hUrange K hKI.isCompact rho hsmooth hcalc φ hφ
  let hBT := Geometry.Building.bruhatTitsAvailabilityReduction Geometry.Building.groupAxiomsExistence
  obtain ⟨L, hLmax, h₀, hLlevi⟩ := fam.exists_goodCompact hBT
  let hL := fam.isIwasawaCompact_of_minimal h₀ I
  obtain ⟨t, ht⟩ := InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy F G
    (K.comap (ofInfinite F G).toMonoidHom) (L.comap (ofInfinite F G).toMonoidHom) hG
    hKmax.isMaximalCompact_comap_ofInfinite hLmax.isMaximalCompact_comap_ofInfinite
  obtain ⟨m, v, ell, hv, htwist⟩ := fam.squareIntegrableCompactTwistComparison I K L hKI hL
    hKmax hLmax t ht rho hsmooth hcalc φ hφI
  let : Fintype (relativeWeylGroup fam.i) := instW
  let hF : ∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
    fun J => (fam.rootPresentation J).mono_groupHom_f
  let : ∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := hF
  let hAI := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hTI := fam.maximalSplit.isSplitSubtorus.1
  have hreg (R : ℝ) (lam : ComplexCharacterParameter F P) :
      r.IsRegularParameter hA hT R lam →
        (fam.rootPresentation I).IsRegularParameter hAI hTI R (parameterRestrict eP.hom lam) :=
    (@eisensteinRegularityParabolicTransport F _ _ G P M (fam.P I) (fam.M I) _ _ r.data.T A (fam.A I)
      r.data.i hi instW r.data.ν r.data.J r.data.f (fam.f I) hf (hF I) p l a (fam.p I) (fam.l I) (fam.a I)
      r.isCompatible (fam.isCompatible I) hA hAI hT hG eP.hom heP R lam).mpr
  let coeff (i : Fin m) := (ell i).comp (parameterRestrict eP.hom)
  refine ⟨fam, I, L, h₀, t, eP, m, v, coeff, hLmax, hLlevi, hv, instW, hF, hreg, ?_⟩
  have hconv (i : Fin m) := eisensteinAbsoluteConvergence F G (fam.P I) (fam.M I) (fam.U I)
    (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (fam.rootPresentation I) hAI hTI hG
    (fam.isUnipotentRadical I) L hL rho hsmooth hcalc (v i) hLmax hrho (hv i).1
  choose R hR using hconv
  let B : ℝ := ∑ i, max (R i) 0
  have hB (i : Fin m) : R i ≤ B :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (R j) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  obtain ⟨n, ⟨E⟩⟩ := exists_complexParameterEquiv hG (fam.isCompatible I).parabolic
  refine ⟨B, fun lam hlam => ?_⟩
  let lamI := parameterRestrict eP.hom lam
  have hR' (i : Fin m) : (fam.rootPresentation I).IsRegularParameter hAI hTI (R i) lamI :=
    fun α hα => (hB i).trans_lt (hreg B lam hlam α hα)
  have hbd (i : Fin m) (C : Set (AdelicGroupPoints F G)) (hC : IsCompact C) :
      ∃ b : ParabolicRationalCosets F (fam.p I) → ℝ, Summable b ∧
        ∀ c, ∀ g ∈ C, ‖hL.eisensteinTerm (v i) lamI g c‖ ≤ b c := by
    obtain ⟨b, hb, hdom⟩ := hR i C hC n E {E.symm lamI} isCompact_singleton (by
      rintro s rfl
      simpa only [E.apply_symm_apply] using hR' i)
    exact ⟨b, hb, fun c g hg => by
      simpa only [E.apply_symm_apply] using hdom c g hg (E.symm lamI) rfl⟩
  refine ⟨fun i => fam.continuous_eisensteinSeries_of_compactBound I hL (hv i).1.2.1.1 lamI (hbd i),
    fun g => ?_⟩
  let z := ofInfinite F G t
  change hK.eisensteinSeries φ lam (g * z) =
    ∑ i, Complex.exp (ell i lamI) * hL.eisensteinSeries (v i) lamI g
  rw [hK.eisensteinSeries_eq_of_range_eq hKI eP.hom heP hPrange.symm]
  have term (c : ParabolicRationalCosets F (fam.p I)) :
      hKI.eisensteinTerm φ lamI (g * z) c =
        ∑ i, Complex.exp (ell i lamI) * hL.eisensteinTerm (v i) lamI g c := by
    unfold IsIwasawaCompact.eisensteinTerm
    rw [← mul_assoc]
    exact htwist lamI _
  change (∑' c, hKI.eisensteinTerm φ lamI (g * z) c) =
    ∑ i, Complex.exp (ell i lamI) * ∑' c, hL.eisensteinTerm (v i) lamI g c
  rw [tsum_congr term]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · intro i _
    obtain ⟨b, hb, hi⟩ := hbd i {g} isCompact_singleton
    exact (hb.of_norm_bounded (fun c => hi c g rfl)).mul_left _

end Langlands.Global
