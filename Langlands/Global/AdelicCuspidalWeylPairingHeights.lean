import Langlands.Global.AdelicCuspidalWeylIndexedExpansion
import Langlands.Global.AdelicEisensteinTwistComparison
import Langlands.Global.AdelicLeviPairingExpansion

/-! # The height powers in the convergent cuspidal Weyl pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints RealTorusSpace Langlands.Group.RelativeWeylIndexing
  Langlands.Aubert.General.RationalPointFamily

universe u

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
  StandardParabolicFamily.closedU

section Height

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hI : IsIwasawaCompact (fam.p I) K) (hJ : IsIwasawaCompact (fam.p J) K)

/-- The non-normalized integral has a common target height power in each
norm-one Levi test. The remaining pairing uses the compact-picture
intertwining operator. -/
theorem StandardParabolicFamily.leviPairing_intertwiningIntegral_eq_heightPower_mul
    (c : fam.M J ⟶ fam.M I) (ret : fam.P J ⟶ fam.M J)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (φ : AdelicGroupPoints F G → ℂ) (lam : ComplexCharacterParameter F (fam.P I))
    (g : AdelicGroupPoints F G) (ψ : AdelicGroupPoints F (fam.M J) → ℂ) :
    fam.leviPairing J (hI.intertwiningIntegral (fam.iU I) (fam.iU J ≫ fam.p J) w φ lam) g ψ =
      hJ.heightPower (weylParameter (fam.l I) c ret lam) g *
        fam.leviPairing J (hI.intertwiningOperator hJ (fam.iU I) (fam.l I)
          (fam.iU J) c ret w φ lam) g ψ := by
  let ν := weylParameter (fam.l I) c ret lam
  let M := hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J) c ret w φ lam
  have heq : hI.intertwiningIntegral (fam.iU I) (fam.iU J ≫ fam.p J) w φ lam =
      hJ.parameterTwist M ν := by
    funext y
    exact (hI.parameterTwist_intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J)
      c ret w φ lam y).symm
  rw [heq, fam.leviPairing_parameterTwist J hJ]

end Height

/-- The convergent Weyl pairing of a cuspidal inducing section separates
the target height from each compact-picture intertwining term. -/
def EisensteinCuspidalWeylPairingHeightsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
    [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ J : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ →
        fam.IsCuspidalAlong I φ →
        ∀ J : StandardIndex F G fam.i fam.ν,
          ∃ (k : ℕ) (n : Fin k → normalizerPoints fam.i)
            (c : Fin k → (fam.M J ⟶ fam.M I)) (ret : Fin k → (fam.P J ⟶ fam.M J)),
            (∃ e : Fin k ≃ fam.LeviMatchingWeylIndex I J,
              ∀ t, (e t).val = (QuotientGroup.mk (n t) : relativeWeylGroup fam.i)) ∧
            (∀ t, IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (n t).val (c t)) ∧
            (∀ t, fam.l J ≫ ret t = 𝟙 (fam.M J)) ∧
            (∀ t, ∀ α ∈ I.val, schemeWeylCharacterAction fam.i (QuotientGroup.mk (n t)) α ∈
              positiveRelativeRoots fam.i fam.ν) ∧
            ∃ R : ℝ, ∀ lam, (fam.rootPresentation I).IsRegularParameter
                (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
                fam.maximalSplit.isSplitSubtorus.1 R lam →
              ∀ ψ, fam.IsLeviCuspForm (K.comap (ofInfinite F G).toMonoidHom) rho J ψ → ∀ g,
                let hI := fam.isIwasawaCompact_of_minimal hK I
                let hJ := fam.isIwasawaCompact_of_minimal hK J
                fam.leviPairing J (fam.constantTerm J (hI.eisensteinSeries φ lam)) g ψ =
                  ∑ t, hJ.heightPower (weylParameter (fam.l I) (c t) (ret t) lam) g *
                    fam.leviPairing J (hI.intertwiningOperator hJ (fam.iU I) (fam.l I)
                      (fam.iU J) (c t) (ret t) (n t).val φ lam) g ψ

/-- Apply the cuspidal Weyl expansion, remove the constant term of each
radical-invariant intertwining integral, and take its target height power
out of the norm-one Levi pairing. -/
theorem eisensteinCuspidalWeylPairingHeights : EisensteinCuspidalWeylPairingHeightsStatement := by
  intro F _ _ G _ _ _ fam _ _ K hK hKmax hKlevi N d rho hsmooth hrho I φ hφ hcusp J
  obtain ⟨k, n, c, ret, hIndex, hW, hRet, hPos, R, hR⟩ :=
    eisensteinCuspidalInducingWeylIndexedExpansion F G fam K hK hKmax hKlevi rho hsmooth hrho I φ hφ hcusp J
  refine ⟨k, n, c, ret, hIndex, hW, hRet, hPos, R, ?_⟩
  intro lam hlam ψ hψ g hI hJ
  rw [hR lam hlam ψ hψ g]
  apply Finset.sum_congr rfl
  intro t _
  have hφU : Automorphic.GroupSchemeFunctions.IsLeftInvariantUnder F G
      (parabolicUnipotentImage F (fam.p I) (fam.iU I)) φ := by
    intro x hx y
    exact hφ.1 x (Subgroup.mem_sup_left hx) y
  rw [fam.constantTerm_intertwiningIntegral (I₁ := I) (J := J) hI (n t).val hφU lam]
  exact fam.leviPairing_intertwiningIntegral_eq_heightPower_mul I J hI hJ
    (c t) (ret t) (n t).val φ lam g ψ

end Langlands.Global
