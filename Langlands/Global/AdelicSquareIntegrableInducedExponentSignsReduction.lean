import Langlands.Global.AdelicSquareIntegrableInducedExponentSignsStatement
import Langlands.Global.AdelicInducingExponentCentre
import Langlands.Global.AdelicInducingRootCone
import Langlands.Global.AdelicExponentRayBound
import Langlands.Global.AdelicSiegelSplitRays
import Langlands.Global.AdelicLocalFinitenessChamberCoordinates

/-! # The inducing sign criterion from relative ray growth -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions AdelicSiegelFactors
  PositiveRealTorus

/-- An estimate on the actual powers of a relative fundamental ray. The ordinary
inducing constant term may grow by the half modulus of the smaller parabolic times
a polynomial in the power, at each starting point. -/
def SquareIntegrableInducedRelativeRayGrowthStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G))
    (h₀ : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
        IsSquareIntegrableInducedForm K h₀.isCompact rho hsmooth
          (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
        ∀ (Q : StandardIndex F G fam.i fam.ν), Q ≤ I →
          ∀ α : simpleRelativeRoots fam.i fam.ν, α.val ∈ I.val → α.val ∉ Q.val →
            ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
              IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
              ∀ r : intrinsicSubgroup F T₀,
                (∀ (β : simpleRelativeRoots fam.i fam.ν), β ≠ α →
                  characterLog F T₀.toGrp r.val (j ≫ β.val) = 0) →
                0 < characterLog F T₀.toGrp r.val (j ≫ α.val) →
                (∀ n : ℕ, r ^ n ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν 1) →
                ∀ a : fam.positiveSplitComponent Q,
                  map F (fam.P Q) G (fam.p Q) a.val = positiveMap F G fam.T fam.i T₀ j r →
                  ∀ g : AdelicGroupPoints F G, ∃ (C : ℝ) (k : ℕ), ∀ n : ℕ,
                    ‖fam.constantTerm Q φ ((map F (fam.P Q) G (fam.p Q) a.val) ^ n * g)‖ ≤
                      C * ‖fam.halfModulus Q a.val‖ ^ n * (1 + (n : ℝ)) ^ k

/-- The relative ray estimate and inducing covariance imply the full sign criterion. -/
def SquareIntegrableInducedExponentSignsReductionStatement : Prop :=
  SquareIntegrableInducedRelativeRayGrowthStatement → SquareIntegrableInducedExponentSignsStatement

set_option maxHeartbeats 4000000 in
theorem squareIntegrableInducedExponentSignsReduction : SquareIntegrableInducedExponentSignsReductionStatement := by
  classical
  intro hGrowth F _ _ G _ _ _ fam K h₀ hKmax hKlevi N d rho hsmooth hrho I φ hφ Q hQI ν f hf hne hExp
  let mu := ν - halfModulusParameter F (fam.P Q)
  have hInv : fam.IsRadicalInvariant I φ := fun u g =>
    hφ.1.1 u.val (Subgroup.mem_sup_left u.property) g
  have hCentre := fam.inducingExponentCentre I Q hQI φ hInv hφ.2.1 ν f hf hne hExp
  obtain ⟨T₀, j, hS⟩ := exists_siegelAlgebraicSetup_of_generic F fam.i fam.ν
    fam.connectedReductive fam.maximalSplit fam.generic
  obtain ⟨r, hOff, hPos, hPower, hLift⟩ := fam.exists_siegelFundamentalRays j hS
  let D := {α : characterLattice fam.T // α ∈ I.val ∧ α ∉ Q.val}
  let α (i : D) : simpleRelativeRoots fam.i fam.ν := ⟨i.val, I.property i.property.1⟩
  let aQ := fam.a Q ≫ fam.l Q
  let atPoint := positivePointMap F (fam.P Q) (fam.A Q) aQ
  have hExist (i : D) : ∃ s : intrinsicSubgroup F (fam.A Q),
      map F (fam.P Q) G (fam.p Q) (atPoint s) = positiveMap F G fam.T fam.i T₀ j (r (α i)) := by
    obtain ⟨b, hb⟩ := hLift Q (α i) i.property.2
    obtain ⟨s, hs, hMap⟩ := b.property
    exact ⟨⟨s, hs⟩, (congrArg (map F (fam.P Q) G (fam.p Q)) hMap).trans hb⟩
  choose s hs using hExist
  have hLog (i : D) (β : characterLattice fam.T) :
      characterLog F (fam.A Q).toGrp (s i).val (fam.f Q ≫ β) =
        characterLog F T₀.toGrp (r (α i)).val (j ≫ β) := by
    let b := map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) (r (α i)).val
    have hb : map F (fam.A Q).toGrp G (fam.a Q ≫ fam.l Q ≫ fam.p Q) (s i).val =
        map F fam.T.toGrp G fam.i b := by
      rw [← Category.assoc, map_comp_apply_of_hom]
      change map F (fam.P Q) G (fam.p Q) (atPoint (s i)) = _
      rw [hs i]
      exact map_comp_apply_of_hom _ _
    rw [fam.characterLog_splitComponent_restrict_of_same_image Q _ b hb β]
    exact congrArg (fun q : RealCharacterDual F fam.T.toGrp => q β)
      (characterLog_map F _ _ (CommGroupScheme.groupHom j) (r (α i)).val)
  refine fam.inducingRootCone I Q hQI mu hCentre s (fun i => ?_) (fun i l hneIL => ?_) (fun i => ?_)
  · rw [hLog]
    exact hPos (α i)
  · rw [hLog]
    exact hOff (α i) (α l) (fun h => hneIL (Subtype.ext (congrArg Subtype.val h).symm))
  · let b : fam.positiveSplitComponent Q := ⟨atPoint (s i), ⟨(s i).val, (s i).property, rfl⟩⟩
    have hNormExp : fam.HasExponent Q mu f :=
      (fam.hasExponent_iff Q mu f).mpr (by simpa only [mu, sub_add_cancel] using hExp)
    exact fam.norm_parameterPower_le_one_of_orbitSpan_ray_bound Q b mu hf hne hNormExp
      (hGrowth F G fam K h₀ hKmax hKlevi rho hsmooth hrho I φ hφ Q hQI (α i) i.property.1
        i.property.2 T₀ j hS (r (α i)) (hOff (α i)) (hPos (α i)) (hPower (α i)) b (hs i))

end Langlands.Global
