import Langlands.Representation.Exponents.MaximalLeviBlockStatementsFromInputsProof
import Langlands.Representation.Exponents.MaximalLeviBlockTwists
import Langlands.Representation.Exponents.MaximalLeviBlockInduction
import Langlands.Representation.Exponents.MaximalLeviBlockEssSurj
import Langlands.Representation.Exponents.MaximalLeviBlockSplitting
import Langlands.Representation.Exponents.RepresentedCompactRestrictionSupercuspidal
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof

/-! # Essential surjectivity in the encoding of `MaximalLeviBlockStatements`

Supporting conditional lemma for Renard VII.1.3, Corollary (iii): every object of the
`G(F)`-block `InBlockG` is isomorphic to the induction of an object of the `M(F)`-block
`InBlockM`, in the setting and encoding of the target `MaximalLeviBlockStatements`. It
instantiates the abstract `leviInduction_essSurj_of_blockInputs` with the target's blocks and
discharges all its inputs except the counit input.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- The `D`-splitting for a supercuspidal irreducible `ρ` of the points of a rational Levi
`M`, with the target's topology `leviPointTopology l hl`: every smooth `Z` has a surjection
onto an object all of whose irreducible subquotients are unramified twists of `ρ`, with no
such twist among the irreducible subquotients of its kernel. The compactness premise of
`exists_unramifiedTwistBlock_projection_of_compactRestriction` is Renard VI.2.1
(`compactRestriction_of_isSupercuspidal`), which keeps the joint special-compact basis
existence as a hypothesis. -/
theorem leviTwistBlock_projection_of_isSupercuspidal
    (hJoint : BruhatTits.SpecialCompact.JointSpecialCompactBasisExistenceStatement.{u})
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    {P M : GroupScheme (Spec (CommRingCat.of k))} (l : M ⟶ P) (hl : IsRationalLeviSubgroup l) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
    ∀ [LocallyCompactSpace (rationalPoints M)] [NonarchimedeanGroup (rationalPoints M)]
      (ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M)), ρ.IsIrreducible →
      (∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
        (p' : P' ⟶ M) (l' : M' ⟶ P') (r' : U' ⟶ P')
        (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
        (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
        (hmul' : IsIso (subgroupMultiplication l' r')),
        ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj ρ)) →
      ∀ Z : SmoothRep.{0, u, v} ℂ (rationalPoints M),
        ∃ (X : SmoothRep.{0, u, v} ℂ (rationalPoints M)) (π : Z ⟶ X),
          (∀ σ : SmoothRep.{0, u, v} ℂ (rationalPoints M), σ.IsIrreducible →
            SmoothRep.IsSubquotient σ X →
              ∃ ψ : Plancherel.unramifiedCharacters
                  (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
                ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
                  (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
                    σ.representation m (T x)) ∧
          Function.Surjective (SmoothRep.hom π) ∧
          ∀ σ : SmoothRep.{0, u, v} ℂ (rationalPoints M), σ.IsIrreducible →
            SmoothRep.IsSubquotient σ (SmoothRep.kernel π) →
              ¬ ∃ ψ : Plancherel.unramifiedCharacters
                  (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
                ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
                  (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
                    σ.representation m (T x) := by
  have hM := hl.isConnectedReductive
  have := hM.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  intro hLC hNA ρ hirr hcusp
  have hT2 : T2Space (rationalPoints M) := rationalPoint_t2Space k M
  have hcpt : HasCompactSmoothDualCoefficients
      (SmoothRep.restrictSubgroup (Plancherel.rationalCommonNormKernel M) ρ).representation :=
    @compactRestriction_of_isSupercuspidal k _ _ _ _ M _ _ hLC hNA parabolicDynamic
      standardCocharacter relativeRootSystem hJoint hM ρ hcusp
  exact @exists_unramifiedTwistBlock_projection_of_compactRestriction k _ _ _ _ M hM hLC hNA hT2
    ρ hirr hcpt

/-- Renard VII.1.3, Corollary (iii), essential surjectivity, in the encoding of
`MaximalLeviBlockStatements`, from the VII.1.3 Theorem, VI.5.2, VI.5.4, the joint
special-compact basis existence (for the compactness of `ρ` on `⁰M`) and the counit input:
every Frobenius counit `ε : r_P (i_P X) ⟶ X` of an object `X` of `InBlockM` is surjective and
every map from its kernel to an object of `InBlockM` is zero. -/
theorem maximalLeviBlock_essSurj
    (hThm : MaximalLeviSupercuspidalReducibilityStatement.{u, max u v})
    (h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v})
    (hassoc : LeviSupercuspidalInductionAssociationStatement.{u, max u v})
    (hJoint : BruhatTits.SpecialCompact.JointSpecialCompactBasisExistenceStatement.{u})
    (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M U : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r)),
      ¬ IsIso p →
      (∀ (Q : GroupScheme (Spec (CommRingCat.of k))) (q : Q ⟶ G) (j : P ⟶ Q),
        IsParabolicSubgroup q → j ≫ q = p → IsIso j ∨ IsIso q) →
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ ρ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), ρ.IsIrreducible →
        (∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
          (p' : P' ⟶ M) (l' : M' ⟶ P') (r' : U' ⟶ P')
          (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
          (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
          (hmul' : IsIso (subgroupMultiplication l' r')),
          ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj ρ)) →
        (¬ ∃ (g : rationalPoints G) (φ : M ≅ M),
          φ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso g).hom ∧ g ∉ pointImage (l ≫ p) ∧
          ∃ ψ : Plancherel.unramifiedCharacters
              (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
            ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ (m : rationalPoints M) (x : ρ),
              T (ρ.representation m x) =
                (((ψ : rationalPoints M →ₜ* ℂˣ) (rationalPoints.map φ.hom m) : ℂˣ) : ℂ) •
                  ρ.representation (rationalPoints.map φ.hom m) (T x)) →
        let IsTwist : SmoothRep.{0, u, max u v} ℂ (rationalPoints M) → Prop := fun σ =>
          ∃ ψ : Plancherel.unramifiedCharacters
              (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
            ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
              (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
                σ.representation m (T x)
        let InBlockM : ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) :=
          fun X => ∀ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
            σ.IsIrreducible → SmoothRep.IsSubquotient σ X → IsTwist σ
        let InBlockG : ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints G)) :=
          fun Y => ∀ τ : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
            τ.IsIrreducible → SmoothRep.IsSubquotient τ Y →
              ∃ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), IsTwist σ ∧
                SmoothRep.IsSubquotient τ ((leviInductionFunctor p l r hp hr hl hmul).obj σ)
        (∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X →
          ∀ ε : (leviJacquetFunctor p l r hp hr hl hmul).obj
              ((leviInductionFunctor p l r hp hr hl hmul).obj X) ⟶ X,
            (∀ f : (leviInductionFunctor p l r hp hr hl hmul).obj X,
              SmoothRep.hom ε (Jacquet.Localization.mk
                  ((leviInductionFunctor p l r hp hr hl hmul).obj X).representation
                  (pointImage (r ≫ p)) 1 f) =
                Induction.eval (pointImage p)
                  (inducingRepresentation
                    (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
                    (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
                    (SmoothRep.pullback (leviPointsEquiv p l hp hl).symm X))
                  f 1) →
            Function.Surjective (SmoothRep.hom ε) ∧
              ∀ X' : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X' →
                ∀ (g : SmoothRep.kernel ε ⟶ X') (x : SmoothRep.kernel ε),
                  SmoothRep.hom g x = 0) →
        ∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), InBlockG Y →
          ∃ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X ∧
            Nonempty ((leviInductionFunctor p l r hp hr hl hmul).obj X ≅ Y) := by
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M U p l r hp hl hr hmul hproper hmax
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
  have : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
  intro ρ hirr hcusp hw IsTwist InBlockM InBlockG hε
  have hII := (maximalLeviBlock_irreducible_detection hThm k G hG P M U p l r hp hl hr hmul
    hproper hmax ρ hirr hcusp hw).2
  have ha := leviInduction_subquotient_isSubquotient_twist h52 hassoc G hG P M U p l r hp hl hr
    hmul ρ hcusp
  have hB1 := leviTwistBlock_projection_of_isSupercuspidal.{u, max u v} hJoint l hl ρ hirr hcusp
  refine leviInduction_essSurj_of_blockInputs G hG P M U p l r hp hl hr hmul IsTwist InBlockM
    InBlockG ?_ ?_ ?_ ?_ ?_
  · intro Y Y' hY hY'Y τ hτ hτY'
    exact hY τ hτ (smoothSubquotientTransitivity ℂ (rationalPoints G) _ _ _ hτY' hY'Y)
  · exact hII
  · intro X hX
    exact ha X hX
  · intro Z
    obtain ⟨X, π, h1, h2, h3⟩ := hB1 Z
    refine ⟨X, π, ?_, h2, ?_⟩
    · exact h1
    · exact h3
  · exact hε

end Langlands.Aubert.General.RepresentedParabolic
