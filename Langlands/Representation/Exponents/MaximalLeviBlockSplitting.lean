import Langlands.Representation.CuspidalSupport.RationalCompactRestrictionInertiaDecompositionProof
import Langlands.Representation.Exponents.SupercuspidalFiniteTypeNoetherianReduction

/-! # Projection onto the inertia block of an irreducible representation

Supporting conditional lemma for Renard VII.1.3, Corollary (iii): the splitting `X = X_D ⊕ X'`
of a smooth representation of `M(F)`, for the inertia class `D` of `ρ`. The summand `X_D` is in
the block `M(M)_D`: all of its irreducible subquotients are in `D`. The summand `X'` has no
irreducible subquotient in `D`. The lemma is derived from the published compact-restriction
inertia decomposition (Renard VI.3.3.1), and keeps that theorem's compactness premise.
-/

noncomputable section

universe uF uV

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme CuspidalSupport

section Twist

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom]

local instance instBlockSplittingTopology : TopologicalSpace (rationalPoints M) :=
  rationalPointTopology F M.X

/-- An inertia-related representation is an unramified twist of `ρ` in the linear-equivalence
form used by `MaximalLeviBlockStatements`. -/
theorem exists_unramifiedTwist_linearEquiv_of_isRationalInertiaRelated
    {ρ σ : SmoothRep.{0, uF, uV} ℂ (rationalPoints M)}
    (h : IsRationalInertiaRelated M ρ σ) :
    ∃ ψ : Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
      ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
        (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
          σ.representation m (T x) := by
  obtain ⟨χ, ⟨e⟩⟩ := h
  let E := SmoothRep.equivOfIso e.symm
  refine ⟨χ, E.toLinearEquiv, fun m x => ?_⟩
  have h1 := Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap m x
  change E.toLinearEquiv ((((χ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • ρ.representation m x) =
    σ.representation m (E.toLinearEquiv x) at h1
  rw [map_smul] at h1
  exact h1

/-- Conversely, an unramified twist of `ρ` in the linear-equivalence form is inertia-related
to `ρ`. -/
theorem isRationalInertiaRelated_of_unramifiedTwist_linearEquiv
    {ρ σ : SmoothRep.{0, uF, uV} ℂ (rationalPoints M)}
    (h : ∃ ψ : Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
      ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
        (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
          σ.representation m (T x)) :
    IsRationalInertiaRelated M ρ σ := by
  obtain ⟨ψ, T, hT⟩ := h
  let f : (rationalUnramifiedTwist M ψ ρ).representation.IntertwiningMap σ.representation :=
    { toLinearMap := T.toLinearMap
      isIntertwining' := fun m => by
        ext x
        change T ((((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • ρ.representation m x) =
          σ.representation m (T x)
        rw [map_smul]
        exact hT m x }
  exact ⟨ψ, ⟨(SmoothRep.mkIso (f.ofBijective T.bijective)).symm⟩⟩

end Twist

/-- The `D`-splitting, from the published compact-restriction
inertia decomposition (Renard VI.3.3.1). Let `M` be connected reductive and `ρ` an irreducible
smooth representation of `M(F)` whose restriction to the common norm kernel `⁰M` has compact
smooth-dual coefficients. Then every smooth `Z` has a surjection `π : Z ⟶ X` such that every
irreducible subquotient of `X` is an unramified twist of `ρ` and no irreducible subquotient of
`kernel π` is. Twists are in the linear-equivalence form of `MaximalLeviBlockStatements`. -/
theorem exists_unramifiedTwistBlock_projection_of_compactRestriction
    {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (M : GroupScheme (Spec (CommRingCat.of F))) (hM : IsConnectedReductive M) :
    haveI := hM.isAffineHom
    haveI : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
    haveI := hM.smooth
    letI : TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X
    ∀ [LocallyCompactSpace (rationalPoints M)] [NonarchimedeanGroup (rationalPoints M)]
      [T2Space (rationalPoints M)] (ρ : SmoothRep.{0, uF, uV} ℂ (rationalPoints M)),
      ρ.IsIrreducible →
      HasCompactSmoothDualCoefficients
        (SmoothRep.restrictSubgroup (Plancherel.rationalCommonNormKernel M) ρ).representation →
      ∀ Z : SmoothRep.{0, uF, uV} ℂ (rationalPoints M),
        ∃ (X : SmoothRep.{0, uF, uV} ℂ (rationalPoints M)) (π : Z ⟶ X),
          (∀ σ : SmoothRep.{0, uF, uV} ℂ (rationalPoints M), σ.IsIrreducible →
            SmoothRep.IsSubquotient σ X →
              ∃ ψ : Plancherel.unramifiedCharacters
                  (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
                ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
                  (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
                    σ.representation m (T x)) ∧
          Function.Surjective (SmoothRep.hom π) ∧
          ∀ σ : SmoothRep.{0, uF, uV} ℂ (rationalPoints M), σ.IsIrreducible →
            SmoothRep.IsSubquotient σ (SmoothRep.kernel π) →
              ¬ ∃ ψ : Plancherel.unramifiedCharacters
                  (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
                ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
                  (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
                    σ.representation m (T x) := by
  have := hM.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have := hM.smooth
  let : TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X
  intro _ _ _ ρ hρ hcpt Z
  have hdec := rationalCompactRestrictionInertiaDecomposition.{uF, uV} F M hM ρ hρ hcpt
  obtain ⟨Y, inj, hY, ⟨hc⟩⟩ := hdec.1 Z
  let π := Renard.boolCofanRetraction hc true
  refine ⟨Y true, π, fun σ hσ hsub =>
    exists_unramifiedTwist_linearEquiv_of_isRationalInertiaRelated M (hY true σ hσ hsub),
    SmoothRep.boolCofanRetraction_surjective hc true, ?_⟩
  intro σ hσ hsub htw
  refine hY false σ hσ ?_ (isRationalInertiaRelated_of_unramifiedTwist_linearEquiv M htw)
  -- `kernel π` embeds into the `false` component through the other retraction
  have key : ∀ z : Z, z = SmoothRep.hom (inj true) (SmoothRep.hom π z) +
      SmoothRep.hom (inj false) (SmoothRep.hom (Renard.boolCofanRetraction hc false) z) :=
    fun z => congrArg (fun φ : Z ⟶ Z => SmoothRep.hom φ z) (Renard.boolCofan_id_eq hc)
  refine smoothSubquotientTransitivity ℂ (rationalPoints M) _ _ _ hsub
    (SmoothRep.IsSubrepresentation.isSubquotient
      ⟨SmoothRep.kernelι π ≫ Renard.boolCofanRetraction hc false, ?_⟩)
  intro a b hab
  have hval : ∀ c : SmoothRep.kernel π, c.val =
      SmoothRep.hom (inj false) (SmoothRep.hom (Renard.boolCofanRetraction hc false) c.val) := by
    intro c
    have hc0 : SmoothRep.hom π c.val = 0 := c.property
    have := key c.val
    rw [hc0, map_zero, zero_add] at this
    exact this
  apply Subtype.ext
  rw [hval a, hval b]
  exact congrArg (SmoothRep.hom (inj false)) hab

end Langlands.Aubert.General.RepresentedParabolic
