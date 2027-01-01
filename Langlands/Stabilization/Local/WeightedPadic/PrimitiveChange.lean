import Langlands.Stabilization.Local.WeightedPadic.PrimitiveLevel
import Langlands.Representation.Aubert.General.RationalSameLeviGenericIrreducibilityReduction
import Langlands.Representation.Aubert.General.RationalSameLeviGenericIsoFromIrreducibilityProof
import Langlands.Representation.Aubert.General.RepresentedSameLeviGenericIntertwinerProof
import Langlands.Representation.Aubert.General.UnramifiedInducedK0Comparison
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Families.InducedTwistIrreducibilityProof
import Langlands.Representation.Plancherel.UnramifiedCharacterTransport
import Langlands.Representation.Exponents.ArbitraryParabolicInductionAdmissibility

/-! # Changing the parabolic of an irreducible inducing representation -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Plancherel HarmonicAnalysis Renard.AlgebraicFamily
open SmoothRep.FiniteLengthGrothendieckGroup

set_option maxHeartbeats 2500000 in
private theorem continuity {G H : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
    (hU : IsClosed (U : Set G)) (hc : Continuous h.projection) (hP : IsClosed (P : Set G))
    [CompactSpace (Langlands.Induction.LeftQuotient P)] (dg : Measure G) [dg.IsHaarMeasure]
    (e : H ≃ₜ* M) {J : Type*} (ν : J → (H →* ℝ≥0ˣ)) (hν : ∀ j, Continuous (ν j))
    (σ : SmoothRep.{0,0,u} ℂ H) (ha : σ.IsAdmissible)
    (had : ∀ χ : unramifiedCharacters ν, ((normalizedInductionFunctor h hU).obj
      (SmoothRep.pullback e.symm (σ.twist χ.val.toMonoidHom
        (unramifiedCharacter_isOpen_ker _ χ)))).IsAdmissible) (f : SchwartzBruhat G) :
    Continuous (fun χ : unramifiedCharacters ν => Character.distribution dg
      ((normalizedInductionFunctor h hU).obj (SmoothRep.pullback e.symm
        (σ.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ χ)))).representation
          (had χ) f) := by
  let ν' := fun j => (ν j).comp e.symm.toMulEquiv.toMonoidHom
  let A := SmoothRep.pullback e.symm σ
  have hA : A.IsAdmissible := isAdmissible_comp_continuousMulEquiv σ.representation e.symm ha
  have heq (χ : unramifiedCharacters ν) : SmoothRep.pullback e.symm (σ.twist χ.val.toMonoidHom
      (unramifiedCharacter_isOpen_ker _ χ)) = A.twist (unramifiedCharactersHomeomorph e ν χ).val.toMonoidHom
        (unramifiedCharacter_isOpen_ker _ (unramifiedCharactersHomeomorph e ν χ)) := rfl
  have ht := (continuous_normalizedUnramifiedInductionDistribution h hU hc dg hP ν'
    (fun j => (hν j).comp e.symm.continuous) A hA f).comp
      (unramifiedCharactersHomeomorph e ν).continuous
  refine ht.congr ?_
  intro χ
  dsimp only [Function.comp_apply, normalizedUnramifiedInductionDistribution]
  have aux (B C : SmoothRep.{0,0,u} ℂ M) (hb : ((normalizedInductionFunctor h hU).obj B).IsAdmissible)
      (hc' : ((normalizedInductionFunctor h hU).obj C).IsAdmissible) (e' : B = C) :
      Character.distribution dg ((normalizedInductionFunctor h hU).obj B).representation hb f =
        Character.distribution dg ((normalizedInductionFunctor h hU).obj C).representation hc' f := by
    subst C
    rfl
  exact aux _ _ _ _ (heq χ).symm

variable (X : SourceSpace F) {P M U Q V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (p : P ⟶ X.G) (l : M ⟶ P) (r : U ⟶ P) (hp : IsParabolicSubgroup p)
  (hl : IsRationalLeviSubgroup l) (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
  (hmul : IsIso (subgroupMultiplication l r))
  (q : Q ⟶ X.G) (a : M ⟶ Q) (s : V ⟶ Q) (hq : IsParabolicSubgroup q)
  (ha : IsRationalLeviSubgroup a) (hs : LeviSubgroup.IsGeometricUnipotentRadical s)
  (hm : IsIso (subgroupMultiplication a s))


/-- The ordinary unramified parameter group for the abstract inducing Levi. -/
abbrev supportTwists (M : GroupScheme (Spec (CommRingCat.of F))) [TopologicalSpace (rationalPoints M)] :=
  unramifiedCharacters (fun c => (rationalNormCharacters M c).toMul)

private abbrev vary (σ : SmoothRep.{0,0,u} ℂ (rationalPoints M)) (χ : supportTwists M) :=
  σ.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ χ)

private theorem generic_iso (he : l ≫ p = a ≫ q)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints M)) (hi : σ.IsIrreducible) (had : σ.IsAdmissible) :
    Dense {χ : supportTwists M | Nonempty ((leviInductionFunctor p l r hp hr hl hmul).obj (vary σ χ) ≅ (leviInductionFunctor q a s hq hs ha hm).obj (vary σ χ))} := by
  obtain ⟨b,hb,h₁⟩ := exists_generic_leviInduction_isIrreducible inducedIrreducibilityOpen
    irreducibleInducedTwistExistence X.D.reductive p l r hp hl hr hmul σ hi had
  obtain ⟨c,hc,h₂⟩ := exists_generic_leviInduction_isIrreducible inducedIrreducibilityOpen
    irreducibleInducedTwistExistence X.D.reductive q a s hq ha hs hm σ hi had
  obtain ⟨d,hd,h₃⟩ := representedSameLeviGenericNonzeroIntertwiner F X.G X.D.reductive
    P M U Q V p l r hp hl hr hmul q a s hq ha hs hm he σ hi had
  apply (dense_rationalUnramifiedPrincipalOpen M hl.isConnectedReductive (b * c * d)
    (mul_ne_zero (mul_ne_zero hb hc) hd)).mono
  intro χ hχ
  rw [mem_rationalUnramifiedPrincipalOpen,map_mul,map_mul] at hχ
  obtain ⟨f,hf⟩ := h₃ χ ((mem_rationalUnramifiedPrincipalOpen _ _ _ _).mpr (right_ne_zero_of_mul hχ))
  exact SmoothRep.nonempty_iso_of_isIrreducible_of_ne_zero
    (h₁ χ ((mem_rationalUnramifiedPrincipalOpen _ _ _ _).mpr
      (left_ne_zero_of_mul (left_ne_zero_of_mul hχ))))
    (h₂ χ ((mem_rationalUnramifiedPrincipalOpen _ _ _ _).mpr
      (right_ne_zero_of_mul (left_ne_zero_of_mul hχ)))) f hf

private theorem continuous_trace (σ : SmoothRep.{0,0,u} ℂ (rationalPoints M))
    (had : σ.IsAdmissible) (h : ∀ χ, ((leviInductionFunctor p l r hp hr hl hmul).obj (vary σ χ)).IsAdmissible)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    Continuous (fun χ => Character.distribution X.D.dg ((leviInductionFunctor p l r hp hr hl hmul).obj (vary σ χ)).representation
      (h χ) f) := by
  have := arbitraryParabolicQuotientCompact F X.G X.D.reductive P p hp
  exact continuity (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
    (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
    (continuous_projection_pointImage p l r hp hl hr hmul) (isClosed_pointImage p hp.isClosedSubgroup)
    X.D.dg (leviPointsEquiv p l hp hl) (fun c => (rationalNormCharacters M c).toMul)
    (fun c => (rationalNormContinuousCharacter M c).continuous) σ had h f

private theorem distribution_iso {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) [dg.IsHaarMeasure] {A B : SmoothRep.{0,0,u} ℂ G}
    (hA : A.IsAdmissible) (hB : B.IsAdmissible) (e : A ≅ B) :
    Character.distribution dg A.representation hA = Character.distribution dg B.representation hB :=
  let E := SmoothRep.equivOfIso e
  Character.distribution_eq_of_equivariant dg _ _ _ _ E.toLinearEquiv E.toIntertwiningMap.isIntertwining

/-- Equality of the exact finite-length classes for any two parabolics with
the same embedded Levi and the same irreducible inducing representation. -/
theorem change_class (he : l ≫ p = a ≫ q)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints M)) (hi : σ.IsIrreducible)
    (hf : ((leviInductionFunctor p l r hp hr hl hmul).obj σ).HasFiniteLength) (hf' : ((leviInductionFunctor q a s hq hs ha hm).obj σ).HasFiniteLength) :
    ofRepresentation ((leviInductionFunctor p l r hp hr hl hmul).obj σ) hf = ofRepresentation ((leviInductionFunctor q a s hq hs ha hm).obj σ) hf' := by
  have hAdm := rationalPointsFiniteLengthAdmissible.{0,u} F X.G X.D.reductive
  have had := rationalPointsFiniteLengthAdmissible F M hl.isConnectedReductive σ
    (SmoothRep.hasFiniteLength_of_isIrreducible hi)
  have ht (χ : supportTwists M) : (vary σ χ).IsAdmissible :=
    (SmoothRep.isAdmissible_twist_iff _ _ σ).mpr had
  have h₁ (χ : supportTwists M) : ((leviInductionFunctor p l r hp hr hl hmul).obj (vary σ χ)).IsAdmissible :=
    leviInductionFunctor_obj_isAdmissible_of_quotientCompactStatement arbitraryParabolicQuotientCompact
      X.D.reductive p l r hp hl hr hmul _ (ht χ)
  have h₂ (χ : supportTwists M) : ((leviInductionFunctor q a s hq hs ha hm).obj (vary σ χ)).IsAdmissible :=
    leviInductionFunctor_obj_isAdmissible_of_quotientCompactStatement arbitraryParabolicQuotientCompact
      X.D.reductive q a s hq ha hs hm _ (ht χ)
  apply (Character.ofRepresentation_eq_iff_distribution_eq X.D.dg hAdm _ _ hf hf'
    (hAdm _ hf) (hAdm _ hf')).mpr
  let e : vary σ 1 ≅ σ := SmoothRep.twistOneIso (unramifiedCharacter_isOpen_ker _ (1 : supportTwists M)) σ
  refine (distribution_iso X.D.dg (h₁ 1) (hAdm _ hf) ((leviInductionFunctor p l r hp hr hl hmul).mapIso e)).symm.trans
    (Eq.trans ?_ (distribution_iso X.D.dg (h₂ 1) (hAdm _ hf') ((leviInductionFunctor q a s hq hs ha hm).mapIso e)))
  ext f
  have h := generic_iso X p l r hp hl hr hmul q a s hq ha hs hm he σ hi had
  have hcont := continuous_trace X p l r hp hl hr hmul σ had h₁ f
  have hcont' := continuous_trace X q a s hq ha hs hm σ had h₂ f
  refine closure_minimal ?_ (isClosed_eq hcont hcont') (h 1)
  intro χ hχ
  obtain ⟨u⟩ := hχ
  exact congrArg (fun D : Distribution (rationalPoints X.G) => D f)
    (distribution_iso X.D.dg (h₁ χ) (h₂ χ) u)

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
