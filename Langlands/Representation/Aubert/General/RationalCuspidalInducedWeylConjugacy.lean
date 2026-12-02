import Langlands.Representation.CuspidalSupport.BernsteinRepresentedInduction
import Langlands.Representation.CuspidalSupport.BernsteinInertiaBlockSupercuspidality
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof
import Langlands.Representation.Exponents.RepresentedSupercuspidalityTransport
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences
import Langlands.Representation.Smooth.JordanHolderGrothendieck
import Langlands.Representation.Smooth.FiniteLengthGrothendieckIso
import Langlands.Representation.Aubert.General.RationalSameLeviGenericIntertwinerReduction
import Langlands.Representation.Aubert.General.CuspidalityTransport

/-! # Induced Weyl conjugacy at irreducible cuspidal classes -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme Langlands.SmoothRep
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local instance cuspidalWeylInstance1 : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance cuspidalWeylInstance2 : T2Space F :=
  Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
local instance cuspidalWeylInstance3 : TopologicalSpace (rationalPoints G) := pointTopology
local instance cuspidalWeylInstance4 (I : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I)
local instance cuspidalWeylInstance5 (I : Finset (SimpleRoot i ν)) :
    IsAffine (bernsteinLeviScheme i ν I).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left
local instance cuspidalWeylInstance6 (I : Finset (SimpleRoot i ν)) :
    TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν I)) := pointTopology

set_option maxHeartbeats 1000000 in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A Levi scheme isomorphism `L_B ≅ L_J` intertwining the Levi inclusions with
the inner automorphism by `g⁻¹` acts on rational points by `x ↦ g⁻¹ x g`. -/
private theorem leviSchemeIso_point
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J)
    (hφ : φ.hom ≫ Standard.leviHom i ν (rootSet i ν J) =
      Standard.leviHom i ν (rootSet i ν B) ≫ (G.innerIso g⁻¹).hom)
    (m : rationalPoints (bernsteinLeviScheme i ν B)) :
    (leviRationalPointHomeomorph i ν J (rationalPoints.map φ.hom m) : rationalPoints G) =
      g⁻¹ * (leviRationalPointHomeomorph i ν B m : rationalPoints G) * g := by
  rw [innerIso_inv_hom] at hφ
  simp only [leviRationalPointHomeomorph_apply_coe, rationalPoints.map_apply]
  rw [Category.assoc, ← Grp.comp_hom_hom, hφ, Grp.comp_hom_hom, ← Category.assoc]
  exact comp_innerIso_inv_rationalPoint g _

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

local instance cuspidalWeylInstance7 (I : Finset (SimpleRoot i ν)) :
    LocallyCompactSpace (rationalPoints (bernsteinLeviScheme i ν I)) :=
  bernsteinRepresentedCuspInstance7 i ν I
local instance cuspidalWeylInstance8 (I : Finset (SimpleRoot i ν)) :
    NonarchimedeanGroup (rationalPoints (bernsteinLeviScheme i ν I)) :=
  bernsteinRepresentedCuspInstance8 i ν I

private def RepresentedInductionsHaveSameFactors
    (J B : Finset (SimpleRoot i ν))
    (ρ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν J)))
    (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν B))) : Prop :=
  HaveSameJordanHolderFactors
    (toRep.obj ((bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family B).obj τ))
    (toRep.obj ((bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family J).obj ρ))

set_option backward.isDefEq.respectTransparency.types true in
/-- Associated irreducible supercuspidal data on standard Levi schemes
give the same Jordan–Hölder factors after represented induction. -/
private theorem representedInduction_factors_of_association
    (J B : Finset (SimpleRoot i ν))
    (ρ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν J)))
    (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν B)))
    (hρ : ρ.IsIrreducible) (hρc : RepresentedParabolic.IsSupercuspidal ρ)
    (hτ : τ.IsIrreducible) (hτc : RepresentedParabolic.IsSupercuspidal τ)
    (g : rationalPoints G) (φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J)
    (hφ : φ.hom ≫ Standard.leviHom i ν (rootSet i ν J) =
      Standard.leviHom i ν (rootSet i ν B) ≫ (G.innerIso g).hom)
    (L : τ ≃ₗ[ℂ] ρ)
    (hL : ∀ (m : rationalPoints (bernsteinLeviScheme i ν B)) (x : τ),
      L (τ.representation m x) = ρ.representation (rationalPoints.map φ.hom m) (L x)) :
    RepresentedInductionsHaveSameFactors.{uF, uV} i ν family J B ρ τ := by
  let A := bernsteinStandardRepresentativesGeometric i ν family B
  let D := bernsteinStandardRepresentativesGeometric i ν family J
  have h := RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF, max uF uV}
    F G family.connectedReductive
    (Standard.parabolicScheme i ν (rootSet i ν B))
    (bernsteinLeviScheme i ν B)
    (Standard.unipotentScheme i ν (rootSet i ν B))
    (Standard.parabolicScheme i ν (rootSet i ν J))
    (bernsteinLeviScheme i ν J)
    (Standard.unipotentScheme i ν (rootSet i ν J))
    (Standard.parabolicHom i ν (rootSet i ν B))
    (Standard.leviToParabolic i ν (rootSet i ν B))
    (Standard.unipotentToParabolic i ν (rootSet i ν B))
    A.1 A.2.1 A.2.2.1 A.2.2.2
    (Standard.parabolicHom i ν (rootSet i ν J))
    (Standard.leviToParabolic i ν (rootSet i ν J))
    (Standard.unipotentToParabolic i ν (rootSet i ν J))
    D.1 D.2.1 D.2.2.1 D.2.2.2
    τ ρ hτ hτc hρ hρc
  have hAssoc := h.2.out 1 3 rfl rfl
  have hFactors := hAssoc.mp ⟨g, φ, by
    simpa only [← Standard.leviToParabolic_comp, Category.assoc] using hφ, L, hL⟩
  dsimp only [RepresentedInductionsHaveSameFactors, bernsteinStandardRepresentedInductionFunctor,
    bernsteinLeviScheme,
    RepresentedParabolic.leviPointTopology, RepresentedParabolic.leviAmbientPointTopology,
    bernsteinRepresentedInductionInstance3, bernsteinRepresentedInductionInstance7,
    cuspidalWeylInstance3, cuspidalWeylInstance6] at hFactors ⊢
  exact hFactors

local notation "ambientInduction" I =>
  normalizedInductionFunctor (family.decomposition I) (family.closedUnipotent I)

private theorem representedSupercuspidal_of_literal
    (J : Finset (SimpleRoot i ν))
    (σ : SmoothRep.{0, uF, max uF uV} ℂ (levi i ν J))
    (hc : Langlands.Aubert.General.IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
      family.closedUnipotent J (family.closedLevi J) (family.leviDecomposition J) σ) :
    RepresentedParabolic.IsSupercuspidal (SmoothRep.pullback (leviRationalPointHomeomorph i ν J) σ) := by
  let e := leviRationalPointHomeomorph i ν J
  exact bernsteinLeviRep_isSupercuspidal_of_isLeviCuspidal i ν family J _
    (Langlands.Aubert.General.IsLeviCuspidal.of_iso family.closedUnipotent
      (family.closedLevi J) (family.leviDecomposition J) hc (SmoothRep.pullbackSymmIso e σ))

private def triplePullbackIso {H₁ H₂ H₃ H₄ : Type uF}
    [Group H₁] [Group H₂] [Group H₃] [Group H₄]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃] [TopologicalSpace H₄]
    (e₁ : H₁ ≃ₜ* H₂) (e₂ : H₂ ≃ₜ* H₃) (e₃ : H₃ ≃ₜ* H₄)
    (d : H₁ ≃ₜ* H₄) (he : ∀ m : H₁, e₃ (e₂ (e₁ m)) = d m)
    (σ : SmoothRep.{0, uF, max uF uV} ℂ H₄) :
    SmoothRep.pullback e₁ (SmoothRep.pullback e₂ (SmoothRep.pullback e₃ σ)) ≅
      SmoothRep.pullback d σ :=
  SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ σ) fun m => by
    ext v
    exact congrArg (fun y => σ.representation y v) (he m))

private def literalConjugationIso
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (hJB : ∀ x : rationalPoints G, x ∈ levi i ν B ↔ g⁻¹ * x * g ∈ levi i ν J)
    (e : rationalPoints (bernsteinLeviScheme i ν B) ≃ₜ*
      rationalPoints (bernsteinLeviScheme i ν J))
    (he : ∀ m : rationalPoints (bernsteinLeviScheme i ν B),
      (leviRationalPointHomeomorph i ν J (e m) : rationalPoints G) =
        g⁻¹ * (leviRationalPointHomeomorph i ν B m : rationalPoints G) * g)
    (σ : SmoothRep.{0, uF, max uF uV} ℂ (levi i ν J)) :
    bernsteinLiteralLeviRep i ν B
        (SmoothRep.pullback e (SmoothRep.pullback (leviRationalPointHomeomorph i ν J) σ)) ≅
      (conjugationFunctor g hJB).obj σ := by
  let eJ := leviRationalPointHomeomorph i ν J
  let eB := leviRationalPointHomeomorph i ν B
  refine triplePullbackIso eB.symm e eJ (conjugationEquiv g hJB) (fun m => ?_) σ
  apply Subtype.ext
  change (eJ (e (eB.symm m)) : rationalPoints G) = g⁻¹ * (m : rationalPoints G) * g
  exact (he _).trans (congrArg (fun y : levi i ν B => g⁻¹ * (y : rationalPoints G) * g)
    (eB.apply_symm_apply m))

private theorem representedSupercuspidal_of_schemeIso
    (J B : Finset (SimpleRoot i ν))
    (ρ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν J)))
    (hρc : RepresentedParabolic.IsSupercuspidal ρ)
    (φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J)
    (e : rationalPoints (bernsteinLeviScheme i ν B) ≃ₜ*
      rationalPoints (bernsteinLeviScheme i ν J))
    (he : ∀ m : rationalPoints (bernsteinLeviScheme i ν B), e m = rationalPoints.map φ.hom m) :
    RepresentedParabolic.IsSupercuspidal (SmoothRep.pullback e ρ) := by
  have h := RepresentedParabolic.isSupercuspidal_pullback_of_iso φ e he ρ hρc
  dsimp only [RepresentedParabolic.representedTransportAmbientTopology,
    RepresentedParabolic.representedTransportSourceTopology, cuspidalWeylInstance6,
    bernsteinLeviScheme] at h ⊢
  exact h

private theorem pullback_isIrreducible {H K : Type uF} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] (e : H ≃ₜ* K)
    (ρ : SmoothRep.{0, uF, max uF uV} ℂ K) (hρ : ρ.IsIrreducible) :
    (SmoothRep.pullback e ρ).IsIrreducible :=
  (isIrreducible_comp_continuousMulEquiv_iff ρ.representation e).mpr hρ

private theorem pullback_intertwiner {H K : Type uF} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] (e : H ≃ₜ* K)
    (ρ : SmoothRep.{0, uF, max uF uV} ℂ K) (f : H → K) (he : ∀ m, e m = f m) :
    ∃ L : SmoothRep.pullback e ρ ≃ₗ[ℂ] ρ,
      ∀ (m : H) (x : SmoothRep.pullback e ρ),
        L ((SmoothRep.pullback e ρ).representation m x) = ρ.representation (f m) (L x) :=
  ⟨LinearEquiv.refl ℂ ρ, fun m x => congrArg (fun y => ρ.representation y x) (he m)⟩

set_option backward.isDefEq.respectTransparency.types true in
private theorem representedInduction_factors_of_pullback
    (J B : Finset (SimpleRoot i ν))
    (ρ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν J)))
    (hρ : ρ.IsIrreducible)
    (hρc : RepresentedParabolic.IsSupercuspidal ρ)
    (g : rationalPoints G) (φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J)
    (hφ : φ.hom ≫ Standard.leviHom i ν (rootSet i ν J) =
      Standard.leviHom i ν (rootSet i ν B) ≫ (G.innerIso g).hom)
    (e : rationalPoints (bernsteinLeviScheme i ν B) ≃ₜ*
      rationalPoints (bernsteinLeviScheme i ν J))
    (he : ∀ m : rationalPoints (bernsteinLeviScheme i ν B), e m = rationalPoints.map φ.hom m) :
    RepresentedInductionsHaveSameFactors.{uF, uV} i ν family J B ρ (SmoothRep.pullback e ρ) := by
  obtain ⟨L, hL⟩ := pullback_intertwiner.{uF, uV} e ρ (rationalPoints.map φ.hom) he
  exact representedInduction_factors_of_association.{uF, uV} i ν family J B ρ
    (SmoothRep.pullback e ρ) hρ hρc (pullback_isIrreducible.{uF, uV} e ρ hρ)
    (representedSupercuspidal_of_schemeIso.{uF, uV} i ν J B ρ hρc φ e he)
    g φ hφ L hL

omit [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- Isomorphisms from the two represented inductions transport their factor
comparison to equality of the literal induction classes. -/
private theorem class_eq_of_isos_and_factors
    {A B A' B' : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)}
    (eA : A ≅ A') (eB : B ≅ B') (hA' : A'.HasFiniteLength) (hB' : B'.HasFiniteLength)
    (h : HaveSameJordanHolderFactors (toRep.obj A) (toRep.obj B)) :
    FiniteLengthGrothendieckGroup.ofRepresentation A' hA' =
      FiniteLengthGrothendieckGroup.ofRepresentation B' hB' := by
  have hA := hasFiniteLength_of_iso eA.symm hA'
  have hB := hasFiniteLength_of_iso eB.symm hB'
  exact (FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_equiv hA' hA
      (equivOfIso eA.symm)).trans
    ((FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_haveSameJordanHolderFactors
      hA hB h).trans (FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_equiv hB hB'
      (equivOfIso eB)))

private theorem class_eq_of_representedInductions
    (J B : Finset (SimpleRoot i ν))
    (ρ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν J)))
    (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν B)))
    {A' B' : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)}
    (eA : (bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family B).obj τ ≅ A')
    (eB : (bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family J).obj ρ ≅ B')
    (hA' : A'.HasFiniteLength) (hB' : B'.HasFiniteLength)
    (h : RepresentedInductionsHaveSameFactors.{uF, uV} i ν family J B ρ τ) :
    FiniteLengthGrothendieckGroup.ofRepresentation A' hA' =
      FiniteLengthGrothendieckGroup.ofRepresentation B' hB' :=
  class_eq_of_isos_and_factors eA eB hA' hB' h

omit [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
private theorem exists_pointConjugation
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J)
    (hpoint : ∀ m : rationalPoints (bernsteinLeviScheme i ν B),
      (leviRationalPointHomeomorph i ν J (rationalPoints.map φ.hom m) : rationalPoints G) =
        g⁻¹ * (leviRationalPointHomeomorph i ν B m : rationalPoints G) * g) :
    ∃ e : rationalPoints (bernsteinLeviScheme i ν B) ≃ₜ*
        rationalPoints (bernsteinLeviScheme i ν J),
      (∀ m, e m = rationalPoints.map φ.hom m) ∧
      (∀ m, (leviRationalPointHomeomorph i ν J (e m) : rationalPoints G) =
        g⁻¹ * (leviRationalPointHomeomorph i ν B m : rationalPoints G) * g) := by
  let e : rationalPoints (bernsteinLeviScheme i ν B) ≃ₜ*
      rationalPoints (bernsteinLeviScheme i ν J) := rationalPointIso φ
  have he (m : rationalPoints (bernsteinLeviScheme i ν B)) : e m = rationalPoints.map φ.hom m :=
    rationalPointIso_apply φ m
  refine ⟨e, he, fun m => ?_⟩
  rw [he m]
  exact hpoint m

omit [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- The Levi scheme isomorphism `leviSchemeIsoOfConj` intertwines the Levi
inclusions with the inner automorphism by `g⁻¹`. -/
private theorem leviSchemeIsoOfConj_hom_comp_innerIso_inv
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (hJB : ∀ x : rationalPoints G, x ∈ levi i ν B ↔ g⁻¹ * x * g ∈ levi i ν J)
    (hLJ : IsConnectedReductive (Standard.leviScheme i ν (rootSet i ν J)))
    (hLB : IsConnectedReductive (Standard.leviScheme i ν (rootSet i ν B))) :
    (leviSchemeIsoOfConj i ν J B g hJB hLJ hLB).hom ≫ Standard.leviHom i ν (rootSet i ν J) =
      Standard.leviHom i ν (rootSet i ν B) ≫ (G.innerIso g⁻¹).hom := by
  rw [innerIso_inv_hom]
  exact leviSchemeIsoOfConj_hom_comp i ν J B g hJB hLJ hLB

omit [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
private theorem exists_leviSchemeIso_hom_comp
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (hJB : ∀ x : rationalPoints G, x ∈ levi i ν B ↔ g⁻¹ * x * g ∈ levi i ν J)
    (hLJ : IsConnectedReductive (Standard.leviScheme i ν (rootSet i ν J)))
    (hLB : IsConnectedReductive (Standard.leviScheme i ν (rootSet i ν B))) :
    ∃ φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J,
      φ.hom ≫ Standard.leviHom i ν (rootSet i ν J) =
        Standard.leviHom i ν (rootSet i ν B) ≫ (G.innerIso g⁻¹).hom :=
  ⟨_, leviSchemeIsoOfConj_hom_comp_innerIso_inv i ν J B g hJB hLJ hLB⟩

omit [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
private theorem exists_schemeConjugation_of_connectedReductive
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (hJB : ∀ x : rationalPoints G, x ∈ levi i ν B ↔ g⁻¹ * x * g ∈ levi i ν J)
    (hLJ : IsConnectedReductive (Standard.leviScheme i ν (rootSet i ν J)))
    (hLB : IsConnectedReductive (Standard.leviScheme i ν (rootSet i ν B))) :
    ∃ (φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J)
      (e : rationalPoints (bernsteinLeviScheme i ν B) ≃ₜ*
        rationalPoints (bernsteinLeviScheme i ν J)),
      φ.hom ≫ Standard.leviHom i ν (rootSet i ν J) =
        Standard.leviHom i ν (rootSet i ν B) ≫ (G.innerIso g⁻¹).hom ∧
      (∀ m, e m = rationalPoints.map φ.hom m) ∧
      (∀ m, (leviRationalPointHomeomorph i ν J (e m) : rationalPoints G) =
        g⁻¹ * (leviRationalPointHomeomorph i ν B m : rationalPoints G) * g) := by
  obtain ⟨φ, hφ⟩ := exists_leviSchemeIso_hom_comp i ν J B g hJB hLJ hLB
  obtain ⟨e, he, he'⟩ := exists_pointConjugation i ν J B g φ
    (leviSchemeIso_point i ν J B g φ hφ)
  exact ⟨φ, e, hφ, he, he'⟩

omit [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
include family in
private theorem exists_schemeConjugation
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (hJB : ∀ x : rationalPoints G, x ∈ levi i ν B ↔ g⁻¹ * x * g ∈ levi i ν J) :
    ∃ (φ : bernsteinLeviScheme i ν B ≅ bernsteinLeviScheme i ν J)
      (e : rationalPoints (bernsteinLeviScheme i ν B) ≃ₜ*
        rationalPoints (bernsteinLeviScheme i ν J)),
      φ.hom ≫ Standard.leviHom i ν (rootSet i ν J) =
        Standard.leviHom i ν (rootSet i ν B) ≫ (G.innerIso g⁻¹).hom ∧
      (∀ m, e m = rationalPoints.map φ.hom m) ∧
      (∀ m, (leviRationalPointHomeomorph i ν J (e m) : rationalPoints G) =
        g⁻¹ * (leviRationalPointHomeomorph i ν B m : rationalPoints G) * g) :=
  exists_schemeConjugation_of_connectedReductive i ν J B g hJB
    (bernsteinStandardRepresentativesGeometric i ν family J).2.1.isConnectedReductive
    (bernsteinStandardRepresentativesGeometric i ν family B).2.1.isConnectedReductive

private theorem exists_representedInductions_of_isLeviCuspidal
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (hJB : ∀ x : rationalPoints G, x ∈ levi i ν B ↔ g⁻¹ * x * g ∈ levi i ν J)
    (σ : SmoothRep.{0, uF, max uF uV} ℂ (levi i ν J)) (hσ : σ.IsIrreducible)
    (hc : Langlands.Aubert.General.IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
      family.closedUnipotent J (family.closedLevi J) (family.leviDecomposition J) σ) :
    ∃ (ρ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν J)))
      (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν B))),
      RepresentedInductionsHaveSameFactors.{uF, uV} i ν family J B ρ τ ∧
      Nonempty (bernsteinLiteralLeviRep i ν J ρ ≅ σ) ∧
      Nonempty (bernsteinLiteralLeviRep i ν B τ ≅ (conjugationFunctor g hJB).obj σ) := by
  obtain ⟨φ, e, hφ, he, he'⟩ := exists_schemeConjugation i ν family J B g hJB
  let eJ := leviRationalPointHomeomorph i ν J
  let ρ := SmoothRep.pullback eJ σ
  let τ := SmoothRep.pullback e ρ
  have hρ : ρ.IsIrreducible := pullback_isIrreducible.{uF, uV} eJ σ hσ
  have hρc : RepresentedParabolic.IsSupercuspidal ρ :=
    representedSupercuspidal_of_literal i ν family J σ hc
  have hFactors := representedInduction_factors_of_pullback.{uF, uV} i ν family J B ρ hρ hρc
    g⁻¹ φ hφ e he
  let eσJ : bernsteinLiteralLeviRep i ν J ρ ≅ σ := SmoothRep.pullbackSymmIso eJ σ
  let eσB : bernsteinLiteralLeviRep i ν B τ ≅ (conjugationFunctor g hJB).obj σ :=
    literalConjugationIso i ν J B g hJB e he' σ
  exact ⟨ρ, τ, hFactors, ⟨eσJ⟩, ⟨eσB⟩⟩

/-- Conjugate cuspidal data on actual standard Levis give the same ambient
finite-length class after normalized induction. -/
theorem inductionK0_conjugationK0_of_isLeviCuspidal
    (fl : ∀ I, ParabolicFiniteLength.{uF, max uF uV}
      (family.decomposition I) (family.closedUnipotent I))
    (J B : Finset (SimpleRoot i ν)) (g : rationalPoints G)
    (hJB : ∀ x : rationalPoints G, x ∈ levi i ν B ↔ g⁻¹ * x * g ∈ levi i ν J)
    (σ : SmoothRep.{0, uF, max uF uV} ℂ (levi i ν J)) (hσ : σ.IsIrreducible)
    (hσfl : σ.HasFiniteLength)
    (hc : Langlands.Aubert.General.IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
      family.closedUnipotent J (family.closedLevi J) (family.leviDecomposition J) σ) :
    inductionK0 (family.decomposition B) (family.closedUnipotent B) (fl B).1 (fl B).2.1
      (conjugationK0 g hJB (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl)) =
    inductionK0 (family.decomposition J) (family.closedUnipotent J) (fl J).1 (fl J).2.1
      (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl) := by
  obtain ⟨ρ, τ, hFactors, ⟨eσJ⟩, ⟨eσB⟩⟩ :=
    exists_representedInductions_of_isLeviCuspidal.{uF, uV} i ν family J B g hJB σ hσ hc
  let σB := (conjugationFunctor g hJB).obj σ
  let eIndJ : (bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family J).obj ρ ≅
      (ambientInduction J).obj σ :=
    bernsteinStandardRepresentedInductionIso.{uF, uV} i ν family J ρ ≪≫
      (ambientInduction J).mapIso eσJ
  let eIndB : (bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family B).obj τ ≅
      (ambientInduction B).obj σB :=
    bernsteinStandardRepresentedInductionIso.{uF, uV} i ν family B τ ≪≫
      (ambientInduction B).mapIso eσB
  have hσBfl : σB.HasFiniteLength :=
    pullbackFunctor_preservesFiniteLength (conjugationEquiv g hJB) σ hσfl
  rw [conjugationK0_ofRepresentation g hJB σ hσfl hσBfl,
    inductionK0_ofRepresentation _ _ (fl B).1 (fl B).2.1 σB hσBfl,
    inductionK0_ofRepresentation _ _ (fl J).1 (fl J).2.1 σ hσfl]
  exact class_eq_of_representedInductions.{uF, uV} i ν family J B ρ τ
    eIndB eIndJ ((fl B).1 σB hσBfl) ((fl J).1 σ hσfl) hFactors

end Langlands.CuspidalSupport
