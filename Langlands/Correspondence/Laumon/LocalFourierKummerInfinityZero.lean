import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroTransfer
import Langlands.Correspondence.Laumon.NearbyGenericStalk
import Langlands.Correspondence.Laumon.KummerFourierEndRestriction
import Langlands.Correspondence.Laumon.FourierRestrictionProof
import Langlands.Correspondence.Laumon.FourierEndChartPullbacks
import Langlands.Correspondence.Laumon.EndPointCharts
import Langlands.Correspondence.Laumon.EndRingSimplePoints

/-!
# The local Fourier transform `F^(∞,0')` of a Kummer character

For a nontrivial Kummer character `χ`, Laumon's Proposition (2.5.3.1)(ii) computes
`F^(∞,0')(K_χ(t)) ≅ K_χ(t') ⊗ G(χ⁻¹, ψ)`. This module proves this identification of the degree-one
nearby stalk defining `F^(∞,0')` with its arithmetic action, conditionally on Laumon's
Lemme (2.4.2.1) (`LocalFourierChartComparisonStatement`) and Proposition (2.3.2.1)
(`FourierFiniteVanishingCyclesStatement`).

The global input is the shifted extension by zero `j_!K_{χ⁻¹}[1]` from `𝔾_m`; its restriction
to the punctured trait at `∞` is `K_χ(t)`. By the `(∞,0')` transfer, the nearby stalk is the
degree `-1` stalk at `0'` of the vanishing cycles of its Fourier transform. The transform is
`j_!K_χ[1] ⊗ G(χ⁻¹, ψ)`, which has zero stalk at `0'`, so these vanishing cycles are the nearby
cycles; on the punctured trait at `0'` the transform is `(K_χ(t') ⊗ G(χ⁻¹, ψ))[1]`, so the degree
`-1` nearby stalk is the generic stalk of `K_χ(t') ⊗ G(χ⁻¹, ψ)`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Abstract

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}

set_option maxHeartbeats 1000000 in
/-- **Equivariant stalk isomorphism from a map of complexes.** Let `g : C ⟶ C'` be a map of
complexes on the strict special fibre that intertwines semilinear maps `act` and `act'` for every
`σ`. If the stalk of `g` at the lift of a rational point `x₀` is invertible, the actions of
`act` and `act'` on the stalk cohomology at `x₀` are equivariantly isomorphic. -/
theorem rationalStalk_isEquivariantlyIsomorphic_of_isIso
    (C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (g : C ⟶ C') (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hg : IsIso (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map g))
    (w : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      act σ hσ ≫ g = L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map g ≫ act' σ hσ)
    (n : ℤ) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ C act x₀ hx₀ σ))
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ C' act' x₀ hx₀ σ)) := by
  refine ⟨pointStalkCohomologyIsoOfIsIso Λ (F := strictResidueRing k) (f := f)
    (rationalStrictChartPoint (f := f) x₀ hx₀) g hg n, fun σ => ?_⟩
  beta_reduce
  rw [rationalPointStalkAction_eq_pointStalkAction Λ C act x₀ hx₀ σ,
    rationalPointStalkAction_eq_pointStalkAction Λ C' act' x₀ hx₀ σ]
  exact pointStalkCohomologyIsoOfIsIso_equivariant Λ (F := strictResidueRing k) (f := f)
    (rationalStrictChartPoint (f := f) x₀ hx₀) act act' g hg n
    σ (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ) (w σ _)

/-- Equal complexes with heterogeneously equal actions, read at equal rational points, give
equivariantly isomorphic stalk actions. -/
theorem rationalStalk_isEquivariantlyIsomorphic_congr
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))} (hC : C = C')
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (hact : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      HEq (act σ hσ) (act' σ hσ))
    {x₀ x₀' : Spec (.of k) ⟶ X} (hx : x₀ = x₀')
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hx₀' : x₀' ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ C act x₀ hx₀ σ))
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ C' act' x₀' hx₀' σ)) := by
  subst hC hx
  obtain rfl : act = act' := funext fun σ => funext fun hσ => eq_of_heq (hact σ hσ)
  exact IsEquivariantlyIsomorphic.of_eq rfl

end Abstract

section IdentityChart

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))

/-- **Vanishing stalk from the generic restriction.** On the identity chart of the end trait,
let `T` be an equivariant system of vanishing-cycles maps and `B` a complex whose special
restriction has zero stalk at the geometric closed point. If the restriction of `B` to the
punctured end trait is `C[1]`, then the degree `-1` stalk at the closed point of the vanishing
cycles of `B`, with the action of `T`, is equivariantly isomorphic to the generic stalk of `C`. -/
theorem vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction (e : FourierEnd)
    (T : VanishingCyclesMaps (endStrictRingHom k) f₀)
    (hT : T.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B ≅ C⟦(1 : ℤ)⟧)
    (hz : IsZero (L((rationalStrictChartPoint (f := f₀) (endClosedPoint k)
        (Category.comp_id _))^*⟦Λ⟧).obj
      (L(((traitNearbyModel (endStrictRingHom k) f₀).i)^*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k) f₀ B)))) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
          (rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f₀ B)
            (T.act Λ B) (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ))
      (endGenericStalkAction k ℓ e C) :=
  ((rationalStalk_isEquivariantlyIsomorphic_congr Λ
      (C := (chartVanishingTriangle Λ f₀ (strictChartPullback Λ (endStrictRingHom k) f₀ B)).obj₃)
      (C' := vanishingCycles Λ (ι := endStrictRingHom k) f₀ B) rfl (T.act Λ B) (T.act Λ B)
      (fun _ _ => HEq.rfl) (x₀ := endClosedPoint k)
      (x₀' := Spec.map (CommRingCat.ofHom (endResidue k))) rfl
      (Category.comp_id _) (Category.comp_id _) (-1)).symm.trans
    ((rationalStalk_isEquivariantlyIsomorphic_of_isIso Λ
      (chartVanishingTriangle Λ f₀ (strictChartPullback Λ (endStrictRingHom k) f₀ B)).obj₂
      (chartVanishingTriangle Λ f₀ (strictChartPullback Λ (endStrictRingHom k) f₀ B)).obj₃
      (nearbyCyclesTriangleAction Λ f₀ B) (T.act Λ B)
      (chartVanishingTriangle Λ f₀ (strictChartPullback Λ (endStrictRingHom k) f₀ B)).mor₂
      (endClosedPoint k) (Category.comp_id _)
      (isIso_pointMap_vanishingTriangle_mor₂ Λ B
        (rationalStrictChartPoint (f := f₀) (endClosedPoint k) (Category.comp_id _)) hz)
      (nearbyToVanishing_semilinear_of_isAction Λ B (T.act Λ B) (hT.1 Λ B)) (-1)).symm.trans
    ((rationalStalk_isEquivariantlyIsomorphic_congr Λ
      (C := (chartVanishingTriangle Λ f₀ (strictChartPullback Λ (endStrictRingHom k) f₀ B)).obj₂)
      (C' := chartNearbyCycles Λ (endStrictRingHom k) f₀ B) rfl
      (nearbyCyclesTriangleAction Λ f₀ B) (nearbyCyclesAction Λ f₀ B)
      (fun _ _ => HEq.rfl) (x₀ := endClosedPoint k) (x₀' := endClosedPoint k) rfl
      (Category.comp_id _) (Category.comp_id _) (-1)).trans
    (nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction k ℓ e B C c))))

end IdentityChart

section Geometry

variable (k : Type u) [Field k]

/-- The closed point of the end trait followed by the chart of the end is the origin. -/
theorem endClosedPoint_comp_endTraitToChart_eq_zeroSection (e : FourierEnd) :
    endClosedPoint k ≫ endTraitToChart k e =
      AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of k)) := by
  let r := (endResidue k).comp (endChartCoordinate k e)
  have hC : r.comp Polynomial.C = RingHom.id k := by
    ext c
    simp [r, endChartCoordinate, endResidue_endConstantHom]
  have hX : r Polynomial.X = 0 := by
    simp [r, endChartCoordinate, endResidue_endUniformizer]
  rw [endClosedPoint, endTraitToChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom r) ≫ (affineLine.isoSpecPolynomial k).inv = _
  refine (specMap_comp_isoSpecPolynomial_inv k (R := CommRingCat.of k) r).trans ?_
  rw [hC, hX, CommRingCat.ofHom_id, Spec.map_id]
  simp [AffineSpace.zeroSection]
  rfl

/-- The closed point of the finite target trait at `0` is the origin of the line. -/
theorem endClosedPoint_comp_finiteFourierTargetTrait_zero :
    endClosedPoint k ≫ finiteFourierTargetTrait k k (0 : k) = (fourierOrigin k).left := by
  rw [finiteFourierTargetTrait_origin]
  exact endClosedPoint_comp_endTraitToChart_eq_zeroSection k .dualZero

/-- The punctured trait at `0'` followed by the finite target trait at `0` is the map of the
punctured trait to the line. -/
theorem puncturedEndToTrait_dualZero_comp_finiteFourierTargetTrait :
    puncturedEndToTrait k .dualZero ≫ finiteFourierTargetTrait k k 0 =
      puncturedEndToLine k .dualZero := by
  have h : CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((endRing k).subtype.comp (endConstantHom k)) (endLineCoordinate k .dualZero)) =
      CommRingCat.ofHom (Polynomial.eval₂RingHom ((endConstantHom k).comp (algebraMap k k))
          (endConstantHom k 0 + endUniformizer k .dualZero)) ≫
        CommRingCat.ofHom (endRing k).subtype := by
    ext c <;> simp [endLineCoordinate, FourierEnd.coordinateExponent]
  simp only [puncturedEndToTrait, finiteFourierTargetTrait, puncturedEndToLine]
  rw [h, Spec.map_comp]
  exact (Category.assoc _ _ _).symm

end Geometry

section Kummer

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "jA" => fourierPuncturedInclusion k
local notation "JAmb" => rightDerivedLowerShriekOfCompactification Λ
  (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))
set_option quotPrecheck false in
local notation "KAmb" => fun χ => (DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)

/-- The shifted extension by zero `j_!K_χ[1]` of the Kummer line on `𝔾_m`, as a bounded
constructible complex on the line. -/
abbrev kummerExtensionShift (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Dᵇc((fourierLine k).left)⟦Λ⟧ :=
  (shiftFunctor _ (1 : ℤ)).obj
    ((boundedConstructibleLowerShriek ℓ jA).obj (boundedConstructibleKummerLine k ℓ n hζ₀ χ))

/-- The underlying complex of `kummerExtensionShift` is the shift of the ambient extension by
zero of the Kummer line. -/
def kummerExtensionShiftObjIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (kummerExtensionShift k ℓ n hζ₀ χ).obj ≅ (shiftFunctor _ (1 : ℤ)).obj ((JAmb).obj (KAmb χ)) :=
  let c := Compactification.ofIsOpenImmersion (puncturedLineInclusion k)
  let I := (boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι
  let K := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  (I.commShiftIso (1 : ℤ)).app ((boundedConstructibleLowerShriek ℓ jA).obj K) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      (I.mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
        (compactificationOverField jA) c).app K) ≪≫
      (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := jA) c).app K)

omit [Fintype k] in
private theorem fourierPuncturedInclusion_comp_lineStructure :
    jA ≫ fourierLineStructure k = puncturedLineStructure k :=
  Over.OverMorphism.ext rfl

/-- The Fourier transform of `j_!K_χ[1]` has zero fibre at the origin, for `χ ≠ 1`. -/
theorem isZero_kummerExtensionShift_fourier_origin (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (kummerExtensionShift k ℓ n hζ₀ χ))) := by
  let K := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  let J := boundedConstructibleLowerShriek ℓ jA
  let F := boundedConstructibleLowerShriek ℓ (fourierLineStructure k)
  have e : F.obj ((shiftFunctor _ (1 : ℤ)).obj (J.obj K)) ≅
      (shiftFunctor _ (1 : ℤ)).obj
        ((boundedConstructibleLowerShriek ℓ (puncturedLineStructure k)).obj K) :=
    (F.commShiftIso (1 : ℤ)).app (J.obj K) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
      ((boundedConstructibleLowerShriekComp_padicAlgCl ℓ jA (fourierLineStructure k)).symm.app K ≪≫
        eqToIso (congrArg (fun g ↦ (boundedConstructibleLowerShriek ℓ g).obj K)
          (fourierPuncturedInclusion_comp_lineStructure k)))
  have hz := isZero_arithmeticKummerCompactCohomology k ℓ n hζ₀ χ hχ
  exact ((shiftFunctor _ (1 : ℤ)).map_isZero ((shiftFunctor _ (1 : ℤ)).map_isZero hz)).of_iso
    (arithmeticFourierOriginFibreIso k ℓ ψ _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e)

/-- The pullback of the transform of `j_!K_χ[1]` to the finite target trait at `0` has zero
special stalk at the geometric closed point, for `χ ≠ 1`. -/
theorem isZero_kummerFourierTarget_special (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsZero (L((rationalStrictChartPoint (f := 𝟙 (Spec (.of (endRing k)))) (endClosedPoint k)
        (Category.comp_id _))^*⟦Λ⟧).obj
      (L(((traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).i)^*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
          (finiteFourierTargetComplex ℓ ψ (0 : k) (kummerExtensionShift k ℓ n hζ₀ χ))))) := by
  let M := (boundedConstructibleArithmeticFourier k ℓ ψ).obj (kummerExtensionShift k ℓ n hζ₀ χ)
  let y := rationalStrictChartPoint (f := 𝟙 (Spec (.of (endRing k)))) (endClosedPoint k)
    (Category.comp_id _)
  let i := (traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).i
  let p := strictChartProjection (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
  let b := finiteFourierTargetTrait k k (0 : k)
  let r := Spec.map (CommRingCat.ofHom (strictResidueBaseHom k))
  have hM : IsZero (L(((fourierOrigin k).left)^*⟦Λ⟧).obj M.obj) :=
    ((boundedConstructible _).ι.map_isZero
      (isZero_kummerExtensionShift_fourier_origin k ℓ n hζ₀ χ ψ hχ)).of_iso
      ((boundedConstructibleUpperStarCompatibility Λ ℓ (fourierOrigin k)).app M).symm
  have h : r ≫ (fourierOrigin k).left = y ≫ i ≫ p ≫ b :=
    (congrArg (r ≫ ·) (endClosedPoint_comp_finiteFourierTargetTrait_zero k).symm).trans
      (rationalStrictChartPoint_i_projection_assoc k (f := 𝟙 (Spec (.of (endRing k))))
        (endClosedPoint k) (Category.comp_id _) b).symm
  exact (L((r)^*⟦Λ⟧).map_isZero hM).of_iso
    ((L((y)^*⟦Λ⟧).mapIso (L((i)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarComp Λ p b).app M.obj).symm ≪≫
        ((leftDerivedUpperStarComp Λ i (p ≫ b)).app M.obj).symm) ≪≫
      ((leftDerivedUpperStarComp Λ y (i ≫ p ≫ b)).app M.obj).symm) ≪≫
      (leftDerivedUpperStarCompOfEq Λ h).app M.obj)

/-- `j_!K_{χ⁻¹}[1]` represents the Kummer character `K_χ(t)` at `(∞,0')`: its restriction to the
punctured trait at `∞` is `K_χ(t)[1]`. -/
def kummerInfinityRepresentative (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    LocalFourierRepresentative ℓ (kummerExtensionShift k ℓ n hζ₀ χ⁻¹)
      (endKummerSheaf k ℓ n hζ₀ .infinity χ) .infinityZero :=
  have hc : χ⁻¹ ^ FourierEnd.infinity.coordinateExponent = χ := by
    rw [show FourierEnd.infinity.coordinateExponent = -1 from rfl, zpow_neg_one, inv_inv]
  show L((puncturedEndToLine k .infinity)^*⟦Λ⟧).obj (kummerExtensionShift k ℓ n hζ₀ χ⁻¹).obj ≅
      (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ)) ⟦(1 : ℤ)⟧ from
  L((puncturedEndToLine k .infinity)^*⟦Λ⟧).mapIso (kummerExtensionShiftObjIso k ℓ n hζ₀ χ⁻¹) ≪≫
    (L((puncturedEndToLine k .infinity)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (puncturedEndExtensionIso k ℓ .infinity _ ≪≫
      endCoordinateKummerPullbackIso k ℓ n hζ₀ .infinity χ⁻¹ ≪≫
      eqToIso (congrArg (fun c => (lisseComplex ℓ (puncturedEnd k .infinity)
        (endKummerSheaf k ℓ n hζ₀ .infinity c)).obj) hc))

/-- The pullback to the punctured trait at `0'` of the transform of `j_!K_{χ⁻¹}[1]` is the shifted
Kummer–Gauss complex `(K_χ(t') ⊗ G(χ⁻¹, ψ))[1]`. -/
def kummerFourierTargetPuncturedIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    L((puncturedEndToTrait k .dualZero)^*⟦Λ⟧).obj
        (finiteFourierTargetComplex ℓ ψ (0 : k) (kummerExtensionShift k ℓ n hζ₀ χ⁻¹)) ≅
      (endKummerGaussComplex k ℓ n hζ₀ .dualZero χ χ⁻¹ ψ) ⟦(1 : ℤ)⟧ :=
  have hc : χ⁻¹⁻¹ ^ FourierEnd.dualZero.coordinateExponent = χ := by
    rw [show FourierEnd.dualZero.coordinateExponent = 1 from rfl, zpow_one, inv_inv]
  ((leftDerivedUpperStarCompOfEq Λ
      (puncturedEndToTrait_dualZero_comp_finiteFourierTargetTrait k)).app
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
        (kummerExtensionShift k ℓ n hζ₀ χ⁻¹)).obj).symm ≪≫
    L((puncturedEndToLine k .dualZero)^*⟦Λ⟧).mapIso
      ((boundedConstructibleArithmeticFourierCompatibility k ℓ ψ).app
          (kummerExtensionShift k ℓ n hζ₀ χ⁻¹) ≪≫
        (ambientArithmeticFourier k ℓ ψ).mapIso (kummerExtensionShiftObjIso k ℓ n hζ₀ χ⁻¹)) ≪≫
    arithmeticKummerFourierEndIso k ℓ n hζ₀ .dualZero χ⁻¹ ψ (inv_ne_one.mpr hχ) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (eqToIso (congrArg
      (fun c => endKummerGaussComplex k ℓ n hζ₀ .dualZero c χ⁻¹ ψ) hc))

/-- **Laumon (2.5.3.1)(ii) at `(∞,0')`, from the chart comparison and the finite cycles.** For a
nontrivial Kummer character `χ`, the degree-one nearby stalk defining `F^(∞,0')(K_χ(t))`, with its
arithmetic action, is equivariantly isomorphic to the generic stalk of `K_χ(t') ⊗ G(χ⁻¹, ψ)`,
assuming Laumon's Lemme (2.4.2.1) and Proposition (2.3.2.1). -/
theorem localFourierKummerInfinityZero_isEquivariantlyIsomorphic
    (hChart : LocalFourierChartComparisonStatement.{u})
    (hFin : FourierFiniteVanishingCyclesStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsEquivariantlyIsomorphic
      (localFourierNearbyStalkAction ℓ ψ .infinityZero
        (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ)))
      (endGenericStalkAction k ℓ .dualZero (endKummerGaussComplex k ℓ n hζ₀ .dualZero χ χ⁻¹ ψ)) := by
  obtain ⟨T, hT, h⟩ := localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative
    ℓ ψ hChart hFin (kummerExtensionShift k ℓ n hζ₀ χ⁻¹) (endKummerSheaf k ℓ n hζ₀ .infinity χ)
    (kummerInfinityRepresentative k ℓ n hζ₀ χ)
  exact h.trans ((rationalStalk_isEquivariantlyIsomorphic_congr Λ
    (C := finiteFourierTargetVanishingCycles ℓ ψ (0 : k) (kummerExtensionShift k ℓ n hζ₀ χ⁻¹))
    (C' := vanishingCycles Λ (ι := endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
      (finiteFourierTargetComplex ℓ ψ (0 : k) (kummerExtensionShift k ℓ n hζ₀ χ⁻¹))) rfl
    (T.act Λ (finiteFourierTargetComplex ℓ ψ (0 : k) (kummerExtensionShift k ℓ n hζ₀ χ⁻¹)))
    (T.act Λ (finiteFourierTargetComplex ℓ ψ (0 : k) (kummerExtensionShift k ℓ n hζ₀ χ⁻¹)))
    (fun _ _ => HEq.rfl) (x₀ := Spec.map (CommRingCat.ofHom (endResidue k)))
    (x₀' := Spec.map (CommRingCat.ofHom (endResidue k))) rfl
    (Category.comp_id _) (Category.comp_id _) (-1)).trans
    (vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction k ℓ .dualZero T
      hT.2.1 _ _ (kummerFourierTargetPuncturedIso k ℓ n hζ₀ χ ψ hχ)
      (isZero_kummerFourierTarget_special k ℓ n hζ₀ χ⁻¹ ψ (inv_ne_one.mpr hχ))))

end Kummer

end Langlands.Henniart.Laumon
