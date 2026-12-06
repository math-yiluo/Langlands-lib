import Langlands.Correspondence.Laumon.LocalFourierKummerInfinityZero
import Langlands.Correspondence.Laumon.FieldSectionsMonodromyNatural
import Langlands.Correspondence.Laumon.TraitNearbySectionsNatural
import Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromy
import Langlands.Correspondence.Laumon.PointUnitScalarProof
import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseInputs

/-!
# The generic monodromy and the nearby stalk at the origin through the generic fibre

For a bounded constructible complex `M` on the line, restricted to the henselian trait `S₀` at the
origin (`B = M|_{S₀}`), the generic monodromy of `(𝓗ⁿ M)|η₀` and the stalk at the closed point of
the nearby cycles `Ψ(B^nr)` on the identity chart are both identified with the morphisms
`Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic fibre (`FiniteTargetGenericSections`): the
generic monodromy by `genericToStrictGenericHom` and `fieldBaseChangeMonodromyHom`
(`finiteTargetGenericMonodromyHom`), the nearby stalk by `genericToNearbyStalkHom` and
`pointSectionsHomEquiv` (`finiteTargetGenericStalkHom`). Both maps are bijective (the second over
a finite field), additive, compatible with the multiplication by `c ∈ ℚ̄_ℓ` and with the Galois
actions. Hence `finiteTargetMonodromyEquiv`, a `ℚ̄_ℓ`-linear isomorphism from the generic
monodromy to the nearby stalk carrying the monodromy action to the arithmetic stalk action
(SGA 7 XIII (2.1.4); Laumon 1987, (2.3.2)).

A morphism `g : M ⟶ M'` acts on the morphisms on the geometric generic fibre by composition with
`Lε^* (g|_{S₀})^nr` (`finiteTargetGenericMap`), and `finiteTargetGenericMonodromyHom` carries this
composition to the stalk map of `(𝓗ⁿ g)|η₀` (`finiteTargetGenericMonodromyHom_comp_map`). The
module `FiniteTargetOriginMonodromyProof` proves the same for the nearby stalk and concludes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

/-! ### Naturality of linear equivalences from two parametrizations -/

variable {R H V N H' V' N' : Type*} [Semiring R] [Add H] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N] [Module R N] [Add H'] [AddCommMonoid V'] [Module R V'] [AddCommMonoid N']
  [Module R N']

/-- The linear equivalences `Φ ∘ Ψ⁻¹` and `Φ' ∘ Ψ'⁻¹` intertwine maps `ρ : V → V'` and
`α : N → N'` that correspond under the parametrizations to a common map `A : H → H'`. -/
theorem linearEquivOfBijectivePair_natural (s : R → H → H) (s' : R → H' → H') {Ψ : H → V}
    {Φ : H → N} {Ψ' : H' → V'} {Φ' : H' → N'}
    (hΨ : Function.Bijective Ψ) (hΦ : Function.Bijective Φ)
    (hΨa : ∀ w w', Ψ (w + w') = Ψ w + Ψ w') (hΦa : ∀ w w', Φ (w + w') = Φ w + Φ w')
    (hΨs : ∀ c w, Ψ (s c w) = c • Ψ w) (hΦs : ∀ c w, Φ (s c w) = c • Φ w)
    (hΨ' : Function.Bijective Ψ') (hΦ' : Function.Bijective Φ')
    (hΨa' : ∀ w w', Ψ' (w + w') = Ψ' w + Ψ' w') (hΦa' : ∀ w w', Φ' (w + w') = Φ' w + Φ' w')
    (hΨs' : ∀ c w, Ψ' (s' c w) = c • Ψ' w) (hΦs' : ∀ c w, Φ' (s' c w) = c • Φ' w)
    (A : H → H') (ρ : V → V') (α : N → N') (hΨA : ∀ w, Ψ' (A w) = ρ (Ψ w))
    (hΦA : ∀ w, Φ' (A w) = α (Φ w)) (v : V) :
    linearEquivOfBijectivePair s' hΨ' hΦ' hΨa' hΦa' hΨs' hΦs' (ρ v) =
      α (linearEquivOfBijectivePair s hΨ hΦ hΨa hΦa hΨs hΦs v) := by
  obtain ⟨w, rfl⟩ := hΨ.2 v
  rw [← hΨA, linearEquivOfBijectivePair_apply, linearEquivOfBijectivePair_apply, hΦA]

end Abstract

section Geometry

variable (k : Type u) [Field k]

/-- The punctured trait at the origin maps to the line through the henselian trait at the
origin. -/
theorem puncturedEndToTrait_zero_comp_finiteFourierTargetTrait :
    puncturedEndToTrait k .zero ≫ finiteFourierTargetTrait k k 0 = puncturedEndToLine k .zero :=
  puncturedEndToTrait_dualZero_comp_finiteFourierTargetTrait k

/-- The geometric generic point of the line at the origin factors through the strict henselian
trait at the origin. -/
theorem specFieldMap_comp_puncturedEndToLine_zero :
    specFieldMap (endField k) (endGenericClosure k) ≫ puncturedEndToLine k .zero =
      fourierStrictGenericPoint k ≫ fourierStrictTargetMap (finiteFourierTargetTrait k k (0 : k)) := by
  have hS : specFieldMap (endField k) (endGenericClosure k) ≫ puncturedEndToTrait k .zero =
      fourierStrictGenericPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  rw [← puncturedEndToTrait_zero_comp_finiteFourierTargetTrait k]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ finiteFourierTargetTrait k k 0) hS).trans (Category.assoc _ _ _))

end Geometry

section Origin

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "x₀" => finiteFourierTargetPoint k
local notation "b₀" => finiteFourierTargetTrait k k (0 : k)
set_option quotPrecheck false in
local notation "B₀[" M "]" => finiteTargetTraitComplex ℓ (0 : k) M
set_option quotPrecheck false in
local notation "G₀[" M ", " n "]" => (lineEndCohomologyFunctor k ℓ .zero n).obj M

/-- `Hⁿ` of the restriction of `M` to the punctured trait at the origin, as the module object of
the lisse sheaf `(𝓗ⁿ M)|η₀`. -/
def finiteTargetEndHomologyIso (M : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj (L((puncturedEndToLine k .zero)^*⟦Λℓ⟧).obj M.obj) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of (endField k)))).functor.obj (G₀[M, n]).obj :=
  homologyUpperStarAdicIso (puncturedEndToLine k .zero) n M.obj
    (curveCohomologySheaf ℓ (fourierLine k).left M n)
    ((adicSheafEquivCondensedMod ℓ (fourierLine k).left).counitIso.app
      ((DerivedCategory.homologyFunctor _ n).obj M.obj)).symm

/-- `finiteTargetEndHomologyIso` is natural in `M`. -/
theorem finiteTargetEndHomologyIso_naturality
    {M M' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧} (g : M ⟶ M') (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map
        (L((puncturedEndToLine k .zero)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map g)) ≫
        (finiteTargetEndHomologyIso ℓ M' n).hom =
      (finiteTargetEndHomologyIso ℓ M n).hom ≫
        (adicSheafEquivCondensedMod ℓ (Spec (.of (endField k)))).functor.map
          ((lineEndCohomologyFunctor k ℓ .zero n).map g).hom :=
  homologyUpperStarAdicIso_naturality (puncturedEndToLine k .zero) n
    ((boundedConstructible _).ι.map g)
    ((adicSheafEquivCondensedMod ℓ (fourierLine k).left).inverse.map
      ((DerivedCategory.homologyFunctor _ n).map ((boundedConstructible _).ι.map g)))
    _ _ ((adicSheafEquivCondensedMod ℓ (fourierLine k).left).counitIso.inv.naturality
      ((DerivedCategory.homologyFunctor _ n).map ((boundedConstructible _).ι.map g)))

variable (M : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)

/-- The morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic fibre of the identity chart,
for `B = M|_{S₀}` the restriction of `M` to the henselian trait at the origin. -/
abbrev FiniteTargetGenericSections (n : ℤ) : Type (u + 1) :=
  schemeSectionsUnit Λℓ (M₀).generic n ⟶ L(((M₀).ε)^*⟦Λℓ⟧).obj (strictChartPullback Λℓ ι₀ f₀ B₀[M])

/-- The multiplication by `c ∈ ℚ̄_ℓ` on `FiniteTargetGenericSections`: precomposition with the
multiplication by `c` on `Lπ^*(Λ[-n])`. -/
def finiteTargetGenericSmul (n : ℤ) (c : PadicAlgCl ℓ) (w : FiniteTargetGenericSections ℓ M n) :
    FiniteTargetGenericSections ℓ M n :=
  L((toSpecZ (M₀).generic)^*⟦Λℓ⟧).map ((shiftFunctor _ (-n)).map
    ((DerivedCategory.singleFunctor _ 0).map
      (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) ≫ w

/-- The arithmetic action of `σ` on `FiniteTargetGenericSections`: restriction along the
automorphism `g_σ` of the geometric generic fibre followed by the transport
`traitNearbyGenericTransport`. -/
def finiteTargetGenericAction (n : ℤ) (σ : Gal(endGenericClosure k/endField k))
    (w : FiniteTargetGenericSections ℓ M n) : FiniteTargetGenericSections ℓ M n :=
  schemeSectionsRestrict Λℓ
      (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).generic n w ≫
    traitNearbyGenericTransport Λℓ f₀ B₀[M] σ (strictRingGalois_comp_endStrictRingHom σ)

/-- From the geometric generic fibre to the generic monodromy at the origin. -/
def finiteTargetGenericMonodromyHom (n : ℤ) (w : FiniteTargetGenericSections ℓ M n) :
    fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G₀[M, n] :=
  fieldBaseChangeMonodromyHom ℓ (endField k) (endGenericClosure k) (puncturedEndToLine k .zero)
    (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n) (genericToStrictGenericHom Λℓ b₀ M.obj n w)

/-- From the geometric generic fibre to the nearby stalk. -/
def finiteTargetGenericStalkHom (n : ℤ) (w : FiniteTargetGenericSections ℓ M n) :
    (localFourierStalkScalars ℓ).obj (finiteTargetNearbyStalkCohomology ℓ (0 : k) M n) :=
  (pointSectionsHomEquiv Λℓ n (L((x₀)^*⟦Λℓ⟧).obj (chartNearbyCycles Λℓ ι₀ f₀ B₀[M]))).symm
    (genericToNearbyStalkHom Λℓ f₀ B₀[M] x₀ n w)

/-- `finiteTargetGenericMonodromyHom` is bijective: it is the composite of the bijections
`genericToStrictGenericHom` and `fieldBaseChangeMonodromyHom`. -/
theorem bijective_finiteTargetGenericMonodromyHom (n : ℤ) :
    Function.Bijective (finiteTargetGenericMonodromyHom ℓ M n) := by
  have h := (bijective_fieldBaseChangeMonodromyHom ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n)).comp (bijective_genericToStrictGenericHom Λℓ b₀ M.obj n)
  delta finiteTargetGenericMonodromyHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    fieldBaseChangeMonodromyHom, genericToStrictGenericHom] h

/-- Over a finite field, `finiteTargetGenericStalkHom` is bijective: it is the composite of the
bijection `genericToNearbyStalkHom` on the identity chart and the inverse of
`pointSectionsHomEquiv`. -/
theorem bijective_finiteTargetGenericStalkHom [Fintype k] (n : ℤ) :
    Function.Bijective (finiteTargetGenericStalkHom ℓ M n) := by
  have h := (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (chartNearbyCycles Λℓ ι₀ f₀ B₀[M]))).symm.bijective.comp
    (bijective_genericToNearbyStalkHom Λℓ B₀[M] n)
  delta finiteTargetGenericStalkHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

/-- `finiteTargetGenericMonodromyHom` is additive. -/
theorem finiteTargetGenericMonodromyHom_add (n : ℤ) (w w' : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericMonodromyHom ℓ M n (w + w') =
      finiteTargetGenericMonodromyHom ℓ M n w + finiteTargetGenericMonodromyHom ℓ M n w' := by
  have h₁ := genericToStrictGenericHom_add Λℓ b₀ M.obj n w w'
  have h₂ := fieldBaseChangeMonodromyHom_add ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n) (genericToStrictGenericHom Λℓ b₀ M.obj n w)
    (genericToStrictGenericHom Λℓ b₀ M.obj n w')
  have h := (congrArg (fieldBaseChangeMonodromyHom ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n)) h₁).trans h₂
  delta finiteTargetGenericMonodromyHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    fieldBaseChangeMonodromyHom, genericToStrictGenericHom] h

/-- `finiteTargetGenericStalkHom` is additive. -/
theorem finiteTargetGenericStalkHom_add (n : ℤ) (w w' : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericStalkHom ℓ M n (w + w') =
      finiteTargetGenericStalkHom ℓ M n w + finiteTargetGenericStalkHom ℓ M n w' := by
  have h₁ := genericToNearbyStalkHom_add Λℓ f₀ B₀[M] x₀ n w w'
  have h₂ := map_add (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (chartNearbyCycles Λℓ ι₀ f₀ B₀[M]))).symm
    (genericToNearbyStalkHom Λℓ f₀ B₀[M] x₀ n w) (genericToNearbyStalkHom Λℓ f₀ B₀[M] x₀ n w')
  have h := (congrArg (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (chartNearbyCycles Λℓ ι₀ f₀ B₀[M]))).symm h₁).trans h₂
  delta finiteTargetGenericStalkHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

/-- `finiteTargetGenericMonodromyHom` carries `finiteTargetGenericSmul c` to the multiplication
by `c`. -/
theorem finiteTargetGenericMonodromyHom_smul (n : ℤ) (c : PadicAlgCl ℓ)
    (w : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericMonodromyHom ℓ M n (finiteTargetGenericSmul ℓ M n c w) =
      c • finiteTargetGenericMonodromyHom ℓ M n w := by
  have h₁ := genericToStrictGenericHom_precomp Λℓ b₀ M.obj n
    ((shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
      (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) w
  have h₂ := fieldBaseChangeMonodromyHom_smul ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n) c (genericToStrictGenericHom Λℓ b₀ M.obj n w)
  have h := (congrArg (fieldBaseChangeMonodromyHom ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n)) h₁).trans h₂
  delta finiteTargetGenericMonodromyHom finiteTargetGenericSmul
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    fieldBaseChangeMonodromyHom, genericToStrictGenericHom] h

/-- `finiteTargetGenericStalkHom` carries `finiteTargetGenericSmul c` to the multiplication by
`c`. -/
theorem finiteTargetGenericStalkHom_smul (n : ℤ) (c : PadicAlgCl ℓ)
    (w : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericStalkHom ℓ M n (finiteTargetGenericSmul ℓ M n c w) =
      c • finiteTargetGenericStalkHom ℓ M n w := by
  have h₁ := genericToNearbyStalkHom_precomp Λℓ f₀ B₀[M] x₀ n
    ((shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
      (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) w
  have h₂ := pointSectionsHomEquiv_symm_precomp Λℓ n
    (L((x₀)^*⟦Λℓ⟧).obj (chartNearbyCycles Λℓ ι₀ f₀ B₀[M]))
    (Profinite.PadicAlgCl.constRingHom ℓ c) (genericToNearbyStalkHom Λℓ f₀ B₀[M] x₀ n w)
  have h := (congrArg (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (chartNearbyCycles Λℓ ι₀ f₀ B₀[M]))).symm h₁).trans h₂
  delta finiteTargetGenericStalkHom finiteTargetGenericSmul
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

/-- `finiteTargetGenericMonodromyHom` carries the arithmetic action `finiteTargetGenericAction σ`
to the monodromy action of `σ` on the field monodromy of `(𝓗ⁿ M)|η₀`. -/
theorem finiteTargetGenericMonodromyHom_action (n : ℤ) (σ : Gal(endGenericClosure k/endField k))
    (w : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericMonodromyHom ℓ M n (finiteTargetGenericAction ℓ M n σ w) =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G₀[M, n]).representation σ
        (finiteTargetGenericMonodromyHom ℓ M n w) := by
  have h₁ := genericToStrictGenericHom_action Λℓ b₀ M.obj σ n w
  have h₂ := fieldBaseChangeMonodromyHom_fieldMonodromy ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n) σ (fourierStrictGenericPoint_galois_target b₀ σ)
    (genericToStrictGenericHom Λℓ b₀ M.obj n w)
  have h := (congrArg (fieldBaseChangeMonodromyHom ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M.obj G₀[M, n] n
    (finiteTargetEndHomologyIso ℓ M n)) h₁).trans h₂
  delta finiteTargetGenericMonodromyHom finiteTargetGenericAction
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    fieldBaseChangeMonodromyHom, genericToStrictGenericHom] h

/-- `finiteTargetGenericStalkHom` carries the arithmetic action `finiteTargetGenericAction σ` to
the action of `σ` on the nearby stalk given by `rationalPointStalkAction` of
`nearbyCyclesAction`. -/
theorem finiteTargetGenericStalkHom_action (n : ℤ) (σ : Gal(endGenericClosure k/endField k))
    (w : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericStalkHom ℓ M n (finiteTargetGenericAction ℓ M n σ w) =
      ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λℓ (chartNearbyCycles Λℓ ι₀ f₀ B₀[M])
          (nearbyCyclesAction Λℓ f₀ B₀[M]) (Spec.map (CommRingCat.ofHom (endResidue k)))
          (Category.comp_id _) σ))).hom (finiteTargetGenericStalkHom ℓ M n w) := by
  have h := pointSectionsHomEquiv_symm_genericToNearbyStalkHom_action Λℓ f₀ B₀[M] x₀ σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois (f := f₀)
      (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) n w
  delta finiteTargetGenericStalkHom finiteTargetGenericAction
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

/-- The identification of the generic monodromy of `(𝓗ⁿ M)|η₀` with the nearby stalk at the
origin. -/
def finiteTargetMonodromyEquiv [Fintype k] (n : ℤ) :
    fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G₀[M, n] ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (finiteTargetNearbyStalkCohomology ℓ (0 : k) M n) :=
  linearEquivOfBijectivePair (finiteTargetGenericSmul ℓ M n)
    (bijective_finiteTargetGenericMonodromyHom ℓ M n)
    (bijective_finiteTargetGenericStalkHom ℓ M n)
    (finiteTargetGenericMonodromyHom_add ℓ M n) (finiteTargetGenericStalkHom_add ℓ M n)
    (finiteTargetGenericMonodromyHom_smul ℓ M n) (finiteTargetGenericStalkHom_smul ℓ M n)

/-- `finiteTargetMonodromyEquiv` carries the monodromy action to the arithmetic action on the
nearby stalk (`IsLocalFourierStalkIdentification`). -/
theorem isLocalFourierStalkIdentification_finiteTargetMonodromyEquiv [Fintype k] (n : ℤ) :
    IsLocalFourierStalkIdentification ℓ
      (fun σ => (DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λℓ (chartNearbyCycles Λℓ ι₀ f₀ B₀[M])
          (nearbyCyclesAction Λℓ f₀ B₀[M]) (Spec.map (CommRingCat.ofHom (endResidue k)))
          (Category.comp_id _) σ))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G₀[M, n])
      (finiteTargetMonodromyEquiv ℓ M n) := fun σ v =>
  linearEquivOfBijectivePair_intertwine _ _ _ _ _ _ _ (finiteTargetGenericAction ℓ M n σ) _ _
    (finiteTargetGenericMonodromyHom_action ℓ M n σ)
    (finiteTargetGenericStalkHom_action ℓ M n σ) v

variable {M} {M' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}

/-- The action of `g : M ⟶ M'` on the morphisms on the geometric generic fibre: composition with
`Lε^* (g|_{S₀})^nr`. -/
def finiteTargetGenericMap (g : M ⟶ M') (n : ℤ) (w : FiniteTargetGenericSections ℓ M n) :
    FiniteTargetGenericSections ℓ M' n :=
  w ≫ L(((M₀).ε)^*⟦Λℓ⟧).map (L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧).map
    (L((b₀)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map g)))

/-- **Naturality of the generic monodromy.** `finiteTargetGenericMonodromyHom` carries the action
of `g` on the geometric generic fibre to the stalk map of `(𝓗ⁿ g)|η₀`. -/
theorem finiteTargetGenericMonodromyHom_comp_map (g : M ⟶ M') (n : ℤ)
    (w : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericMonodromyHom ℓ M' n (finiteTargetGenericMap ℓ g n w) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k)
        ((lineEndCohomologyFunctor k ℓ .zero n).map g) (finiteTargetGenericMonodromyHom ℓ M n w) := by
  have h₁ := genericToStrictGenericHom_comp_map Λℓ b₀ ((boundedConstructible _).ι.map g) n w
  have h₂ := fieldBaseChangeMonodromyHom_comp_map ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k)
    ((boundedConstructible _).ι.map g) ((lineEndCohomologyFunctor k ℓ .zero n).map g) n
    (finiteTargetEndHomologyIso ℓ M n) (finiteTargetEndHomologyIso ℓ M' n)
    (finiteTargetEndHomologyIso_naturality ℓ g n) (genericToStrictGenericHom Λℓ b₀ M.obj n w)
  have h := (congrArg (fieldBaseChangeMonodromyHom ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .zero) (specFieldMap_comp_puncturedEndToLine_zero k) M'.obj G₀[M', n] n
    (finiteTargetEndHomologyIso ℓ M' n)) h₁).trans h₂
  delta finiteTargetGenericMonodromyHom finiteTargetGenericMap
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    fieldBaseChangeMonodromyHom, genericToStrictGenericHom] h

end Origin

end Langlands.Henniart.Laumon
