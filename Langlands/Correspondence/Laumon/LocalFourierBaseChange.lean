import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.StrictTraitBaseChange
import Langlands.Correspondence.Laumon.UnramifiedLines
import WeilConjectures.TraceFormula.Specialization.NearbyCyclesTateTwist
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Monoidal
import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Shift
import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import Langlands.Correspondence.Laumon.FourierFiniteBaseChange

/-!
# Base change of the local Fourier transforms

The local Fourier transforms commute with finite constant base change of the target trait. The
pullback of the local kernel to the changed chart is the local kernel over the extended constants
with the character `ψ ∘ Tr`. On the common strict target the vanishing cycles are compared by the
base change of the vanishing-cycles triangle. The comparison of stalks at the closed pair is
natural in the input and restricts the arithmetic action to the open subgroup over the extended
generic field. The transforms commute with simultaneous negation of the coordinates. Nearby
cycles, vanishing cycles and the transforms commute with twisting by a line pulled back from
`Spec k`, equivariantly, compatibly with specialization and with the coefficient changes.
Laumon (1987), (2.4.2.3), (2.5.2) and (2.5.6), printed pp. 163–169; SGA 7 XIII (2.1.1);
Henniart (1988), §4.3.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section General

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] (r : A₀ →+* A₁)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀)) (ι₀ : A₀ →+* endStrictRing k)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

/-- A morphism from the pullback of the vanishing-cycles triangle of `B` along the map of strict
special fibres to the vanishing-cycles triangle of the pullback of `B` to the changed chart. -/
abbrev ChartBaseChangeExchange :=
  (L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧)).mapTriangle.obj
      (chartVanishingTriangle Λ (ι := ι₀) f (strictChartPullback Λ ι₀ f B)) ⟶
    chartVanishingTriangle Λ (ι := ι₁) (chartBaseChangeMap r f)
      (strictChartPullback Λ ι₁ (chartBaseChangeMap r f) (chartBaseChangePullback r f Λ B))

/-- The base change of the vanishing-cycles triangle: its first two components are the
comparisons of special restrictions and of nearby cycles of `StrictTraitBaseChange`, and its
third component is invertible. -/
def IsChartBaseChangeExchange (t : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B) : Prop :=
  t.hom₁ = strictChartBaseChangeSpecialRestriction r f ι₀ ι₁ h Λ B ∧
    t.hom₂ = strictChartBaseChangeNearby r f ι₀ ι₁ h Λ B ∧ IsIso t.hom₃

/-- The map of stalks from a geometric point `x₀` of the strict special fibre to a geometric point
`x₁` over it on the changed chart, induced by the third component of the base change of the
triangle. -/
def chartBaseChangeStalkMap (t : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B)
    {x₀ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₀ f}
    (x₁ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₁ (chartBaseChangeMap r f))
    (hx : x₁ ≫ strictChartBaseChangeSpecial r f ι₀ ι₁ h = x₀) :
    L((x₀)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι₀) f B) ⟶
      L((x₁)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι₁) (chartBaseChangeMap r f)
        (chartBaseChangePullback r f Λ B)) :=
  (leftDerivedUpperStarCompOfEq Λ hx).hom.app _ ≫ L((x₁)^*⟦Λ⟧).map t.hom₃

/-- The comparison of stalk complexes from `Φ(B)` at `x₀` to `Φ(B₁)` at `x₁` for a map
`e : B|_{X₁} ⟶ B₁` on the changed chart: the stalk map of the base change of the triangle,
followed by the map of vanishing cycles of `e` of a family of maps `S₁` on the changed chart. -/
def chartBaseChangeTransformMap (t : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B)
    (S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f))
    {B₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
      (condensedRingObj Λ (chartBaseChange r f)))}
    (e : chartBaseChangePullback r f Λ B ⟶ B₁)
    {x₀ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₀ f}
    (x₁ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₁ (chartBaseChangeMap r f))
    (hx : x₁ ≫ strictChartBaseChangeSpecial r f ι₀ ι₁ h = x₀) :
    pointStalkComplex Λ f (vanishingCycles Λ (ι := ι₀) f B) x₀ ⟶
      pointStalkComplex Λ (chartBaseChangeMap r f)
        (vanishingCycles Λ (ι := ι₁) (chartBaseChangeMap r f) B₁) x₁ :=
  pointComplexMap Λ (chartBaseChangeStalkMap r f ι₀ ι₁ h Λ B t x₁ hx ≫
    L((x₁)^*⟦Λ⟧).map (S₁.map Λ
      (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map e)))

end General

section RationalBaseChange

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] (r : endRing k →+* A₁)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = endStrictRingHom k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Base change of the vanishing cycles of a functorial family of complexes on a chart over the
end trait to a chart over `Spec A₁` with the same strict target. The family `B` on `X` and the
family `B₁` on the changed chart are indexed by the same category. Fix a compatible system `S₀`
on the original chart and a rational point `x₀` of its special fibre. Then:
* the pullback of `B` to the changed chart is naturally isomorphic to `B₁` by some `κ`;
* there is a compatible system `S₁` on the changed chart such that, for every member, the base
  change of the vanishing-cycles triangle has the comparisons of `StrictTraitBaseChange` as
  first two components and an invertible third component;
* at every geometric point `x₁` over the lift of `x₀`, the induced comparison of stalk complexes
  from `Φ(B i)` to `Φ(B₁ i)`, through `κ`, is an isomorphism;
* this comparison is natural in `i`;
* it intertwines the actions of the elements of the arithmetic Galois group that fix the
  inclusion `ι₁`. -/
def IsChartRationalBaseChange {I : Type*} [Category I]
    (B : I ⥤ DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (B₁ : I ⥤ DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
      (condensedRingObj Λ (chartBaseChange r f))))
    (S₀ : VanishingCyclesMaps (endStrictRingHom k) f) (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) : Prop :=
  ∃ κ : B ⋙ L((chartBaseChangeProjection r f)^*⟦Λ⟧) ≅ B₁,
  ∃ S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f), S₁.IsSystem ∧
    ∃ t : ∀ i : I, ChartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ (B.obj i),
      (∀ i : I, IsChartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ (B.obj i) (t i)) ∧
      ∀ (x₁ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₁ (chartBaseChangeMap r f))
        (hx : x₁ ≫ strictChartBaseChangeSpecial r f (endStrictRingHom k) ι₁ h =
          rationalStrictChartPoint x₀ hx₀),
        (∀ i : I, IsIso (chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
          (t i) S₁ (κ.hom.app i) x₁ hx)) ∧
        (∀ {i j : I} (g : i ⟶ j),
          pointComplexMap Λ (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map
              (S₀.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map
                (B.map g)))) ≫
            chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj j)
              (t j) S₁ (κ.hom.app j) x₁ hx =
          chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
              (t i) S₁ (κ.hom.app i) x₁ hx ≫
            pointComplexMap Λ (L((x₁)^*⟦Λ⟧).map
              (S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map
                (B₁.map g))))) ∧
        ∀ (i : I) (σ : Gal(endGenericClosure k/endField k))
          (h₁ : (strictRingGalois σ).comp ι₁ = ι₁)
          (hx₁ : x₁ ≫ strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁ =
            Spec.map (CommRingCat.ofHom
              (strictResidueGalois σ : strictResidueRing k →+* strictResidueRing k)) ≫ x₁),
          rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f (B.obj i))
              (S₀.act Λ (B.obj i)) x₀ hx₀ σ ≫
            chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
              (t i) S₁ (κ.hom.app i) x₁ hx =
          chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
              (t i) S₁ (κ.hom.app i) x₁ hx ≫
            pointStalkAction Λ (chartBaseChangeMap r f)
              (vanishingCycles Λ (ι := ι₁) (chartBaseChangeMap r f) (B₁.obj i))
              (S₁.act Λ (B₁.obj i)) x₁ σ h₁ (strictResidueGalois σ) hx₁

end RationalBaseChange

section ExtendedConstants

variable (k : Type u) [Field k] (k₁ : Subfield (endGenericClosure k))

/-- The open `U_φ ×_X X₁` of the chart `X₁ = (T ×_k T') ×_{T'} T'₁` changed to the trait `T'₁`
of the extended constants. -/
abbrev LocalFourierPhase.changedDomain (φ : LocalFourierPhase) : Scheme.{u} :=
  pullback (φ.inclusion k)
    (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k))

/-- The inclusion `U_φ ×_X X₁ ↪ X₁`. -/
def LocalFourierPhase.changedInclusion (φ : LocalFourierPhase) :
    φ.changedDomain k k₁ ⟶ chartBaseChange (constantExtensionMap k₁) (localFourierChart k) :=
  pullback.snd _ _

instance (φ : LocalFourierPhase) : IsOpenImmersion (φ.changedInclusion k k₁) :=
  inferInstanceAs (IsOpenImmersion (pullback.snd (φ.inclusion k)
    (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k))))

variable [Algebra k k₁] (hk₁ : k₁ ≤ endConstants k)

/-- The coordinates of the phase `φ` over the extended constants: a morphism
`p₁ : U_φ ×_X X₁ ⟶ 𝔸¹_{k₁} × 𝔸¹_{k₁}` over the coordinates `planeMap` of the phase through
the change of constants of the plane, and over `Spec k₁` through the extended constants
`k₁ ⊂ R₁` of the changed chart. -/
def IsLocalFourierChangedPlaneMap (φ : LocalFourierPhase)
    (p₁ : φ.changedDomain k k₁ ⟶ (fourierPlane k₁).left) : Prop :=
  p₁ ≫ fourierPlaneBaseChange k k₁ = pullback.fst _ _ ≫ φ.planeMap k ∧
    p₁ ≫ (fourierPlane k₁).hom = φ.changedInclusion k k₁ ≫
      chartBaseChangeMap (constantExtensionMap k₁) (localFourierChart k) ≫
        Spec.map (CommRingCat.ofHom (constantExtensionConstantsHom k₁ hk₁))

variable {k} [Fintype k₁] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k₁ ≠ ℓ)]

/-- The local Fourier kernel over the extended constants on the changed chart, with character
`ψ₁` and coordinates `p₁`: extend the input on `η` by zero to `T`, pull it back to
`U_φ ×_X X₁`, tensor it there with the pullback of `Lψ₁(xx')` on the plane over `k₁`, and
extend by zero to `X₁`. -/
def localFourierChangedKernel (ψ₁ : AddChar k₁ (PadicAlgCl ℓ)) (φ : LocalFourierPhase)
    (p₁ : φ.changedDomain k k₁ ⟶ (fourierPlane k₁).left) :
    DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (puncturedEnd k .zero)) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (puncturedEnd k .zero))) ⥤
      DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology
          (chartBaseChange (constantExtensionMap k₁) (localFourierChart k))) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
          (chartBaseChange (constantExtensionMap k₁) (localFourierChart k)))) :=
  D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧) ⋙
    L((φ.changedInclusion k k₁ ≫
      chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k) ≫
        localFourierSource k)^*⟦Profinite.padicAlgClRingObj ℓ⟧) ⋙
    tensorRight (L((p₁)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (arithmeticFourierKernel k₁ ℓ ψ₁).obj) ⋙
    D((φ.changedInclusion k k₁)_!open⟦Profinite.padicAlgClRingObj ℓ⟧)

end ExtendedConstants

/-- Laumon (2.5.2), printed p. 165: the local Fourier transforms commute with finite constant
base change of the target trait inside the fixed geometric constants. Let `k ⊂ k₁` be the
extended constants, `ψ₁ = ψ ∘ Tr_{k₁/k}` and `p₁` the coordinates of the phase over `k₁` (they
exist). The pullback of the local kernel of `C` to the changed chart is naturally isomorphic to
the local kernel over `k₁` built from `C` with `ψ₁` and `p₁`. The comparison of vanishing cycles
comes from the base change of the vanishing-cycles triangles on the common strict target. At
the closed pair it is an isomorphism of stalk complexes, natural in the input. It restricts the
arithmetic action to the elements fixing the extended trait. -/
def LocalFourierConstantBaseChangeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (k₁ : Subfield (endGenericClosure k)) [Fintype k₁]
    [Fact (ringChar k₁ ≠ ℓ)] [Algebra k k₁] (hk₁ : k₁ ≤ endConstants k),
    (∀ c : k, ((algebraMap k k₁ c : k₁) : endGenericClosure k) = endConstantsHom k c) →
    ∃ T : LocalFourierSystem k, ∀ φ : LocalFourierPhase,
      (∃ p₁ : φ.changedDomain k k₁ ⟶ (fourierPlane k₁).left,
        IsLocalFourierChangedPlaneMap k k₁ hk₁ φ p₁) ∧
      ∀ p₁ : φ.changedDomain k k₁ ⟶ (fourierPlane k₁).left,
        IsLocalFourierChangedPlaneMap k k₁ hk₁ φ p₁ →
        IsChartRationalBaseChange (constantExtensionMap k₁) (constantExtensionRing k₁).subtype
          (constantExtensionMap_comp k₁) (localFourierChart k) (Profinite.padicAlgClRingObj ℓ)
          (localFourierKernel ℓ ψ φ)
          (localFourierChangedKernel k₁ ℓ
            (ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom) φ p₁)
          T.1 (localFourierClosedPoint k) (localFourierClosedPoint_chart k)

section SpecialTransport

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

/-- The transport of stalk coefficient complexes along an endomorphism `s` of the strict special
fibre and a map `m : L s^* C ⟶ C'`, at a point `x` with `x ≫ s = e ≫ x` for an endomorphism
`e` of the point. It is formed as `pointStalkTransport` is: pull back along `e`, identify
`Le^* Lx^* = Lx^* Ls^*`, and apply `m`. -/
def specialStalkTransport
    (s : strictChartSpecial (endStrictRingHom k) f ⟶ strictChartSpecial (endStrictRingHom k) f)
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
    (m : L((s)^*⟦Λ⟧).obj C ⟶ C')
    {F : Type u} {_ : CommRing F} (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (e : Spec (.of F) ⟶ Spec (.of F)) (hx : x ≫ s = e ≫ x) :
    pointStalkComplex Λ f C x ⟶ pointStalkComplex Λ f C' x :=
  let transport : L((e)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C) ⟶
      L((x)^*⟦Λ⟧).obj C' :=
    (leftDerivedUpperStarComp Λ (e) x).inv.app _ ≫
      eqToHom (congrArg
        (fun y : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f => (L((y)^*⟦Λ⟧)).obj C)
        hx.symm) ≫
      (leftDerivedUpperStarComp Λ x s).hom.app _ ≫ L((x)^*⟦Λ⟧).map m
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (e))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
        L((e)^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x)^*⟦Λ⟧).obj C)) ≫
        transport))

end SpecialTransport

section TraitEndomorphism

/-- Commutation of `Spec` of a square of ring homomorphisms. -/
private theorem spec_map_comm {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] {a : R →+* S} {b : S →+* S'} {c : R →+* R'} {d : R' →+* S'}
    (h : b.comp a = d.comp c) :
    Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom c) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

variable {k : Type u} [Field k] (ν : endRing k →+* endRing k)
  (νs : endStrictRing k →+* endStrictRing k)
  (νK : endUnramifiedField k →+* endUnramifiedField k)
  (νΩ : endGenericClosure k →+* endGenericClosure k)
  (τ : strictResidueRing k →+* strictResidueRing k)
  (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν)
  (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
  (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
  (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (g : X ⟶ X)
  (hg : g ≫ f = f ≫ Spec.map (CommRingCat.ofHom ν))

/-- The endomorphism `g × Spec νs` of the strict chart. -/
def traitEndStrictChart :
    strictChart (endStrictRingHom k) f ⟶ strictChart (endStrictRingHom k) f :=
  pullback.map f (Spec.map (CommRingCat.ofHom (endStrictRingHom k))) f
    (Spec.map (CommRingCat.ofHom (endStrictRingHom k))) g
    (Spec.map (CommRingCat.ofHom νs)) (Spec.map (CommRingCat.ofHom ν)) hg.symm
    (spec_map_comm hs.symm)

theorem traitEndStrictChart_projection :
    traitEndStrictChart ν νs hs f g hg ≫ strictChartProjection (endStrictRingHom k) f =
      strictChartProjection (endStrictRingHom k) f ≫ g :=
  pullback.lift_fst _ _ _

/-- The induced endomorphism of the strict special fibre, over `Spec τ`. -/
def traitEndSpecial :
    strictChartSpecial (endStrictRingHom k) f ⟶ strictChartSpecial (endStrictRingHom k) f :=
  pullback.map (strictChartStructure (endStrictRingHom k) f) (strictTraitSpecialPoint k)
    (strictChartStructure (endStrictRingHom k) f)
    (strictTraitSpecialPoint k) (traitEndStrictChart ν νs hs f g hg)
    (Spec.map (CommRingCat.ofHom τ)) (Spec.map (CommRingCat.ofHom νs))
    (pullback.lift_snd _ _ _).symm (spec_map_comm hτ.symm)

/-- The induced endomorphism of the generic fibre over `K^nr`, over `Spec νK`. -/
def traitEndGeneric :
    strictChartGeneric (endStrictRingHom k) f ⟶ strictChartGeneric (endStrictRingHom k) f :=
  pullback.map (strictChartStructure (endStrictRingHom k) f) (strictTraitGenericPoint k)
    (strictChartStructure (endStrictRingHom k) f)
    (strictTraitGenericPoint k) (traitEndStrictChart ν νs hs f g hg)
    (Spec.map (CommRingCat.ofHom νK)) (Spec.map (CommRingCat.ofHom νs))
    (pullback.lift_snd _ _ _).symm (spec_map_comm hK.symm)

/-- The induced endomorphism of the geometric generic fibre, over `Spec νΩ`. -/
def traitEndGeometricGeneric :
    traitNearbyGeneric (endStrictRingHom k) f ⟶ traitNearbyGeneric (endStrictRingHom k) f :=
  pullback.map (strictChartGenericPoint (endStrictRingHom k) f)
    (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))
    (strictChartGenericPoint (endStrictRingHom k) f)
    (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))
    (traitEndGeneric ν νs νK hs hK f g hg) (Spec.map (CommRingCat.ofHom νΩ))
    (Spec.map (CommRingCat.ofHom νK)) (pullback.lift_snd _ _ _).symm (spec_map_comm hΩ.symm)

theorem traitEndGeometricGeneric_comm :
    traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg ≫
        (traitNearbyModel (endStrictRingHom k) f).j =
      (traitNearbyModel (endStrictRingHom k) f).j ≫ traitEndStrictChart ν νs hs f g hg := by
  have h₁ : traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg ≫
      pullback.fst (strictChartGenericPoint (endStrictRingHom k) f)
        (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) =
      pullback.fst _ _ ≫ traitEndGeneric ν νs νK hs hK f g hg :=
    pullback.lift_fst _ _ _
  have h₂ : traitEndGeneric ν νs νK hs hK f g hg ≫
      pullback.fst (strictChartStructure (endStrictRingHom k) f) (strictTraitGenericPoint k) =
      pullback.fst _ _ ≫ traitEndStrictChart ν νs hs f g hg :=
    pullback.lift_fst _ _ _
  change traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg ≫
      (pullback.fst (strictChartGenericPoint (endStrictRingHom k) f)
          (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        pullback.fst (strictChartStructure (endStrictRingHom k) f) (strictTraitGenericPoint k)) =
    (pullback.fst (strictChartGenericPoint (endStrictRingHom k) f)
          (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        pullback.fst (strictChartStructure (endStrictRingHom k) f) (strictTraitGenericPoint k)) ≫
      traitEndStrictChart ν νs hs f g hg
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- The endomorphism of the nearby-cycles model of the chart induced by the ring maps and `g`. -/
def traitEndModelHom :
    (traitNearbyModel (endStrictRingHom k) f).Hom (traitNearbyModel (endStrictRingHom k) f)
      (traitEndStrictChart ν νs hs f g hg) (traitEndSpecial ν νs τ hs hτ f g hg) where
  total := traitEndStrictChart ν νs hs f g hg
  generic := traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg
  comm_j := traitEndGeometricGeneric_comm ν νs νK νΩ hs hK hΩ f g hg
  comm_i := pullback.lift_fst _ _ _
  comm_ε := traitEndGeometricGeneric_comm ν νs νK νΩ hs hK hΩ f g hg

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

/-- The identification `L(g × Spec νs)^* B^nr ≅ (Lg^* B)^nr`. -/
def traitEndInputIso :
    L((traitEndStrictChart ν νs hs f g hg)^*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k) f B) ≅
      strictChartPullback Λ (endStrictRingHom k) f (L((g)^*⟦Λ⟧).obj B) :=
  (leftDerivedUpperStarCompOfEq Λ (traitEndStrictChart_projection ν νs hs f g hg)).symm.app B ≪≫
    (leftDerivedUpperStarComp Λ (strictChartProjection (endStrictRingHom k) f) g).app B

/-- A morphism from the pullback of the vanishing-cycles triangle of `B` along the endomorphism of
the special fibre to the vanishing-cycles triangle of `Lg^* B`. -/
abbrev TraitEndExchange :=
  (L((traitEndSpecial ν νs τ hs hτ f g hg)^*⟦Λ⟧)).mapTriangle.obj
      (chartVanishingTriangle Λ (ι := endStrictRingHom k) f
        (strictChartPullback Λ (endStrictRingHom k) f B)) ⟶
    chartVanishingTriangle Λ (ι := endStrictRingHom k) f
      (strictChartPullback Λ (endStrictRingHom k) f (L((g)^*⟦Λ⟧).obj B))

/-- The exchange of vanishing-cycles triangles along the model endomorphism: its first two
components are the special-fibre pullback comparison and the nearby-cycles pullback exchange,
followed by the input identification, and its third component is invertible. -/
def IsTraitEndExchange (t : TraitEndExchange ν νs τ hs hτ f g hg Λ B) : Prop :=
  t.hom₁ = (pullbackSquareComparison Λ
        (traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).commSq_i).hom.app
        (strictChartPullback Λ (endStrictRingHom k) f B) ≫
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map
        (traitEndInputIso ν νs hs f g hg Λ B).hom ∧
    t.hom₂ = ((traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).pullbackExchange Λ).app
        (strictChartPullback Λ (endStrictRingHom k) f B) ≫
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).map
        (traitEndInputIso ν νs hs f g hg Λ B).hom ∧
    IsIso t.hom₃

/-- The third component of an exchange, as a map of vanishing cycles. -/
def traitEndThird (t : TraitEndExchange ν νs τ hs hτ f g hg Λ B) :
    L((traitEndSpecial ν νs τ hs hτ f g hg)^*⟦Λ⟧).obj
        (vanishingCycles Λ (ι := endStrictRingHom k) f B) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f (L((g)^*⟦Λ⟧).obj B) :=
  t.hom₃

end TraitEndomorphism

section Reflection

variable {k : Type u} [Field k] (ν : endRing k →+* endRing k)
  (νs : endStrictRing k →+* endStrictRing k)
  (νK : endUnramifiedField k →+* endUnramifiedField k)
  (νΩ : endGenericClosure k →+* endGenericClosure k)
  (τ : strictResidueRing k →+* strictResidueRing k)
  (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν)
  (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
  (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
  (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (g : X ⟶ X)
  (hg : g ≫ f = f ≫ Spec.map (CommRingCat.ofHom ν))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Transport of the vanishing cycles along an endomorphism of a chart over the end trait, for a
family of pairs of complexes `B i`, `B' i` with identifications `Lg^* (B i) ≅ B' i`. For every
member, the exchange of vanishing-cycles triangles along the model endomorphism has the canonical
first two components and an invertible third component. Let `x` be a geometric point of the
strict special fibre with `x ≫ s = Spec τ ≫ x` for the induced endomorphism `s`. The transport of
stalk complexes at `x`, through that third component and the map of vanishing cycles of the
identification, is an isomorphism. If `σ' ∘ νΩ = νΩ ∘ σ` and both act at `x`, it intertwines the
action of `σ` on the first stalk with the action of `σ'` on the second. -/
def IsChartTraitTransport (S : VanishingCyclesMaps (endStrictRingHom k) f) {I : Type*}
    (B B' : I → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (κ : ∀ i, L((g)^*⟦Λ⟧).obj (B i) ≅ B' i) : Prop :=
  ∀ i : I, ∃ t : TraitEndExchange ν νs τ hs hτ f g hg Λ (B i),
    IsTraitEndExchange ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ (B i) t ∧
    ∀ (x : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial (endStrictRingHom k) f)
      (hx : x ≫ traitEndSpecial ν νs τ hs hτ f g hg = Spec.map (CommRingCat.ofHom τ) ≫ x),
      let m := specialStalkTransport Λ f (traitEndSpecial ν νs τ hs hτ f g hg)
        (C := vanishingCycles Λ (ι := endStrictRingHom k) f (B i))
        (C' := vanishingCycles Λ (ι := endStrictRingHom k) f (B' i))
        (traitEndThird ν νs τ hs hτ f g hg Λ (B i) t ≫
          S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map (κ i).hom))
        x (Spec.map (CommRingCat.ofHom τ)) hx
      IsIso m ∧
        ∀ (σ σ' : Gal(endGenericClosure k/endField k)),
          σ'.toRingHom.comp νΩ = νΩ.comp σ.toRingHom →
          ∀ (hσ : x ≫ strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) =
              Spec.map (CommRingCat.ofHom
                (strictResidueGalois σ : strictResidueRing k →+* strictResidueRing k)) ≫ x)
            (hσ' : x ≫ strictChartSpecialGalois f σ' (strictRingGalois_comp_endStrictRingHom σ') =
              Spec.map (CommRingCat.ofHom
                (strictResidueGalois σ' : strictResidueRing k →+* strictResidueRing k)) ≫ x),
          pointStalkAction Λ f (vanishingCycles Λ (ι := endStrictRingHom k) f (B i))
              (S.act Λ (B i)) x σ (strictRingGalois_comp_endStrictRingHom σ)
              (strictResidueGalois σ) hσ ≫ m =
            m ≫ pointStalkAction Λ f (vanishingCycles Λ (ι := endStrictRingHom k) f (B' i))
              (S.act Λ (B' i)) x σ' (strictRingGalois_comp_endStrictRingHom σ')
              (strictResidueGalois σ') hσ'

end Reflection

section Negation

variable (k : Type u) [Field k]

/-- The automorphism `ν × ν` of `T ×_k T'` induced by an automorphism `ν` of the end ring fixing
the constants. -/
def localFourierProductMap (ν : endRing k →+* endRing k)
    (hν : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c) :
    localFourierProduct k ⟶ localFourierProduct k :=
  have h : endTraitBase k ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom ν) ≫ endTraitBase k := by
    rw [Category.comp_id, endTraitBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact (RingHom.ext hν).symm
  pullback.map (endTraitBase k) (endTraitBase k) (endTraitBase k) (endTraitBase k)
    (Spec.map (CommRingCat.ofHom ν)) (Spec.map (CommRingCat.ofHom ν)) (𝟙 _) h h

theorem localFourierProductMap_chart (ν : endRing k →+* endRing k)
    (hν : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c) :
    localFourierProductMap k ν hν ≫ localFourierChart k =
      localFourierChart k ≫ Spec.map (CommRingCat.ofHom ν) :=
  pullback.lift_snd _ _ _

end Negation

/-- Simultaneous negation of the two coordinates (Laumon (2.4.2.1)–(2.4.2.3), the kernels being
invariant under `(x, x') ↦ (−x, −x')`). Let `ν` be the automorphism `t ↦ −t` of the end ring over
`k`, `νF` its extension to the end field, and `νs`, `νK`, `νΩ`, `τ` compatible extensions to the
strict ring, its fraction field, the separable generic closure and the strict residue ring. For
each phase there is a natural identification of the pullback of the local kernel along `ν × ν`
with the local kernel of the pullback along `Spec νF`. The transport of the vanishing cycles of
the kernels along `ν × ν` is an isomorphism at the closed pair. It intertwines `σ` on `F(V)` with
`σ'` on `F(νF^* V)` whenever `σ' ∘ νΩ = νΩ ∘ σ`. -/
def LocalFourierReflectionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (ν : endRing k ≃+* endRing k)
    (hνc : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c),
    ν (endUniformizer k .zero) = -endUniformizer k .zero →
    ∀ (νF : endField k ≃+* endField k), (∀ r : endRing k, νF r = ν r) →
    ∀ (νs : endStrictRing k →+* endStrictRing k)
      (νK : endUnramifiedField k →+* endUnramifiedField k)
      (νΩ : endGenericClosure k →+* endGenericClosure k)
      (τ : strictResidueRing k →+* strictResidueRing k)
      (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν.toRingHom)
      (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
      (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
        (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
      (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs),
      νK.comp (endUnramifiedInclusion k) = (endUnramifiedInclusion k).comp νF.toRingHom →
      ∃ T : LocalFourierSystem k, ∀ φ : LocalFourierPhase,
        ∃ κ : localFourierKernel ℓ ψ φ ⋙
              L((localFourierProductMap k ν.toRingHom hνc)^*⟦Profinite.padicAlgClRingObj ℓ⟧) ≅
            L((Spec.map (CommRingCat.ofHom νF.toRingHom))^*⟦Profinite.padicAlgClRingObj ℓ⟧) ⋙
              localFourierKernel ℓ ψ φ,
          IsChartTraitTransport ν.toRingHom νs νK νΩ τ hs hK hΩ hτ (localFourierChart k)
            (localFourierProductMap k ν.toRingHom hνc)
            (localFourierProductMap_chart k ν.toRingHom hνc) (Profinite.padicAlgClRingObj ℓ) T.1
            (fun V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero) =>
              (localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))
            (fun V => (localFourierKernel ℓ ψ φ).obj
              (L((Spec.map (CommRingCat.ofHom νF.toRingHom))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
                (localFourierInput ℓ V)))
            (fun V => κ.app (localFourierInput ℓ V))

section BaseLine

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- The pullback of a complex `W₀` on `Spec k` to a chart over the end trait. -/
abbrev chartBaseLine := L((f ≫ endTraitBase k)^*⟦Λ⟧).obj W₀

/-- The pullback of `W₀` to the strict chart, the total space of the nearby-cycles model. -/
abbrev strictBaseLine := strictChartPullback Λ (endStrictRingHom k) f (chartBaseLine f Λ W₀)

/-- The derived pullback to the strict chart of `B ⊗ W₀|_X` is `B^nr ⊗ W`. -/
def strictBaseLineTensorIso
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ≅
      strictChartPullback Λ (endStrictRingHom k) f B ⊗ strictBaseLine f Λ W₀ :=
  (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B
    (chartBaseLine f Λ W₀)).symm

/-- The twist of the nearby cycles by the pulled-back base complex,
`Ψ(B ⊗ W₀|_X) ≅ Ψ(B) ⊗ Li^* W`: the Library's `NearbyCyclesModel.nearbyCyclesTwistIso` for the
dualizable `W` on the strict chart, with the generic identification the identity (`ε = j` for
the trait model), after the identification `(B ⊗ W₀|_X)^nr ≅ B^nr ⊗ W`. -/
def nearbyBaseLineTwist (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    chartNearbyCycles Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ≅
      chartNearbyCycles Λ (endStrictRingHom k) f B ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀) :=
  ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).mapIso
      (strictBaseLineTensorIso f Λ W₀ B) ≪≫
    (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
      (strictChartPullback Λ (endStrictRingHom k) f B)

/-- The twist `nearbyBaseLineTwist` takes the specialization arrow of `B ⊗ W₀|_X` to the
specialization arrow of `B` tensored with `Li^* W`, and the arithmetic action on
`Ψ(B ⊗ W₀|_X)` to the tensor product of the actions on `Ψ(B)` and on `Li^* W`. -/
def IsNearbyBaseLineTwist (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) : Prop :=
  nearbySpecialization Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ≫
      (nearbyBaseLineTwist f Λ W₀ hW B).hom =
    L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map
        (strictBaseLineTensorIso f Λ W₀ B).hom ≫
      (Functor.Monoidal.μIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
        (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)).inv ≫
      (nearbySpecialization Λ (ι := endStrictRingHom k) f B ▷
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) ∧
  ∀ (σ : Gal(endGenericClosure k/endField k)),
    L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map
        (nearbyBaseLineTwist f Λ W₀ hW B).hom ≫
        (Functor.Monoidal.μIso
          L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
          (chartNearbyCycles Λ (endStrictRingHom k) f B)
          (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
            (strictBaseLine f Λ W₀))).inv ≫
        (nearbyCyclesAction Λ f B σ (strictRingGalois_comp_endStrictRingHom σ) ⊗ₘ
          specialFibreAction Λ f (chartBaseLine f Λ W₀) σ
            (strictRingGalois_comp_endStrictRingHom σ)) =
      nearbyCyclesAction Λ f (B ⊗ chartBaseLine f Λ W₀) σ
          (strictRingGalois_comp_endStrictRingHom σ) ≫ (nearbyBaseLineTwist f Λ W₀ hW B).hom

/-- For a trivialization `t : W ≅ 𝟙` of the pulled-back base complex on the strict chart, the
identification of the strict pullback of `B ⊗ W₀|_X` with that of `B`. -/
def strictBaseLineTrivialization
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (t : strictBaseLine f Λ W₀ ≅ 𝟙_ _) :
    strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ≅
      strictChartPullback Λ (endStrictRingHom k) f B :=
  strictBaseLineTensorIso f Λ W₀ B ≪≫ whiskerLeftIso _ t ≪≫ ρ_ _

/-- The special restriction of `B ⊗ W₀|_X` is that of `B` tensored with `Li^* W`:
`Li^*` of `strictBaseLineTensorIso`, followed by the inverse monoidal comparison of `Li^*`. -/
def specialBaseLineTensorIso
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)) ≅
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
          (strictChartPullback Λ (endStrictRingHom k) f B) ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀) :=
  L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).mapIso
      (strictBaseLineTensorIso f Λ W₀ B) ≪≫
    (Functor.Monoidal.μIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)).symm

/-- The vanishing-cycles triangle of `B` tensored on the right with `Li^* W`: the image of the
triangle `Li^* B^nr ⟶ Ψ(B) ⟶ Φ(B) ⟶ Li^* B^nr[1]` under the triangulated functor `- ⊗ Li^* W`,
whose connecting arrow is the connecting arrow of `B` tensored with `Li^* W` followed by the
commutation `Li^* B^nr[1] ⊗ Li^* W ≅ (Li^* B^nr ⊗ Li^* W)[1]` of `- ⊗ Li^* W` with the shift
(`DerivedCategory.commShiftTensorRight`). -/
abbrev vanishingBaseLineTensorTriangle
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :=
  (@Functor.mapTriangle _ _ _ _ _ _ ((curriedTensor _).flip.obj
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)))
    (DerivedCategory.commShiftTensorRight _
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)))).obj
    (chartVanishingTriangle Λ (ι := endStrictRingHom k) f
      (strictChartPullback Λ (endStrictRingHom k) f B))

/-- A comparison `θ : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` of cofibers is a twist of vanishing cycles:
it is invertible, it is the third component of a morphism from the vanishing-cycles triangle of
`B ⊗ W₀|_X` to the triangle of `B` tensored with `Li^* W` (`vanishingBaseLineTensorTriangle`)
whose first component is `specialBaseLineTensorIso` and whose second component is the twist of
nearby cycles, so that `θ` is compatible with the arrows `Ψ ⟶ Φ` and with the connecting arrows
`Φ ⟶ Li^*(-)[1]`, and it takes the arithmetic action of `S` on `Φ(B ⊗ W₀|_X)` to the tensor
product of the action on `Φ(B)` and the action on `Li^* W`. -/
def IsVanishingBaseLineTwist (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (θ : vanishingCycles Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) :
    Prop :=
  IsIso θ ∧
  (∃ φ : chartVanishingTriangle Λ (ι := endStrictRingHom k) f
        (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)) ⟶
      vanishingBaseLineTensorTriangle f Λ W₀ B,
    φ.hom₁ = (specialBaseLineTensorIso f Λ W₀ B).hom ∧
      φ.hom₂ = (nearbyBaseLineTwist f Λ W₀ hW B).hom ∧ φ.hom₃ = θ) ∧
  ∀ (σ : Gal(endGenericClosure k/endField k)),
    L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map θ ≫
        (Functor.Monoidal.μIso
          L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
          (vanishingCycles Λ (ι := endStrictRingHom k) f B)
          (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
            (strictBaseLine f Λ W₀))).inv ≫
        (S.act Λ B σ (strictRingGalois_comp_endStrictRingHom σ) ⊗ₘ
          specialFibreAction Λ f (chartBaseLine f Λ W₀) σ
            (strictRingGalois_comp_endStrictRingHom σ)) =
      S.act Λ (B ⊗ chartBaseLine f Λ W₀) σ (strictRingGalois_comp_endStrictRingHom σ) ≫ θ

/-- The twist `θ` of vanishing cycles followed by a trivialization of `Li^* W` is the map of
vanishing cycles of the corresponding trivialization on the strict chart: for every
`t : W ≅ 𝟙`, `Φ(B^nr ⊗ W ≅ B^nr)` is `θ` followed by `Φ(B) ◁ Li^* t` and the unitors. -/
def IsVanishingBaseLineTrivialization (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (θ : vanishingCycles Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) :
    Prop :=
  ∀ t : strictBaseLine f Λ W₀ ≅ 𝟙_ _,
    S.map Λ (strictBaseLineTrivialization f Λ W₀ B t).hom =
      θ ≫ (vanishingCycles Λ (ι := endStrictRingHom k) f B ◁
          (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map t.hom ≫
            (Functor.Monoidal.εIso
              L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)).inv)) ≫
        (ρ_ _).hom

end BaseLine

section Coefficients

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- The base complex after the derived extension of scalars `T_a` along `a : Λ ⟶ Λ'`. -/
abbrev baseLineCoefficientChange :=
  (L(Mod.extendScalars (coefficientMap a (Spec (.of k))))).obj W₀

/-- `T_a (W₀|_X) ≅ (T_a W₀)|_X`, by `derivedUpperStarExtendScalarsIso`. -/
def chartBaseLineCoefficientIso :
    (L(Mod.extendScalars (coefficientMap a X))).obj (chartBaseLine f Λ W₀) ≅
      chartBaseLine f Λ' (baseLineCoefficientChange a W₀) :=
  (derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).app W₀

/-- `T_a W ≅ W'` on the strict chart, for the pullbacks `W` of `W₀` and `W'` of `T_a W₀`. -/
def strictBaseLineCoefficientIso :
    (L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj
        (strictBaseLine f Λ W₀) ≅
      strictBaseLine f Λ' (baseLineCoefficientChange a W₀) :=
  (derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).app _ ≪≫
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).mapIso
      (chartBaseLineCoefficientIso f a W₀)

/-- `T_a Li^* W ≅ Li^* W'` on the strict special fibre. -/
def specialBaseLineCoefficientIso :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).obj
        (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) ≅
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧).obj
        (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)) :=
  (derivedUpperStarExtendScalarsIso a (traitNearbyModel (endStrictRingHom k) f).i).app _ ≪≫
    L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧).mapIso
      (strictBaseLineCoefficientIso f a W₀)

/-- `T_a (B ⊗ W₀|_X) ≅ T_a B ⊗ (T_a W₀)|_X`: the tensor comparison
`derivedExtendScalarsTensorIso` of the derived extension of scalars, then
`chartBaseLineCoefficientIso`. -/
def baseLineInputCoefficientIso
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (L(Mod.extendScalars (coefficientMap a X))).obj (B ⊗ chartBaseLine f Λ W₀) ≅
      (L(Mod.extendScalars (coefficientMap a X))).obj B ⊗
        chartBaseLine f Λ' (baseLineCoefficientChange a W₀) :=
  ((derivedExtendScalarsTensorIso a X).app B).app (chartBaseLine f Λ W₀) ≪≫
    whiskerLeftIso _ (chartBaseLineCoefficientIso f a W₀)

/-- The twist of nearby cycles commutes with the coefficient change `T_a`: `T_a` of the twist
for `(B, W₀)`, followed by the tensor comparison of `T_a` and by the coefficient comparisons
`nearbyCyclesCoefficientMap` and `specialBaseLineCoefficientIso`, equals the coefficient
comparison for `B ⊗ W₀|_X` followed by `Ψ` of `baseLineInputCoefficientIso` and the twist for
`(T_a B, T_a W₀)`. -/
def IsNearbyBaseLineTwistCoefficient (hW : IsDualizable (strictBaseLine f Λ W₀))
    (hW' : IsDualizable (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) : Prop :=
  (L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).map
      (nearbyBaseLineTwist f Λ W₀ hW B).hom ≫
    ((derivedExtendScalarsTensorIso a (strictChartSpecial (endStrictRingHom k) f)).hom.app
        (chartNearbyCycles Λ (endStrictRingHom k) f B)).app
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) ≫
    (nearbyCyclesCoefficientMap (ι := endStrictRingHom k) a f B ⊗ₘ
      (specialBaseLineCoefficientIso f a W₀).hom) =
  nearbyCyclesCoefficientMap (ι := endStrictRingHom k) a f (B ⊗ chartBaseLine f Λ W₀) ≫
    ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ').map
      (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
        (baseLineInputCoefficientIso f a W₀ B).hom) ≫
    (nearbyBaseLineTwist f Λ' (baseLineCoefficientChange a W₀) hW'
      ((L(Mod.extendScalars (coefficientMap a X))).obj B)).hom

/-- The twists `θ` for `(B, W₀)` and `θ'` for `(T_a B, T_a W₀)` of vanishing cycles commute with
the coefficient comparisons `S.coeff a` of `Φ` (followed by `Φ` of the pullback identification)
and `specialBaseLineCoefficientIso`, after the tensor comparison of `T_a`. -/
def IsVanishingBaseLineTwistCoefficient (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (θ : vanishingCycles Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀))
    (θ' : vanishingCycles Λ' (ι := endStrictRingHom k) f
        ((L(Mod.extendScalars (coefficientMap a X))).obj B ⊗
          chartBaseLine f Λ' (baseLineCoefficientChange a W₀)) ⟶
      vanishingCycles Λ' (ι := endStrictRingHom k) f
          ((L(Mod.extendScalars (coefficientMap a X))).obj B) ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧).obj
          (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))) : Prop :=
  (L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).map θ ≫
    ((derivedExtendScalarsTensorIso a (strictChartSpecial (endStrictRingHom k) f)).hom.app
        (vanishingCycles Λ (ι := endStrictRingHom k) f B)).app
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) ≫
    ((S.coeff a (strictChartPullback Λ (endStrictRingHom k) f B) ≫
        S.map Λ' ((derivedUpperStarExtendScalarsIso a
          (strictChartProjection (endStrictRingHom k) f)).hom.app B)) ⊗ₘ
      (specialBaseLineCoefficientIso f a W₀).hom) =
  S.coeff a (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)) ≫
    S.map Λ' ((derivedUpperStarExtendScalarsIso a
        (strictChartProjection (endStrictRingHom k) f)).hom.app (B ⊗ chartBaseLine f Λ W₀) ≫
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
        (baseLineInputCoefficientIso f a W₀ B).hom) ≫ θ'

end Coefficients

section VanishingTwistFamily

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

/-- A family of comparisons `Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W`, for all coefficient objects `Λ`,
base complexes `W₀` on `Spec k` and complexes `B` on `X`. -/
abbrev VanishingBaseLineTwistFamily :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))),
    vanishingCycles Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)

/-- A family `θ` of comparisons is a system of twists of vanishing cycles for `S`: for every
dualizable `W₀` the pulled-back `W` is dualizable and every `θ Λ W₀ B` is a twist of vanishing
cycles compatible with the trivializations of `W`. The family commutes with every coefficient
change `T_a`. -/
def IsVanishingBaseLineSystem (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (θ : VanishingBaseLineTwistFamily f) : Prop :=
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))),
    IsDualizable W₀ → ∃ hW : IsDualizable (strictBaseLine f Λ W₀),
      ∀ B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj Λ X)),
        IsVanishingBaseLineTwist f Λ W₀ S hW B (θ Λ W₀ B) ∧
          IsVanishingBaseLineTrivialization f Λ W₀ S B (θ Λ W₀ B)) ∧
  ∀ (Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))),
    IsDualizable W₀ →
    ∀ B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)),
      IsVanishingBaseLineTwistCoefficient f a W₀ S B (θ Λ W₀ B)
        (θ Λ' (baseLineCoefficientChange a W₀) ((L(Mod.extendScalars (coefficientMap a X))).obj B))

end VanishingTwistFamily

/-- A map `e : M ⟶ N` of modules intertwines `a` with `b` up to the scalar `c`:
`e (a v) = c • b (e v)`. -/
def IsTwistedIntertwining {R : Type*} [Ring R] {M N : ModuleCat R} (a : M ⟶ M) (b : N ⟶ N)
    (e : M ⟶ N) (c : R) : Prop :=
  ∀ v : M, e.hom (a.hom v) = c • b.hom (e.hom v)

section UnramifiedTwist

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

/-- The arithmetic unramified line of `χ` on `Spec k`, as a complex in degree zero. -/
abbrev unramifiedLineComplex
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ) :=
  (lisseComplex ℓ (Spec (.of k)) (unramifiedLine k ℓ χ)).obj

/-- Twisting by the unramified line of `χ` on vanishing cycles at the lift of a rational point,
for a family of complexes `B' i` identified with `B i ⊗ L` by `κ i`. For every trivialization
`t` of the line on the strict chart, the induced map of stalk complexes from `Φ(B' i)` to
`Φ(B i)` is an isomorphism. In each degree, it multiplies the action of `σ` by `χ(σ')` for every
`σ'` of the absolute Galois group of `k((t))` with restriction `σ`. -/
def IsChartUnramifiedTwist
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (S : VanishingCyclesMaps (endStrictRingHom k) f) (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) {I : Type*}
    (B B' : I → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)))
    (κ : ∀ i, B' i ≅ B i ⊗ chartBaseLine f (Profinite.padicAlgClRingObj ℓ)
      (unramifiedLineComplex ℓ χ)) : Prop :=
  Nonempty (strictBaseLine f (Profinite.padicAlgClRingObj ℓ) (unramifiedLineComplex ℓ χ) ≅ 𝟙_ _) ∧
  ∀ (i : I) (t : strictBaseLine f (Profinite.padicAlgClRingObj ℓ) (unramifiedLineComplex ℓ χ) ≅
      𝟙_ _),
    let e := pointComplexMap (Profinite.padicAlgClRingObj ℓ)
      (L((rationalStrictChartPoint x₀ hx₀)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
        (S.map (Profinite.padicAlgClRingObj ℓ)
          (L((strictChartProjection (endStrictRingHom k) f)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
              (κ i).hom ≫
            (strictBaseLineTrivialization f (Profinite.padicAlgClRingObj ℓ)
              (unramifiedLineComplex ℓ χ) (B i) t).hom)))
    IsIso e ∧
      ∀ (n : ℤ) (σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)),
        IsTwistedIntertwining
          ((DerivedCategory.homologyFunctor _ n).map
            (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
              (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) f (B' i))
              (S.act (Profinite.padicAlgClRingObj ℓ) (B' i)) x₀ hx₀ (completionRestriction k σ')))
          ((DerivedCategory.homologyFunctor _ n).map
            (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
              (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) f (B i))
              (S.act (Profinite.padicAlgClRingObj ℓ) (B i)) x₀ hx₀ (completionRestriction k σ')))
          ((DerivedCategory.homologyFunctor _ n).map e)
          (Profinite.PadicAlgCl.constRingHom ℓ (χ.1 σ' : PadicAlgCl ℓ))

end UnramifiedTwist

/-- Nearby cycles commute with twisting by a dualizable complex pulled back from `Spec k`
(SGA 7 XIII (1.4.2.2), (2.1.1)–(2.1.2); Laumon (2.5.2)), for every coefficient object and
compatibly with the coefficient changes. On every chart over the end trait, the pullback `W` of
a dualizable `W₀` to the strict chart is dualizable. The twist `Ψ(B ⊗ W₀|_X) ≅ Ψ(B) ⊗ Li^* W`
takes specialization of the twist to specialization of `B` tensored with `Li^* W`, and the
arithmetic action to the tensor product of the actions on `Ψ(B)` and on `Li^* W`. For every
coefficient change `a : Λ ⟶ Λ'`, the twists for `(B, W₀)` and for `(T_a B, T_a W₀)` correspond
under the coefficient comparisons of nearby cycles. -/
def NearbyBaseLineTensorStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k))),
    (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
      (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
        Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))),
      IsDualizable W₀ → ∃ hW : IsDualizable (strictBaseLine f Λ W₀),
        ∀ B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj Λ X)), IsNearbyBaseLineTwist f Λ W₀ hW B) ∧
    ∀ (Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
      [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
      (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
        Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))),
      IsDualizable W₀ → ∃ (hW : IsDualizable (strictBaseLine f Λ W₀))
        (hW' : IsDualizable (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))),
        ∀ B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj Λ X)), IsNearbyBaseLineTwistCoefficient f a W₀ hW hW' B

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel in
/-- Vanishing cycles commute with twisting by a dualizable complex pulled back from `Spec k`,
and by the unramified line of `χ` with the residue character of S4 (SGA 7 XIII (2.1.1)–(2.1.2),
Laumon (2.5.2), Henniart §4.3). On every chart over the end trait there are a compatible system
`S` and a family `θ` of comparisons `Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` forming a system of twists of
vanishing cycles (`IsVanishingBaseLineSystem`), for all coefficient objects and coefficient
changes. At the lift of every rational point, for the unramified line of `χ` over `ℚ̄_ℓ`, a
trivialization of the line on the strict chart exists. For every trivialization, the induced
map of stalk complexes from `Φ(B ⊗ L)` to `Φ(B)` is an isomorphism and multiplies the arithmetic
action by `χ`. -/
def VanishingBaseLineTensorStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k))),
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) f, S.IsSystem ∧
    ∃ θ : VanishingBaseLineTwistFamily f, IsVanishingBaseLineSystem f S θ ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
        (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
          (SeparableClosure (LaurentSeries k)) ℓ)
        (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))),
        IsChartUnramifiedTwist ℓ f χ S x₀ hx₀
          (fun B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
            (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) => B)
          (fun B => B ⊗ chartBaseLine f (Profinite.padicAlgClRingObj ℓ) (unramifiedLineComplex ℓ χ))
          (fun _ => Iso.refl _)

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel in
/-- The local Fourier transforms commute with twisting by the unramified line of `χ` (S4,
Laumon (2.5.2), Henniart §4.3). The compatible system of the transforms carries a system of
twists of vanishing cycles on the chart `T ×_k T' → T'` (`IsVanishingBaseLineSystem`), for all
coefficient objects and coefficient changes. For each phase there is a natural identification
of the local kernel of `C ⊗ L|_η` with the local kernel of `C` tensored with the line. A
trivialization of the line on the strict chart exists. For every trivialization, the induced map
from the stalk complex of `F(V ⊗ L)` to that of `F(V)` is an isomorphism and multiplies the
arithmetic action by `χ`. -/
def LocalFourierBaseLineTensorStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ))
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ),
    ∃ T : LocalFourierSystem k, ∃ θ : VanishingBaseLineTwistFamily (localFourierChart k),
      IsVanishingBaseLineSystem (localFourierChart k) T.1 θ ∧ ∀ φ : LocalFourierPhase,
      ∃ κ : tensorRight (L((puncturedEndToBase k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
              (unramifiedLineComplex ℓ χ)) ⋙ localFourierKernel ℓ ψ φ ≅
            localFourierKernel ℓ ψ φ ⋙ tensorRight (chartBaseLine (localFourierChart k)
              (Profinite.padicAlgClRingObj ℓ) (unramifiedLineComplex ℓ χ)),
        IsChartUnramifiedTwist ℓ (localFourierChart k) χ T.1 (localFourierClosedPoint k)
          (localFourierClosedPoint_chart k)
          (fun V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero) =>
            (localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))
          (fun V => (localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V ⊗
            L((puncturedEndToBase k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
              (unramifiedLineComplex ℓ χ)))
          (fun V => κ.app (localFourierInput ℓ V))

end Langlands.Henniart.Laumon
