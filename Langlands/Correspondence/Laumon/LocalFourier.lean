import Langlands.Correspondence.Laumon.FourierFiniteCycles
import Langlands.Correspondence.Laumon.EndRingSimplePoints
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection

/-!
# Laumon's local Fourier transforms

Laumon's local Fourier transforms `F^(0,∞')`, `F^(∞,0')` and `F^(∞,∞')` (Laumon 1987,
Définition (2.4.2.3), p. 163) are defined on the product `T ×_k T'` of two end traits, as a
scheme over the target trait `T'`. Each phase has a kernel: the input on the source trait,
extended by zero over the closed point, pulled back to the product, tensored with the Fourier
kernel `Lψ(xx')` pulled back along the end coordinates, and extended by zero from the open of
the product on which the coordinates are defined. The transform is the stalk at the pair of
closed points of the first cohomology of the vanishing cycles of the kernel over `T'`, with the
action of the arithmetic Galois group of the generic point of `T'` given by a compatible system of
maps on the chosen vanishing cycles. The definitions accept any additive character `ψ`; Laumon's
transforms are those for his fixed nontrivial `ψ` (Laumon 1987, (0.2), p. 134), for example
`fourierCharacter`.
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

section Geometry

variable (k : Type u) [Field k]

/-- The structure map `Spec (endRing k) → Spec k` of an end trait, by the constants. -/
def endTraitBase : Spec (.of (endRing k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (endConstantHom k))

/-- The chart map of an end trait lies over `Spec k`. -/
theorem endTraitToChart_over (e : FourierEnd) :
    endTraitToChart k e ≫ (affineLine k ↘ Spec (.of k)) = endTraitBase k := by
  rw [endTraitToChart, Category.assoc, affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, endTraitBase]
  congr 2
  ext c
  simp [endChartCoordinate]

/-- The map of a punctured end to the line lies over `Spec k`, through the end trait. -/
theorem puncturedEndToLine_over (e : FourierEnd) :
    puncturedEndToLine k e ≫ (affineLine k ↘ Spec (.of k)) =
      puncturedEndToTrait k e ≫ endTraitBase k := by
  rw [puncturedEndToLine, Category.assoc, affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, puncturedEndToTrait, endTraitBase, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp

/-- The end field is the localization of the end ring away from the uniformizer. -/
instance isLocalization_away_endUniformizer (e : FourierEnd) :
    IsLocalization.Away (endUniformizer k e) (endField k) := by
  refine (isLocalization_iff _ _).mpr ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} h ↦ ⟨1, ?_⟩⟩
  · obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact (IsUnit.mk0 _ (endUniformizer_coe_ne_zero k e)).pow n
  · obtain ⟨M, hM⟩ := exists_pow_mul_mem_endRing k z
    refine ⟨(⟨_, hM⟩, ⟨endUniformizer k e ^ M, M, rfl⟩), ?_⟩
    change z * ((endUniformizer k e ^ M : endRing k) : endField k) =
      ((endUniformizer k .zero : endRing k) : endField k) ^ M * z
    rw [SubmonoidClass.coe_pow, mul_comm]
    rfl
  · rw [Subtype.val_injective h]

/-- The generic point of an end trait is an open immersion. -/
instance isOpenImmersion_puncturedEndToTrait (e : FourierEnd) :
    IsOpenImmersion (puncturedEndToTrait k e) :=
  IsOpenImmersion.of_isLocalization (S := endField k) (endUniformizer k e)

/-- The product `T ×_k T'` of the source and target end traits. -/
abbrev localFourierProduct : Scheme.{u} :=
  pullback (endTraitBase k) (endTraitBase k)

/-- The second projection `T ×_k T' → T'`, the chart of the local Fourier transforms over the
target trait. -/
abbrev localFourierChart : localFourierProduct k ⟶ Spec (.of (endRing k)) :=
  pullback.snd (endTraitBase k) (endTraitBase k)

/-- The first projection `T ×_k T' → T` to the source trait. -/
abbrev localFourierSource : localFourierProduct k ⟶ Spec (.of (endRing k)) :=
  pullback.fst (endTraitBase k) (endTraitBase k)

/-- The rational closed point `Spec k → T` of an end trait, by the residue map. -/
abbrev endClosedPoint : Spec (.of k) ⟶ Spec (.of (endRing k)) :=
  Spec.map (CommRingCat.ofHom (endResidue k))

/-- The residue map is a retraction of the constants. -/
theorem endResidue_endConstantHom (c : k) : endResidue k (endConstantHom k c) = c := by
  rw [endResidue_apply, endPowerSeriesHom_endConstantHom, PowerSeries.constantCoeff_C]

theorem endClosedPoint_base : endClosedPoint k ≫ endTraitBase k = 𝟙 (Spec (.of k)) := by
  rw [endClosedPoint, endTraitBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert Spec.map_id (CommRingCat.of k)
  ext c
  exact endResidue_endConstantHom k c

/-- The pair `(s, s')` of closed points of `T ×_k T'`. -/
def localFourierClosedPoint : Spec (.of k) ⟶ localFourierProduct k :=
  pullback.lift (endClosedPoint k) (endClosedPoint k) rfl

theorem localFourierClosedPoint_chart :
    localFourierClosedPoint k ≫ localFourierChart k = endClosedPoint k :=
  pullback.lift_snd _ _ _

/-- The open `T × η'` of the product, on which `t'` is invertible. -/
abbrev localFourierTargetPunctured : Scheme.{u} :=
  pullback (localFourierChart k) (puncturedEndToTrait k .dualInfinity)

/-- The open `η × T'` of the product, on which `t` is invertible. -/
abbrev localFourierSourcePunctured : Scheme.{u} :=
  pullback (localFourierSource k) (puncturedEndToTrait k .infinity)

/-- The open `η × η'` of the product, on which `t` and `t'` are invertible. -/
abbrev localFourierBothPunctured : Scheme.{u} :=
  pullback (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
    localFourierSource k) (puncturedEndToTrait k .infinity)

/-- The phases `(0,∞')`, `(∞,0')`, `(∞,∞')` of the local Fourier transforms (Laumon
(2.4.2.3)). -/
inductive LocalFourierPhase
  /-- The phase `(0,∞')`: source coordinate `x = t`, target coordinate `x' = 1/t'`. -/
  | zeroInfinity
  /-- The phase `(∞,0')`: source coordinate `x = 1/t`, target coordinate `x' = t'`. -/
  | infinityZero
  /-- The phase `(∞,∞')`: source coordinate `x = 1/t`, target coordinate `x' = 1/t'`. -/
  | infinityInfinity
  deriving DecidableEq

/-- The open `U_φ` of the product on which the kernel of the phase `φ` is defined: `T × η'`,
`η × T'` or `η × η'`. -/
abbrev LocalFourierPhase.domain : LocalFourierPhase → Scheme.{u}
  | .zeroInfinity => localFourierTargetPunctured k
  | .infinityZero => localFourierSourcePunctured k
  | .infinityInfinity => localFourierBothPunctured k

/-- The inclusion `U_φ ↪ T ×_k T'`. -/
def LocalFourierPhase.inclusion : (φ : LocalFourierPhase) → φ.domain k ⟶ localFourierProduct k
  | .zeroInfinity => pullback.fst _ _
  | .infinityZero => pullback.fst _ _
  | .infinityInfinity => pullback.fst _ _ ≫ pullback.fst _ _

instance (φ : LocalFourierPhase) : IsOpenImmersion (φ.inclusion k) := by
  cases φ
  · exact inferInstanceAs (IsOpenImmersion
      (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity)))
  · exact inferInstanceAs (IsOpenImmersion
      (pullback.fst (localFourierSource k) (puncturedEndToTrait k .infinity)))
  · exact inferInstanceAs (IsOpenImmersion
      (pullback.fst (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
        localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity)))

/-- The morphism `U_φ → A × A'` given by the source and target coordinates of the phase.
Pulling the Fourier pairing back along this morphism gives `t/t'`, `t'/t` or `1/(tt')`. -/
def LocalFourierPhase.planeMap : (φ : LocalFourierPhase) → φ.domain k ⟶ (fourierPlane k).left
  | .zeroInfinity =>
      pullback.lift
        (pullback.fst _ _ ≫ localFourierSource k ≫ endTraitToChart k .zero)
        (pullback.snd _ _ ≫ puncturedEndToLine k .dualInfinity) (by
          simp only [Category.assoc, endTraitToChart_over, puncturedEndToLine_over]
          rw [← pullback.condition_assoc]
          rw [pullback.condition (f := endTraitBase k) (g := endTraitBase k)])
  | .infinityZero =>
      pullback.lift
        (pullback.snd _ _ ≫ puncturedEndToLine k .infinity)
        (pullback.fst _ _ ≫ localFourierChart k ≫ endTraitToChart k .dualZero) (by
          simp only [Category.assoc, endTraitToChart_over, puncturedEndToLine_over]
          rw [← pullback.condition_assoc]
          rw [pullback.condition (f := endTraitBase k) (g := endTraitBase k)])
  | .infinityInfinity =>
      pullback.lift
        (pullback.snd _ _ ≫ puncturedEndToLine k .infinity)
        (pullback.fst _ _ ≫ pullback.snd _ _ ≫ puncturedEndToLine k .dualInfinity) (by
          simp only [Category.assoc, puncturedEndToLine_over]
          rw [← pullback.condition_assoc, ← pullback.condition_assoc]
          simp only [Category.assoc,
            pullback.condition (f := endTraitBase k) (g := endTraitBase k)])

/-- The pair of closed points over the special point of the chosen strict target trait. -/
abbrev localFourierStrictPoint :=
  rationalStrictChartPoint (localFourierClosedPoint k) (localFourierClosedPoint_chart k)

/-- A compatible system of maps on the chosen vanishing cycles of the chart `T ×_k T' → T'`
(`VanishingCyclesMaps.IsSystem`). Its maps `Φ(g)` are functorial and are the third components
of maps of vanishing-cycles triangles, and its maps `φ_σ` are the third components of the maps
of vanishing-cycles triangles over the special-fibre and nearby-cycles actions, with the unit and
composition laws of an action. -/
abbrev LocalFourierSystem :=
  {S : VanishingCyclesMaps (endStrictRingHom k) (localFourierChart k) // S.IsSystem}

end Geometry

section Transform

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η" => puncturedEnd k FourierEnd.zero

/-- The degree-zero input complex of a lisse sheaf on the punctured trait. -/
abbrev localFourierInput (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)) : DΛ[η] :=
  (lisseComplex ℓ (puncturedEnd k .zero) V).obj

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ))
  (φ : LocalFourierPhase)

/-- The unshifted local Fourier kernel construction. Extend the input by zero to `T`, pull it
back to `U_φ`, tensor it there with the pullback of `Lψ(xx')`, and extend by zero to `T ×_k T'`.
For the opens with punctured source the restricted input is the pullback of the original
complex on `η`. -/
def localFourierKernel : DΛ[η] ⥤ DΛ[localFourierProduct k] :=
  D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) ⋙
    L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) ⋙
    tensorRight (L((φ.planeMap k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj) ⋙
    D((φ.inclusion k)_!open⟦Λ⟧)

/-- The vanishing cycles of the unshifted kernel over the chosen strict target trait. -/
abbrev localFourierVanishingCycles (C : DΛ[η]) :=
  vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
    ((localFourierKernel ℓ ψ φ).obj C)

/-- The degree-one stalk at `(s,s̄')` of the vanishing cycles of the unshifted kernel. -/
abbrev localFourierStalk (C : DΛ[η]) :=
  pointStalkCohomology Λ (localFourierChart k) (localFourierVanishingCycles ℓ ψ φ C)
    (localFourierStrictPoint k) 1

variable (S : LocalFourierSystem k)

/-- The action of `σ` in the arithmetic Galois group of the punctured target trait on the
degree-one stalk, induced by the action maps on vanishing cycles of a compatible system. -/
abbrev localFourierStalkAction (C : DΛ[η]) (σ : Gal(endGenericClosure k/endField k)) :
    localFourierStalk ℓ ψ φ C ⟶ localFourierStalk ℓ ψ φ C :=
  (DerivedCategory.homologyFunctor _ 1).map
    (rationalPointStalkAction Λ (localFourierVanishingCycles ℓ ψ φ C)
      (S.1.act Λ ((localFourierKernel ℓ ψ φ).obj C))
      (localFourierClosedPoint k) (localFourierClosedPoint_chart k) σ)

/-- The map of degree-one stalks induced by a morphism of inputs and the functorial maps on
vanishing cycles of a compatible system. -/
abbrev localFourierStalkMap {C C' : DΛ[η]} (g : C ⟶ C') :
    localFourierStalk ℓ ψ φ C ⟶ localFourierStalk ℓ ψ φ C' :=
  (DerivedCategory.homologyFunctor _ 1).map
    (pointComplexMap Λ (L((localFourierStrictPoint k)^*⟦Λ⟧).map
      (S.1.map Λ (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
        ((localFourierKernel ℓ ψ φ).map g)))))

variable (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))

/-- Laumon's local Fourier transform `F^(0,∞')`, as a stalk on a degree-zero lisse input
(Définition (2.4.2.3), p. 163). -/
abbrev localFourierZeroInfinity :=
  localFourierStalk ℓ ψ .zeroInfinity (localFourierInput ℓ V)

/-- Laumon's local Fourier transform `F^(∞,0')`, as a stalk on a degree-zero lisse input
(Définition (2.4.2.3), p. 163). -/
abbrev localFourierInfinityZero :=
  localFourierStalk ℓ ψ .infinityZero (localFourierInput ℓ V)

/-- Laumon's local Fourier transform `F^(∞,∞')`, as a stalk on a degree-zero lisse input
(Définition (2.4.2.3), p. 163). -/
abbrev localFourierInfinityInfinity :=
  localFourierStalk ℓ ψ .infinityInfinity (localFourierInput ℓ V)

/-- The arithmetic Galois action maps of `F^(0,∞')`, from a compatible system. -/
abbrev localFourierZeroInfinityAction :=
  localFourierStalkAction ℓ ψ .zeroInfinity S (localFourierInput ℓ V)

/-- The arithmetic Galois action maps of `F^(∞,0')`, from a compatible system. -/
abbrev localFourierInfinityZeroAction :=
  localFourierStalkAction ℓ ψ .infinityZero S (localFourierInput ℓ V)

/-- The arithmetic Galois action maps of `F^(∞,∞')`, from a compatible system. -/
abbrev localFourierInfinityInfinityAction :=
  localFourierStalkAction ℓ ψ .infinityInfinity S (localFourierInput ℓ V)

end Transform

end Langlands.Henniart.Laumon
