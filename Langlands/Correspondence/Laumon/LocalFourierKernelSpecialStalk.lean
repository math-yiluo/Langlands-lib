import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionDisjointPullback

/-!
# The special stalk of a local Fourier kernel

The open that carries the kernel misses the pair of closed points in the product of end traits.
After pullback to the strict special fibre, the stalk of the kernel at that pair is zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj ZeroObject

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Geometry

variable (k : Type u) [Field k]

private theorem puncturedEndToTrait_ne_endClosedPoint (e : FourierEnd)
    (x : puncturedEnd k e) (y : Spec (.of k)) :
    puncturedEndToTrait k e x ≠ endClosedPoint k y := by
  intro h
  have hx : puncturedEndToTrait k e x ∈ PrimeSpectrum.basicOpen (endUniformizer k e) :=
    (PrimeSpectrum.localization_away_comap_range (endField k) (endUniformizer k e)).le ⟨x, rfl⟩
  rw [h] at hx
  let q : PrimeSpectrum k := y
  let r : PrimeSpectrum (endRing k) := endClosedPoint k y
  have hr : r ∈ PrimeSpectrum.basicOpen (endUniformizer k e) := hx
  apply (PrimeSpectrum.mem_basicOpen (endUniformizer k e) r).mp hr
  change endResidue k (endUniformizer k e) ∈ q.asIdeal
  rw [endResidue_endUniformizer]
  exact q.asIdeal.zero_mem

private theorem disjoint_range_of_endProjection
    {U X : Scheme.{u}} (j : U ⟶ X) (p : X ⟶ Spec (.of (endRing k)))
    (z : Spec (.of k) ⟶ X) (e : FourierEnd) (q : U ⟶ puncturedEnd k e)
    (hj : j ≫ p = q ≫ puncturedEndToTrait k e) (hz : z ≫ p = endClosedPoint k) :
    Disjoint (Set.range j.base) (Set.range z.base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  apply puncturedEndToTrait_ne_endClosedPoint k e (q x) y
  calc
    puncturedEndToTrait k e (q x) = (j ≫ p) x := by rw [hj, Scheme.Hom.comp_apply]
    _ = (z ≫ p) y := by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy]
    _ = endClosedPoint k y := by rw [hz]

/-- In each phase the open formula for the local Fourier kernel excludes the closed pair. -/
theorem disjoint_range_localFourierInclusion_closedPoint (φ : LocalFourierPhase) :
    Disjoint (Set.range (φ.inclusion k).base) (Set.range (localFourierClosedPoint k).base) := by
  cases φ
  · exact disjoint_range_of_endProjection k _ (localFourierChart k) _
      .dualInfinity (pullback.snd _ _) pullback.condition (localFourierClosedPoint_chart k)
  · exact disjoint_range_of_endProjection k _ (localFourierSource k) _
      .infinity (pullback.snd _ _) pullback.condition (pullback.lift_fst _ _ _)
  · refine disjoint_range_of_endProjection k _ (localFourierChart k) _
      .dualInfinity (pullback.fst _ _ ≫ pullback.snd _ _) ?_ (localFourierClosedPoint_chart k)
    change (pullback.fst _ _ ≫
      pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity)) ≫ _ =
      (pullback.fst _ _ ≫
        pullback.snd (localFourierChart k) (puncturedEndToTrait k .dualInfinity)) ≫ _
    simp only [Category.assoc, pullback.condition]

local notation "f" => localFourierChart k
local notation "ι₀" => endStrictRingHom k
local notation "i" => (traitNearbyModel ι₀ f).i
local notation "p" => strictChartProjection ι₀ f
local notation "x" => localFourierStrictPoint k

private theorem localFourierStrictPoint_toProduct :
    x ≫ i ≫ p =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ localFourierClosedPoint k := by
  simp only [localFourierStrictPoint, rationalStrictChartPoint, traitNearbyModel,
    NearbyCyclesModel.galoisLayer, strictChartModel, pullback.lift_fst_assoc, pullback.lift_fst]

end Geometry

section Kernel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "f" => localFourierChart k
local notation "ι₀" => endStrictRingHom k
local notation "i" => (traitNearbyModel ι₀ f).i
local notation "p" => strictChartProjection ι₀ f
local notation "x" => localFourierStrictPoint k

/-- The strict special restriction of each local Fourier kernel has zero stalk at the lift
of the pair of closed points. -/
theorem isZero_localFourierKernel_specialStalk
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)
    (C : DΛ[puncturedEnd k .zero]) :
    IsZero (L((x)^*⟦Λ⟧).obj (L((i)^*⟦Λ⟧).obj
      (strictChartPullback Λ ι₀ f ((localFourierKernel ℓ ψ φ).obj C)))) := by
  let g := x ≫ i ≫ p
  have hg : Disjoint (Set.range (φ.inclusion k).base) (Set.range g.base) := by
    dsimp only [g]
    rw [localFourierStrictPoint_toProduct k, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (disjoint_range_localFourierInclusion_closedPoint k φ).mono_right
      (Set.range_comp_subset_range _ _)
  let M := (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) ⋙
    L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) ⋙
    tensorRight (L((φ.planeMap k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj)).obj C
  let B := (D((φ.inclusion k)_!open⟦Λ⟧)).obj M
  have hz := Langlands.ProEtale.isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek
    Λ (φ.inclusion k) g hg M 0
  exact hz.of_iso
    (L((x)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarComp Λ i p).app B).symm ≪≫
      ((leftDerivedUpperStarComp Λ x (i ≫ p)).app B).symm ≪≫
      L((g)^*⟦Λ⟧).mapIso ((shiftFunctorZero _ ℤ).app B).symm)

/-- The identification of the special stalk of a local Fourier kernel with the zero complex. -/
def localFourierKernelSpecialStalkIsoZero
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)
    (C : DΛ[puncturedEnd k .zero]) :
    L((x)^*⟦Λ⟧).obj (L((i)^*⟦Λ⟧).obj
      (strictChartPullback Λ ι₀ f ((localFourierKernel ℓ ψ φ).obj C))) ≅ 0 :=
  (isZero_localFourierKernel_specialStalk ℓ ψ φ C).isoZero

end Kernel

end Langlands.Henniart.Laumon
