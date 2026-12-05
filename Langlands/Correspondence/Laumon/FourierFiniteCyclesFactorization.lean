import Langlands.Correspondence.Laumon.DerivedBaseChangePasting
import Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement
import Langlands.Tactic.OpaqueElaboration

/-!
# Factorization of the finite Fourier comparison

The comparison on the identity chart of the trait is the pullback along the strict chart
projection of an arithmetic comparison on the trait, followed by the base change map of the
strict chart projection square.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance]
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory

namespace Langlands.Henniart.Laumon

section General

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

set_option maxHeartbeats 400000 in
/-- A map into a direct image, restricted along a factorization and composed with base change
there, equals its restriction along the two-step inverse image composed with the two base
change maps. -/
theorem comparison_eq_map_comp_baseChange
    {X Y X' Y' X'' Y'' Z : Scheme.{u}}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {c : X'' ⟶ Y''}
    {g : Y' ⟶ Y} {u₁ : X' ⟶ X} {d : Y'' ⟶ Y'} {u₂ : X'' ⟶ X'}
    {q : X'' ⟶ Z} {e : Y'' ⟶ Z} {b : Z ⟶ Y}
    (s₁ : CommSq u₁ p' p g) (s₂ : CommSq u₂ c p' d)
    (s : CommSq (u₂ ≫ u₁) q p b) (hq : c ≫ e = q) (hb : e ≫ b = d ≫ g)
    {M : 𝔻(Y)} (K : 𝔻(X)) (m : M ⟶ R((p)_*⟦Λ⟧).obj K) :
    (leftDerivedUpperStarComp Λ d g).inv.app M ≫
      (leftDerivedUpperStarCompOfEq Λ hb).hom.app M ≫
      L((e)^*⟦Λ⟧).map (L((b)^*⟦Λ⟧).map m ≫ (baseChangeMap Λ s).app K) ≫
      (closedBaseChange Λ hq).app (L((u₂ ≫ u₁)^*⟦Λ⟧).obj K) ≫
      R((c)_*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ u₂ u₁).hom.app K) =
    L((d)^*⟦Λ⟧).map (L((g)^*⟦Λ⟧).map m ≫ (baseChangeMap Λ s₁).app K) ≫
      (baseChangeMap Λ s₂).app (L((u₁)^*⟦Λ⟧).obj K) := by
  have h := baseChangeMap_app_through_factorization Λ s₁ s₂ s hq hb K
  have n₁ := (leftDerivedUpperStarComp Λ d g).inv.naturality m
  have n₂ := (leftDerivedUpperStarCompOfEq Λ hb).hom.naturality m
  simp only [Functor.comp_map] at n₁ n₂
  simp only [Functor.map_comp, Category.assoc]
  rw [← h, reassoc_of% n₁, reassoc_of% n₂]

/-- If `f = a ≫ b` and `b = b'`, then `f = a ≫ b'`. -/
theorem eq_comp_of_eq_comp_of_eq {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Z}
    {a : X ⟶ Y} {b b' : Y ⟶ Z} (e : f = a ≫ b) (h : b = b') : f = a ≫ b' :=
  h ▸ e

end General

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))
local notation "π[" a "]" =>
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)

/-- The realization `K' ⟶ Rp_*(B_K[1])` of the arithmetic Fourier transform as the direct image
of the shifted extended kernel along the proper projection `p : D × A' → A'`, followed by the
commutation of `Rp_*` with the shift. -/
def finiteFourierPushforwardHom (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj ⟶
      R((finiteFourierProjection k)_*⟦Λ⟧).obj (finiteFourierShiftedKernel ℓ ψ K) :=
  (((boundedConstructible _).ι.commShiftIso (1 : ℤ)).app
      ((boundedConstructibleLowerStarOfIsProper ℓ
        ((fourierProjectionCompactification k).overG (f := fourierSecondProjection k))).obj
          ((fourierKernelZeroExtension k ℓ ψ).obj K)) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      ((boundedConstructibleLowerStarOfIsProperCompatibility ℓ
        ((fourierProjectionCompactification k).overG (f := fourierSecondProjection k))).app
          ((fourierKernelZeroExtension k ℓ ψ).obj K)) :
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj ≅
        (shiftFunctor _ (1 : ℤ)).obj (R((finiteFourierProjection k)_*⟦Λ⟧).obj
          ((fourierKernelZeroExtension k ℓ ψ).obj K).obj)).hom ≫
    ((R((finiteFourierProjection k)_*⟦Λ⟧)).commShiftIso (1 : ℤ)).inv.app
      (((fourierKernelZeroExtension k ℓ ψ).obj K).obj)

/-- The arithmetic comparison `K'|_{S_a} ⟶ Rπ_*(B_K[1]|_{(D × A') ×_{A'} S_a})` on the henselian
trait: the restriction of `finiteFourierPushforwardHom` to the trait followed by the base change
map of the Cartesian square of the arithmetic finite chart. -/
def finiteFourierArithmeticComparison (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    finiteFourierTargetComplex ℓ ψ a K ⟶
      R((π[a])_*⟦Λ⟧).obj (finiteFourierChartKernel ℓ ψ a K) :=
  L((finiteFourierTargetTrait k κ a)^*⟦Λ⟧).map (finiteFourierPushforwardHom ℓ ψ K) ≫
    (baseChangeMap Λ (IsPullback.of_hasPullback (finiteFourierProjection k)
      (finiteFourierTargetTrait k κ a)).toCommSq).app (finiteFourierShiftedKernel ℓ ψ K)

/-- A formal identity of composites: an equation through `Fb.map (x ≫ y)` and a map `cbc`
gives the equation through `Fb.map x ≫ Fb.map y` and an expression of `cbc`. -/
theorem comp_map_comp_eq_of_eq {A B C : Type*} [Category A] [Category B] [Category C]
    (Fb : A ⥤ B) (Fe : B ⥤ C) {a₀ a₁ a₂ : A} {b₃ b₄ b₅ : B} {c₀ c₁ c₂ c₃ : C}
    {x : a₀ ⟶ a₁} {y : a₁ ⟶ a₂} {β : Fb.obj a₂ ⟶ b₃} {E : b₃ ⟶ b₄} {Ri : b₄ ⟶ b₅}
    {i₁ : c₀ ⟶ c₁} {i₂ : c₁ ⟶ Fe.obj (Fb.obj a₀)} {ε : Fe.obj b₅ ⟶ c₂} {z : c₂ ⟶ c₃}
    {cbc : Fe.obj b₃ ⟶ c₂} {r : c₀ ⟶ c₃}
    (h : i₁ ≫ i₂ ≫ Fe.map (Fb.map (x ≫ y) ≫ β) ≫ cbc ≫ z = r)
    (hC : cbc = Fe.map E ≫ Fe.map Ri ≫ ε) :
    i₁ ≫ i₂ ≫ Fe.map (Fb.map x ≫ Fb.map y ≫ β) ≫ Fe.map E ≫ Fe.map Ri ≫ ε ≫ z = r := by
  subst hC h
  simp only [Functor.map_comp, Category.assoc]

set_option Elab.async false in
set_option maxHeartbeats 800000 in
/-- The comparison on the identity chart of the trait is the restriction of the arithmetic
comparison along the strict chart projection, followed by the base change map of the strict
chart projection square at the chart kernel. -/
theorem finiteFourierTargetComparison_eq (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    finiteFourierTargetComparison ℓ ψ a K =
      L((strictChartProjection (endStrictRingHom κ) f₀)^*⟦Λ⟧).map
          (finiteFourierArithmeticComparison ℓ ψ a K) ≫
        (baseChangeMap Λ (strictChartProjectionSquare (endStrictRingHom κ) (f₂ := f₀) π[a]
          (Category.comp_id _))).app (L((pullback.fst (finiteFourierProjection k)
            (finiteFourierTargetTrait k κ a))^*⟦Λ⟧).obj (finiteFourierShiftedKernel ℓ ψ K)) := by
  have h := comparison_eq_map_comp_baseChange Λ
    (IsPullback.of_hasPullback (finiteFourierProjection k)
      (finiteFourierTargetTrait k κ a)).toCommSq
    (strictChartProjectionSquare (endStrictRingHom κ) (f₂ := f₀) π[a] (Category.comp_id _))
    (fourierStrictRestrictionSquare (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (strictChartMap_structure (endStrictRingHom κ) (f₂ := f₀) π[a] (Category.comp_id _))
    (finiteFourierTargetChart_comp k a)
    (finiteFourierShiftedKernel ℓ ψ K) (finiteFourierPushforwardHom ℓ ψ K)
  have hC := closedBaseChange_app_eq_compositor_counit Λ
    (strictChartMap_structure (endStrictRingHom κ) (f₂ := f₀) π[a] (Category.comp_id _))
    (L((strictChartProjection (endStrictRingHom κ) π[a] ≫
      pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))^*⟦Λ⟧).obj
        (finiteFourierShiftedKernel ℓ ψ K))
  exact_opaque_unfolding [finiteFourierTargetComparison, finiteFourierTraitRestrictionMap,
      Langlands.Henniart.Laumon.finiteFourierPushforwardIso, finiteFourierPushforwardHom,
      finiteFourierArithmeticComparison, strictChartPullback, finiteFourierTargetComplex,
      finiteFourierChartKernel]
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor]
    comp_map_comp_eq_of_eq _ _ h hC

set_option maxHeartbeats 400000 in
/-- `finiteFourierTargetComparison_eq` with the base change map taken at the chart kernel
`finiteFourierChartKernel`. -/
theorem finiteFourierTargetComparison_eq_chartKernel (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    finiteFourierTargetComparison ℓ ψ a K =
      L((strictChartProjection (endStrictRingHom κ) f₀)^*⟦Λ⟧).map
          (finiteFourierArithmeticComparison ℓ ψ a K) ≫
        (baseChangeMap Λ (strictChartProjectionSquare (endStrictRingHom κ) (f₂ := f₀) π[a]
          (Category.comp_id _))).app (finiteFourierChartKernel ℓ ψ a K) :=
  eq_comp_of_eq_comp_of_eq (finiteFourierTargetComparison_eq ℓ ψ a K)
    (eq_of_heq (natTrans_app_heq_of_eq
      (baseChangeMap Λ (strictChartProjectionSquare (endStrictRingHom κ) (f₂ := f₀) π[a]
        (Category.comp_id _)))
      (X := L((pullback.fst (finiteFourierProjection k)
        (finiteFourierTargetTrait k κ a))^*⟦Λ⟧).obj (finiteFourierShiftedKernel ℓ ψ K))
      (Y := finiteFourierChartKernel ℓ ψ a K) rfl))

end Langlands.Henniart.Laumon
