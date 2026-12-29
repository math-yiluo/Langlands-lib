import Langlands.FieldTheory.FunctionFieldNorm
import Langlands.Ngo.Hitchin.PunctureTorsor
import Langlands.AlgebraicGeometry.CartierBoundaryResidueDimension
import Langlands.AlgebraicGeometry.Modules.SupportDimension
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.LocalFieldArc
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! # Trivializing generically toric torsors outside a finite set -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.FieldTheory
open Langlands.AlgebraicGeometry
open scoped Classical

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 p]

include p in
/-- The function field of a smooth integral geometric curve satisfies the
finite-separable norm criterion. -/
theorem curveDimensionLEOne : HasDimensionLEOne X.functionField := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := genericPoint X) trivial
  let W : X.affineOpens := ⟨U, hU⟩
  have : Nonempty U := ⟨⟨genericPoint X, hx⟩⟩
  let A := Γ(X, U)
  let : Algebra k A := fieldAffineSectionsAlgebra p W
  have : Algebra.FiniteType k A := fieldAffineSections_finiteType (p := p) W
  have hd : ringKrullDim A = 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim (Spec Γ(X, U)) = _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    have : SmoothOfRelativeDimension 1 (U.ι ≫ p) := by
      simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (U.ι ≫ p))
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 (U.ι ≫ p)
  obtain ⟨a, _, hfin⟩ := exists_functionField_fractionRing_of_ringKrullDim_eq_one k A hd
  let : Algebra (RatFunc k) (FractionRing A) := a
  have : FiniteDimensional (RatFunc k) (FractionRing A) := hfin
  have : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let e := FractionRing.algEquiv A X.functionField
  let : Algebra (FractionRing A) X.functionField := e.toRingHom.toAlgebra
  let : Algebra (RatFunc k) X.functionField :=
    Algebra.compHom _ (algebraMap (RatFunc k) (FractionRing A))
  have : IsScalarTower (RatFunc k) (FractionRing A) X.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite (FractionRing A) X.functionField :=
    RingHom.finite_algebraMap.mp (RingHom.Finite.of_surjective _ e.surjective)
  have : Module.Finite (RatFunc k) X.functionField := Module.Finite.trans (FractionRing A) _
  exact functionField_dimensionLEOne k _

local notation "η₀" => X.fromSpecStalk (genericPoint X)

variable {H : GroupScheme X}

/-- Choose a generic frame using the torus norm criterion. -/
def genericFrame (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 p]
    (hH : IsTorus ((baseChange η₀).obj H)) (P : FppfTorsor H) :
    Over.mk η₀ ⟶ P.X := by
  let s := (torusTorsor_section X.functionField (curveDimensionLEOne p) hH (P.pullback η₀)).some
  let f := ((Over.mapPullbackAdj η₀).homEquiv (Over.mk (𝟙 _)) P.X).symm s
  exact Over.homMk f.left (by simp)

variable {Z : Over X} [LocallyOfFiniteType Z.hom]
  (v : Over.mk (X.fromSpecStalk (genericPoint X)) ⟶ Z)

/-- Spread a prescribed frame over the generic point. -/
def spreadFrame : X.PartialMap Z.left :=
  Scheme.PartialMap.ofFromSpecStalk (𝟙 X) Z.hom (x := genericPoint X) v.left
    (by rw [Category.comp_id]; exact Over.w v)

theorem spreadFrame_over : (spreadFrame v).hom ≫ Z.hom = (spreadFrame v).domain.ι := by
  unfold spreadFrame
  rw [Scheme.PartialMap.ofFromSpecStalk_comp, Category.comp_id]

theorem spreadFrame_generic : (spreadFrame v).fromFunctionField = v.left :=
  Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (𝟙 X) Z.hom
    (x := genericPoint X) v.left (by rw [Category.comp_id]; exact Over.w v)

omit [IsAlgClosed k] in
include p in
theorem spreadFrame_complement [NoetherianSpace X] :
    ((↑(spreadFrame v).domain : Set X)ᶜ).Finite ∧
      ∀ x : X, x ∉ (spreadFrame v).domain → IsClosed ({x} : Set X) := by
  let U := (spreadFrame v).domain
  let D : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  have hd : topologicalKrullDim X ≤ 1 :=
    (by simpa using (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 p).le)
  rw [topologicalKrullDim, Order.krullDim_le_one_iff] at hd
  apply Modules.NoetherianVanishing.finite_and_closedPoints_of_height_lt_one D
  intro T hT
  rcases hd T with hmin | hmax
  · rw [Order.height_eq_zero.mpr hmin]
    exact zero_lt_one' _
  · let B : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
    have hBT : B ≤ T := hmax (Set.subset_univ _)
    obtain ⟨x, hx⟩ := (spreadFrame v).dense_domain.nonempty
    exact (hT (hBT (show x ∈ (B : Set X) from trivial)) hx).elim

end Langlands.Ngo.Hitchin.DiscProduct
