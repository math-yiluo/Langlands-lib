import Langlands.Endoscopy.Generic.RootExponential

/-! # Comparison of a restricted root product with its leading terms -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SimultaneousTransfer NormedSpace

universe u

/-- A field containing the root values, with base norm value and continuous
character. A field automorphism over the ground field interchanges the
character with its inverse. The trivial character allows the identity. -/
structure RootChart (F : Type u) [Field F] where
  K : Type u
  [field : NontriviallyNormedField K]
  [algebra : Algebra F K]
  [finite : FiniteDimensional F K]
  [ultra : IsUltrametricDist K]
  [complete : CompleteSpace K]
  z : Kˣ
  χ : Kˣ →* ℂˣ
  continuous : Continuous χ
  opposite : ∃ σ : K ≃ₐ[F] K, ∀ v : Kˣ, χ (Units.map σ.toMonoidHom v) = (χ v)⁻¹

attribute [instance] RootChart.field RootChart.algebra RootChart.finite RootChart.ultra
  RootChart.complete

variable {F : Type u} [Field F]

/-- Coordinates for the norm and a-datum of each orbit of a root product. -/
structure RootCoordinates (R : RootProduct F) where
  chart : R.Orbit → RootChart F
  y : ∀ j, (chart j).K
  a : ∀ j, (chart j).Kˣ

namespace RootCoordinates
variable {R : RootProduct F} (M : RootCoordinates R)

/-- Each root field maps into its chart compatibly with the character and
the a-datum. The scaled Lie coordinate gives the root norm by exponentiation. -/
def Displays (U : ∀ C : RootChart F, Set C.K) (t : Fˣ) : Prop :=
  ∀ j, let C := M.chart j
       let r := R.term j
       let x := (algebraMap F C.K t.val) ^ 2 * M.y j
       x ∈ U C ∧ ∃ i : r.K →ₐ[F] C.K, i r.norm.val = C.z.val * exp x ∧
         i r.a.val = (M.a j).val ∧ ∀ v : r.Kˣ, r.χ v = C.χ (Units.map i.toMonoidHom v)

/-- The leading argument on each orbit before square scaling. -/
def argument (j : R.Orbit) : (M.chart j).K :=
  rootLinearArgument (R.term j).typeTwo (R.term j).dualNorm (M.chart j).z (M.a j) (M.y j)

def Regular : Prop := ∀ j, M.argument j ≠ 0

/-- Product of characters on the leading arguments. -/
def product (h : M.Regular) : ℂˣ := ∏ j, (M.chart j).χ (Units.mk0 _ (h j))

end RootCoordinates

/-- Open neighborhoods chosen per chart work for every product, orbit list,
choice of a-data and square dilation with coordinates in those neighborhoods. -/
def RootProductDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F],
    ∃ U : ∀ C : RootChart F, Set C.K, (∀ C, IsOpen (U C) ∧ 0 ∈ U C) ∧
      ∀ (R : RootProduct F) (M : RootCoordinates R) (t : Fˣ), M.Displays U t →
        ∃ h : M.Regular, (∀ j, (R.term j).value = (M.chart j).χ (Units.mk0 _ (h j))) ∧
          R.deltaII = M.product h

end Langlands.Endoscopy.Generic
