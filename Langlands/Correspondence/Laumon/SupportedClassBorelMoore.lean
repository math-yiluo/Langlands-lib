import Langlands.MathlibBase
import WeilConjectures.TraceFormula.LocalTerm

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" V => Dᵇc(Over.left V)⟦Λ⟧
local notation "P" => boundedConstructibleLowerShriek ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ
local notation "adjR" => boundedConstructibleUpperShriekAdjunction ℓ

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- Read a relative class on a support as a map from the compactly supported unit. -/
def supportedTranspose (f : X ⟶ Y) {C : D Y}
    (γ : 𝟙_ (D X) ⟶ (R f).obj C) : (P f).obj (𝟙_ (D X)) ⟶ C :=
  ((adjR f).homEquiv _ _).symm γ

/-- A transposed supported class with dualizing coefficients gives a Borel–Moore
section of the support. -/
def borelMooreOfSupportedTranspose (f : X ⟶ Y)
    (ξ : (P f).obj (𝟙_ (D X)) ⟶ dualizingComplex' ℓ Y) : BorelMooreSection ℓ X :=
  (adjR f).homEquiv _ _ ξ ≫ (dualizingComplexComp ℓ f).hom

/-- Read a Borel–Moore section as a transposed class with dualizing coefficients
on the ambient scheme. -/
def supportedDualizingTranspose (f : X ⟶ Y) (α : BorelMooreSection ℓ X) :
    (P f).obj (𝟙_ (D X)) ⟶ dualizingComplex' ℓ Y :=
  supportedTranspose ℓ f (α ≫ (dualizingComplexComp ℓ f).inv)

theorem borelMooreOfSupportedTranspose_supportedDualizingTranspose (f : X ⟶ Y)
    (α : BorelMooreSection ℓ X) :
    borelMooreOfSupportedTranspose ℓ f (supportedDualizingTranspose ℓ f α) = α := by
  simp only [borelMooreOfSupportedTranspose, supportedDualizingTranspose, supportedTranspose,
    Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem supportedDualizingTranspose_borelMooreOfSupportedTranspose (f : X ⟶ Y)
    (ξ : (P f).obj (𝟙_ (D X)) ⟶ dualizingComplex' ℓ Y) :
    supportedDualizingTranspose ℓ f (borelMooreOfSupportedTranspose ℓ f ξ) = ξ := by
  simp only [borelMooreOfSupportedTranspose, supportedDualizingTranspose, supportedTranspose,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]

end Langlands.Henniart.Laumon
