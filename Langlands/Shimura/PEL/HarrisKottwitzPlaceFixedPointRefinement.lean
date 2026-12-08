import Langlands.Geometry.EtaleFrobeniusLocalRefinement
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
import Langlands.Shimura.PEL.HarrisKottwitzTameHeckeSpecialFibre

/-! # Fixed-point sums on refinements of place correspondences -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation Langlands.Geometry Langlands.Shimura.Coefficients
open EtaleDerivedSections EtaleInverseImage EtaleCorrespondenceCoefficientRefinement
open EtaleFrobeniusCorrespondenceLefschetz

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R

private theorem fixedPointSum_refinement_twice
    (K : Type u) [Field K] [Algebra R K] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {X₀ X₁ X₂ C₀ C₁ C₂ D₀ D₁ : Scheme.{u}}
    (p₁ : X₁ ⟶ X₀) (p₂ : X₂ ⟶ X₁) (q₁ : C₁ ⟶ C₀) (q₂ : C₂ ⟶ C₁)
    (r₁ : D₁ ⟶ D₀) {Γ : Type u} [Group Γ] [Fintype Γ]
    (P : Action C₂.Etale Γ) (hP : IsFiniteGeometricTorsor C₂ P) (r₂ : P.V.left ⟶ D₁)
    (π₀ : D₀ ⟶ C₀) (π₁ : D₁ ⟶ C₁)
    (hπ₁ : π₁ ≫ q₁ = r₁ ≫ π₀) (hπ₂ : P.V.hom ≫ q₂ = r₂ ≫ π₁)
    {a₀ b₀ : C₀ ⟶ X₀} {a₁ b₁ : C₁ ⟶ X₁} {a₂ b₂ : C₂ ⟶ X₂}
    {a₁' b₁' : D₁ ⟶ X₁} {a₂' b₂' : P.V.left ⟶ X₂}
    (ha₁ : a₁ ≫ p₁ = q₁ ≫ a₀) (hb₁ : b₁ ≫ p₁ = q₁ ≫ b₀)
    (ha₂ : a₂ ≫ p₂ = q₂ ≫ a₁) (hb₂ : b₂ ≫ p₂ = q₂ ≫ b₁)
    (ha₁' : a₁' ≫ p₁ = r₁ ≫ π₀ ≫ a₀) (hb₁' : b₁' ≫ p₁ = r₁ ≫ π₀ ≫ b₀)
    (ha₂' : a₂' ≫ p₂ = r₂ ≫ a₁') (hb₂' : b₂' ≫ p₂ = r₂ ≫ b₁')
    (ha₁c : π₁ ≫ a₁ = a₁') (hb₁c : π₁ ≫ b₁ = b₁')
    (ha₂c : P.V.hom ≫ a₂ = a₂') (hb₂c : P.V.hom ≫ b₂ = b₂')
    {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R} (w : L ⋙ I[b₀] ⟶ L ⋙ I[a₀])
    (s : X₂ ⟶ Spec (.of Ω)) {F : X₂ ⟶ X₂}
    (φ : ((L ⋙ I[p₁]) ⋙ I[p₂]) ⋙ I[F] ⟶ (L ⋙ I[p₁]) ⋙ I[p₂])
    [Finite (fixedPoints s a₂' b₂' F)] :
    fixedPointSum K s φ
        (correspondenceCoefficient ha₂' hb₂'
          (correspondenceCoefficient ha₁' hb₁' (refinedCoefficient π₀ w))) =
      Fintype.card Γ • fixedPointSum K s φ
        (correspondenceCoefficient ha₂ hb₂ (correspondenceCoefficient ha₁ hb₁ w)) := by
  subst a₁' b₁' a₂' b₂'
  rw [correspondenceCoefficient_refinement p₁ q₁ r₁ π₁ π₀ hπ₁ ha₁ hb₁ ha₁' hb₁',
    correspondenceCoefficient_refinement p₂ q₂ r₂ P.V.hom π₁ hπ₂ ha₂ hb₂ ha₂' hb₂']
  exact fixedPointSum_torsor_refinement K s φ _ P hP

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
variable {X C : Scheme.{u}}

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "t₀" => Spec.map (CommRingCat.ofHom (residue O))

variable (fX : X ⟶ Spec (.of O)) (fC : C ⟶ Spec (.of O))
variable (a b : C ⟶ X) (ha : a ≫ fX = fC) (hb : b ≫ fX = fC)
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R}

local notation "p₀" => pullback.fst fX t₀
local notation "p" => placeGeometricSpecialToClosedFibre v fX
local notation "s" => placeGeometricSpecialToResidueClosure v fX
local notation "L₀" => L ⋙ I[p₀]
local notation "Frob[" j "]" => placeGeometricSpecialFrobenius v fX j
local notation "φ[" j "]" =>
  (Functor.associator L₀ I[p] I[Frob[j]]).hom ≫
    whiskerLeft L₀ (frobeniusCoefficient (𝒪 := R) (placeClosedFibreStructure v fX) p Frob[j] j
      (placeGeometricSpecialFrobenius_closed v fX j))

/-- Sum of local Frobenius traces after restricting a place-model correspondence
to the closed fibre and then to the geometric special fibre. -/
def placeModelFixedPointSum (K : Type u) [Field K] [Algebra R K]
    (w : L ⋙ I[b] ⟶ L ⋙ I[a]) (j : ℕ) : K :=
  let w₀ := correspondenceCoefficient (𝒪 := R) (L := L)
    (placeClosedFibreMap_fst v fX fC a ha) (placeClosedFibreMap_fst v fX fC b hb) w
  let wg := correspondenceCoefficient (𝒪 := R) (L := L₀)
    (placeGeometricSpecialFibreMap_closed v fX fC a ha)
    (placeGeometricSpecialFibreMap_closed v fX fC b hb) w₀
  fixedPointSum (𝒪 := R) K s (Fj := Frob[j])
    (c₁' := placeGeometricSpecialFibreMap v fX fC a ha)
    (c₂' := placeGeometricSpecialFibreMap v fX fC b hb)
    (S := L₀ ⋙ I[p]) φ[j] wg

variable {Γ : Type u} [Group Γ] [Fintype Γ]
variable (Q : Action C.Etale Γ) (fQ : Q.V.left ⟶ Spec (.of O))
variable (hQ : Q.V.hom ≫ fC = fQ)

local notation "ha'" => (show (Q.V.hom ≫ a) ≫ fX = fQ by rw [Category.assoc, ha, hQ])
local notation "hb'" => (show (Q.V.hom ≫ b) ≫ fX = fQ by rw [Category.assoc, hb, hQ])

/-- A finite geometric torsor over the correspondence multiplies its model
fixed-point sum by the cardinality of the deck group. -/
theorem placeModelFixedPointSum_torsor_refinement (hT : IsFiniteGeometricTorsor C Q)
    (K : Type u) [Field K] [Algebra R K] (w : L ⋙ I[b] ⟶ L ⋙ I[a]) (j : ℕ)
    [Finite (fixedPoints s
      (placeGeometricSpecialFibreMap v fX fQ (Q.V.hom ≫ a) ha')
      (placeGeometricSpecialFibreMap v fX fQ (Q.V.hom ≫ b) hb') Frob[j])] :
    placeModelFixedPointSum v fX fQ (Q.V.hom ≫ a) (Q.V.hom ≫ b) ha' hb'
        K (refinedCoefficient Q.V.hom w) j =
      Fintype.card Γ • placeModelFixedPointSum v fX fC a b ha hb K w j := by
  let := placeClosedResidueAlgebra v
  let := placeClosedResidue_isAlgClosure v
  let : IsAlgClosed (LocalResidueClosure v) := IsAlgClosure.isAlgClosed (ResidueField O)
  exact fixedPointSum_refinement_twice K p₀ p (pullback.fst fC t₀)
    (placeGeometricSpecialToClosedFibre v fC)
    (pullback.fst fQ t₀) (placeSpecialAction v fC Q fQ hQ)
    (placeSpecialAction_isFiniteGeometricTorsor v fC Q fQ hQ hT)
    (placeGeometricSpecialToClosedFibre v fQ) Q.V.hom
    (placeClosedFibreMap v fC fQ Q.V.hom hQ)
    (placeClosedFibreMap_fst v fC fQ Q.V.hom hQ)
    (placeGeometricSpecialFibreMap_closed v fC fQ Q.V.hom hQ)
    (placeClosedFibreMap_fst v fX fC a ha) (placeClosedFibreMap_fst v fX fC b hb)
    (placeGeometricSpecialFibreMap_closed v fX fC a ha)
    (placeGeometricSpecialFibreMap_closed v fX fC b hb)
    (placeClosedFibreMap_fst v fX fQ (Q.V.hom ≫ a) ha')
    (placeClosedFibreMap_fst v fX fQ (Q.V.hom ≫ b) hb')
    (placeGeometricSpecialFibreMap_closed v fX fQ (Q.V.hom ≫ a) ha')
    (placeGeometricSpecialFibreMap_closed v fX fQ (Q.V.hom ≫ b) hb')
    (placeClosedFibreMap_comp v fX fC fQ a ha Q.V.hom hQ)
    (placeClosedFibreMap_comp v fX fC fQ b hb Q.V.hom hQ)
    (placeGeometricSpecialFibreMap_comp v fX fC a ha fQ Q.V.hom hQ _ ha' rfl)
    (placeGeometricSpecialFibreMap_comp v fX fC b hb fQ Q.V.hom hQ _ hb' rfl)
    w s φ[j]

end Langlands.Shimura.PEL.HarrisKottwitz
