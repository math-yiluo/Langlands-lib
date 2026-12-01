import Langlands.AlgebraicGeometry.AffineDeRhamProductCrossCupH2
import Langlands.AlgebraicGeometry.AffineDeRhamProductPullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamChernPullback

/-! # Naturality of the degree-two de Rham product isomorphism -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HomologicalComplex
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxRecDepth 1024

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

section Generic

variable {R : Type u} [CommRing R]

/-- The value on cycles of the cycle map of a morphism of module complexes. -/
lemma iCycles_cyclesMap_hom {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (ψ : K ⟶ L) (i : ι) (x : K.cycles i) : L.iCycles i (cyclesMap ψ i x) = (ψ.f i).hom (K.iCycles i x) :=
  ConcreteCategory.congr_hom (cyclesMap_i ψ i) x

/-- A square of degree-two cohomology maps commutes when, on cycles, the two
composites of the underlying cochain maps agree. All maps are variables. -/
lemma homologyMap_natural_of_cochains {S S' A A' C C' : HomologicalComplex (ModuleCat.{u} R) up}
    (Φ : S ⟶ S') (φ : A ⟶ C) (φ' : A' ⟶ C') (Cp : C ⟶ C')
    (E : S.homology 2 ⟶ A.homology 2) (E' : S'.homology 2 ⟶ A'.homology 2)
    (e : S.cycles 2 ⟶ A.cycles 2) (e' : S'.cycles 2 ⟶ A'.cycles 2)
    (hE : ∀ z, E (S.homologyπ 2 z) = A.homologyπ 2 (e z))
    (hE' : ∀ z, E' (S'.homologyπ 2 z) = A'.homologyπ 2 (e' z))
    (hnat : ∀ z, φ'.f 2 (A'.iCycles 2 (e' (cyclesMap Φ 2 z))) =
      (Cp.f 2).hom (φ.f 2 (A.iCycles 2 (e z))))
    (w : S.homology 2) :
    homologyMap φ' 2 (E' (homologyMap Φ 2 w)) = homologyMap Cp 2 (homologyMap φ 2 (E w)) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (S.homologyπ 2)).1 inferInstance w
  have nat : ∀ {K L : HomologicalComplex (ModuleCat.{u} R) up} (ψ : K ⟶ L) (x : K.cycles 2),
      homologyMap ψ 2 (K.homologyπ 2 x) = L.homologyπ 2 (cyclesMap ψ 2 x) := fun ψ x => by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ 2) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact h
  have ic : ∀ {K L : HomologicalComplex (ModuleCat.{u} R) up} (ψ : K ⟶ L) (x : K.cycles 2),
      L.iCycles 2 (cyclesMap ψ 2 x) = ψ.f 2 (K.iCycles 2 x) := fun ψ x =>
    ConcreteCategory.congr_hom (cyclesMap_i ψ 2) x
  rw [nat Φ, hE', nat φ', hE, nat φ, nat Cp]
  apply congrArg (C'.homologyπ 2)
  apply (ModuleCat.mono_iff_injective (C'.iCycles 2)).1 inferInstance
  rw [ic φ', ic Cp, ic φ]
  exact hnat z

/-- The hom-level form: if the two degree-two isomorphisms factor through
the cochain maps and the explicit quotients, the square of isomorphisms
commutes. All maps are variables. -/
lemma homologyMap_comp_natural_of_cochains
    {S S' A A' C C' : HomologicalComplex (ModuleCat.{u} R) up} {H H' : ModuleCat.{u} R}
    (Φ : S ⟶ S') (φ : A ⟶ C) (φ' : A' ⟶ C') (Cp : C ⟶ C')
    (E : S.homology 2 ⟶ A.homology 2) (E' : S'.homology 2 ⟶ A'.homology 2)
    (e : S.cycles 2 ⟶ A.cycles 2) (e' : S'.cycles 2 ⟶ A'.cycles 2)
    (hE : ∀ z, E (S.homologyπ 2 z) = A.homologyπ 2 (e z))
    (hE' : ∀ z, E' (S'.homologyπ 2 z) = A'.homologyπ 2 (e' z))
    (hnat : ∀ z, φ'.f 2 (A'.iCycles 2 (e' (cyclesMap Φ 2 z))) =
      (Cp.f 2).hom (φ.f 2 (A.iCycles 2 (e z))))
    (I : C.homology 2 ⟶ H) (I' : C'.homology 2 ⟶ H')
    (Ψ : S.homology 2 ⟶ H) (Ψ' : S'.homology 2 ⟶ H') (Pm : H ⟶ H')
    (hΨ : Ψ = E ≫ homologyMap φ 2 ≫ I) (hΨ' : Ψ' = E' ≫ homologyMap φ' 2 ≫ I')
    (hP : ∀ x, Pm (I x) = I' (homologyMap Cp 2 x)) :
    homologyMap Φ 2 ≫ Ψ' = Ψ ≫ Pm := by
  subst hΨ hΨ'
  ext w
  simp only [ConcreteCategory.comp_apply]
  rw [hP]
  exact congrArg I' (homologyMap_natural_of_cochains Φ φ φ' Cp E E' e e' hE hE' hnat w)

end Generic


section Product

variable {R : Type u} [CommRing R] {X Y P X' Y' P' : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  {πX' : X' ⟶ Spec (CommRingCat.of R)} {πY' : Y' ⟶ Spec (CommRingCat.of R)}
  {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'} {πP' : P' ⟶ Spec (CommRingCat.of R)}
  (hπ' : p₁' ≫ πX' = πP') (hP' : IsPullback p₁' p₂' πX' πY')
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (U' : Scheme.AffineOpenCover.{u} X') (V' : Scheme.AffineOpenCover.{u} Y')
  (f : X' ⟶ X) (hf : f ≫ πX = πX') (α : U'.I₀ → U.I₀)
  (hα : ∀ i, coverOpens U' i ≤ f ⁻¹ᵁ coverOpens U (α i))
  (g : Y' ⟶ Y) (hg : g ≫ πY = πY') (β : V'.I₀ → V.I₀)
  (hβ : ∀ j, coverOpens V' j ≤ g ⁻¹ᵁ coverOpens V (β j))
  (k : P' ⟶ P) (hk : k ≫ πP = πP') (hk₁ : k ≫ p₁ = p₁' ≫ f) (hk₂ : k ≫ p₂ = p₂' ≫ g)
  [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]
  [IsSeparated πX'] [IsSeparated πY'] [Finite U'.I₀] [Finite V'.I₀]
  [Smooth πP] [IsSeparated πP] [Smooth πP'] [IsSeparated πP']
  (hAW : Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, u})

local notation "W" => productAffineCover hP U V
local notation "W'" => productAffineCover hP' U' V'
local notation "γ" => Prod.map α β
local notation "hγ" => productAffineCover_le_preimage hP hP' U V U' V' f α hα g β hβ k hk₁ hk₂
local notation "Φ" => tensorOfTotalsMap (exteriorCechBicomplexPullback f hf α hα)
  (exteriorCechBicomplexPullback g hg β hβ)

local notation "A₀" => HomologicalComplex₂.total
  (biCechExteriorBicomplex (coverPreimages p₁ U) (coverPreimages p₂ V) πP) up
local notation "A₁" => HomologicalComplex₂.total
  (biCechExteriorBicomplex (coverPreimages p₁' U') (coverPreimages p₂' V') πP') up

omit [Smooth πP] [IsSeparated πP] [Smooth πP'] [IsSeparated πP'] in
include hg hk₂ in
/-- The cochain identity on the regrouped cycles. -/
theorem productTensorCycles_pullback_comparison
    (z : (tensorOfTotals (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)).cycles 2) :
    (biCechExteriorToAffineProduct hP' U' V' πP').f 2
        ((A₁).iCycles 2 ((productTensorTotalCyclesTwoIso hπ' hP' U' V').hom (cyclesMap (Φ) 2 z))) =
      ((exteriorCechTotalPullback (U := W') (V := W) k hk (γ) (hγ)).f 2).hom
        ((biCechExteriorToAffineProduct hP U V πP).f 2
          ((A₀).iCycles 2 ((productTensorTotalCyclesTwoIso hπ hP U V).hom z))) := by
  rw [productTensorCycles_iso_value hπ' hP' U' V', iCycles_cyclesMap_hom,
    productTensorCycles_iso_value hπ hP U V, ← productTensorToAffineCover_apply hπ' hP' U' V',
    ← productTensorToAffineCover_apply hπ hP U V]
  exact productTensorToAffineCover_pullback hπ hP hπ' hP' U V U' V' f hf α hα g hg β hβ
    k hk hk₁ hk₂ 2 _

include hg hk₂ in
/-- The degree-two product isomorphism is natural for product morphisms with
compatible chart assignments, as an identity of linear maps. -/
theorem productTensorH2Iso_comp_pullback :
    homologyMap (Φ) 2 ≫ (productTensorH2Iso hπ' hP' U' V' hAW).hom =
      (productTensorH2Iso hπ hP U V hAW).hom ≫
        exteriorCechH2Pullback (U := W') (V := W) k hk (γ) (hγ) :=
  homologyMap_comp_natural_of_cochains (Φ) (biCechExteriorToAffineProduct hP U V πP)
    (biCechExteriorToAffineProduct hP' U' V' πP')
    (exteriorCechTotalPullback (U := W') (V := W) k hk (γ) (hγ))
    (productTensorTotalH2Iso hπ hP U V).hom (productTensorTotalH2Iso hπ' hP' U' V').hom
    (productTensorTotalCyclesTwoIso hπ hP U V).hom (productTensorTotalCyclesTwoIso hπ' hP' U' V').hom
    (productTensorTotalH2Iso_homologyπ_apply hπ hP U V)
    (productTensorTotalH2Iso_homologyπ_apply hπ' hP' U' V')
    (productTensorCycles_pullback_comparison hπ hP hπ' hP' U V U' V' f hf α hα g hg β hβ
      k hk hk₁ hk₂)
    (exteriorCechTotalH2Iso πP (W)).hom (exteriorCechTotalH2Iso πP' (W')).hom
    (productTensorH2Iso hπ hP U V hAW).hom (productTensorH2Iso hπ' hP' U' V' hAW).hom
    (exteriorCechH2Pullback (U := W') (V := W) k hk (γ) (hγ))
    (productTensorH2Iso_hom hπ hP U V hAW) (productTensorH2Iso_hom hπ' hP' U' V' hAW)
    (exteriorCechH2Pullback_hom (U := W') (V := W) k hk (γ) (hγ))

include hg hk₂ in
/-- The degree-two product isomorphism is natural for product morphisms with
compatible chart assignments: the tensor of the two factor pullbacks
corresponds to the explicit pullback along the product morphism. -/
theorem productTensorH2Iso_pullback
    (w : (tensorOfTotals (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)).homology 2) :
    (productTensorH2Iso hπ' hP' U' V' hAW).hom (homologyMap (Φ) 2 w) =
      exteriorCechH2Pullback (U := W') (V := W) k hk (γ) (hγ)
        ((productTensorH2Iso hπ hP U V hAW).hom w) := by
  have h := ConcreteCategory.congr_hom (productTensorH2Iso_comp_pullback hπ hP hπ' hP' U V U' V'
    f hf α hα g hg β hβ k hk hk₁ hk₂ hAW) w
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h

end Product

end Langlands.AlgebraicGeometry.AffineCechDeRham
