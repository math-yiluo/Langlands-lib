import Langlands.Geometry.Building.KPMoyPrasadGaloisTransport
import Langlands.Geometry.Building.KPMoyPrasadProductExistenceProof
import Langlands.Geometry.Building.KPMoyPrasadGaloisRootFormula
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasadGalois
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadOrderedFactorsProof
import Langlands.Geometry.Building.KPMoyPrasadRestrictionAssemblyProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadLieGradingProof
import Langlands.Geometry.Building.KPMoyPrasadRootComparisonProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof
import Langlands.Geometry.Building.KPUnramifiedRootBlockGaloisProof
import Langlands.Geometry.Building.KPUnramifiedCentralizerTorusGaloisProof

/-! # Galois-equivariant comparisons at the distinguished unramified lift -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

universe u

namespace MoyPrasadHom

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] {J : Subgroup Γ} {R S : AddSubgroup V}

/-- Equivariance on representatives gives a commuting square. -/
theorem commutes_of_conjugate_representatives
    (f : Γ →* Γ) (d : V →+ V) (φ : MoyPrasadHom J R S)
    (h : ∀ (g : J) (X : R), φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (hg : f g ∈ J) (hX : d X ∈ R),
        φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) :
    Commutes f d φ φ := by
  intro g g' hg X Y hY hX
  obtain ⟨hg', hY', he⟩ := h g X hX
  rw [show g' = ⟨_, hg'⟩ from Subtype.ext hg, show Y = ⟨_, hY'⟩ from Subtype.ext hY]
  exact he

/-- A comparison with the deeper subgroup as kernel, equivariant for the given actions. -/
def HasEquivariantComparison (J J' : Subgroup Γ) (R S : AddSubgroup V) {Action : Type*}
    (f : Action → Γ →* Γ) (d : Action → V →+ V) : Prop :=
  ∃ φ : MoyPrasadHom J R S, Function.Surjective φ ∧ φ.ker = J'.subgroupOf J ∧
    ∀ σ, Commutes (f σ) (d σ) φ φ

theorem HasEquivariantComparison.intro
    {J J' : Subgroup Γ} {R S : AddSubgroup V} {Action : Type*}
    {f : Action → Γ →* Γ} {d : Action → V →+ V}
    (φ : MoyPrasadHom J R S) (hsurj : Function.Surjective φ) (hker : φ.ker = J'.subgroupOf J)
    (hgal : ∀ σ, Commutes (f σ) (d σ) φ φ) :
    HasEquivariantComparison J J' R S f d :=
  ⟨φ, hsurj, hker, hgal⟩

theorem hasEquivariantComparison_of_representatives
    (J J' : Subgroup Γ) (R S : AddSubgroup V) {Action : Type*}
    (f : Action → Γ →* Γ) (d : Action → V →+ V)
    (φ : MoyPrasadHom J R S) (hsurj : Function.Surjective φ) (hker : φ.ker = J'.subgroupOf J)
    (hgal : ∀ (σ : Action) (g : J) (X : R), φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (hg : f σ g ∈ J) (hX : d σ X ∈ R),
        φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) :
    HasEquivariantComparison J J' R S f d :=
  HasEquivariantComparison.intro φ hsurj hker
    (fun σ => commutes_of_conjugate_representatives (f σ) (d σ) φ (hgal σ))

end MoyPrasadHom

namespace ParahoricBuildingData

set_option quotPrecheck false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (x : P.Apartment)

local notation "K" => inertiaFixedField F
local notation "H" => baseChanged F K G
local notation "L" => P.unramifiedApartmentLift.2
local notation "B" => (L).buildingData
local notation "J" => (B).minimalCongruentMoyPrasad (L).centralizer_isTorus ((L).e x)
local notation "V" => (B).moyPrasadDepthLie (L).centralizer_isTorus ((L).e x)

private local instance : IsAffineHom (H).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

/-- At the chosen lift there is a surjective unramified comparison with the deeper
point group as kernel and commuting with the coefficient Galois action. -/
abbrev HasGaloisMoyPrasadHom (r s : ℝ≥0) : Prop :=
  MoyPrasadHom.HasEquivariantComparison (J r) (J s) (V r).toAddSubgroup (V s).toAddSubgroup
    (fun σ => (rationalConjugate F K G σ).toMonoidHom) (genericLieGaloisMap G)

private theorem transported_representatives {A D N : Type*} {S T : Type*}
    [SetLike S A] [SetLike T D] {U : S} {W : T}
    (φ : U → N) (q : W → N) {g g' : A} {X X' : D}
    (eg : g = g') (eX : X = X')
    (h : ∃ (hg : g ∈ U) (hX : X ∈ W), φ ⟨g, hg⟩ = q ⟨X, hX⟩) :
    ∃ (hg : g' ∈ U) (hX : X' ∈ W), φ ⟨g', hg⟩ = q ⟨X', hX⟩ := by
  subst g'
  subst X'
  exact h

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem hasGaloisMoyPrasadHom_of_product
    (hExistence : UnramifiedMoyPrasadProductExistenceStatement.{u})
    {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : HasWeaklyInducedMaximallySplitTorus F G) :
    P.HasGaloisMoyPrasadHom x r s := by
  let A := P.unramifiedApartmentLift.2
  have hW := A.buildingData.centralizer_isWeaklyInduced A.centralizer_isTorus hWeak
  have hExist := hExistence F _ A.buildingData A.centralizer_isTorus
    (A.e x) r s hr hrs hs hW
  obtain ⟨φ, hφ, hsurj, hker, -⟩ := hExist
  let : Smooth (H).X.hom := A.buildingData.isConnectedReductive.smooth
  have hgal := A.moyPrasadGalois_of_weaklyInducedGalois
    minimalCongruentMoyPrasadOfWeaklyInduced_galois x hφ
  refine MoyPrasadHom.hasEquivariantComparison_of_representatives
    (J r) (J s) (V r).toAddSubgroup (V s).toAddSubgroup
    (fun σ => (rationalConjugate F K G σ).toMonoidHom) (genericLieGaloisMap G) φ hsurj hker ?_
  intro σ g X h
  obtain ⟨hg, hX, he⟩ := hgal σ g X h
  exact ⟨hg, hX, he⟩

/-- Alternative (1) is Galois-equivariant at the chosen lift by equivariance of
the specified torus and root product comparison. -/
theorem hasGaloisMoyPrasadHom_of_weaklyInduced {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : HasWeaklyInducedMaximallySplitTorus F G) :
    P.HasGaloisMoyPrasadHom x r s := by
  have hProduct := moyPrasadProductExistence.{u} unramifiedMoyPrasadOrderedFactors
    unramifiedMoyPrasadRestrictionAssembly unramifiedMoyPrasadLieGrading unramifiedMoyPrasadRootComparison
  exact hasGaloisMoyPrasadHom_of_product P x hProduct.1 hr hrs hs hWeak

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- For `s ≤ 2r` and `s ≤ r + 1`, equivariance of the torus and root-block
comparisons gives equivariance of the assembled comparison. -/
theorem hasGaloisMoyPrasadHom_of_assembly {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) (hs' : s ≤ r + 1) :
    P.HasGaloisMoyPrasadHom x r s := by
  let A := P.unramifiedApartmentLift.2
  let M := A.buildingData.moyPrasadDepthModel A.centralizer_isTorus (A.e x)
  have hTorus := @unramifiedCentralizerTorusGalois F _ _ _ _ G _ P P.unramifiedApartmentLift.1
    A r s hr hrs hs (Or.inr hs')
  have hRoot := @unramifiedRootBlockGalois F _ _ _ _ G _ P P.unramifiedApartmentLift.1 A x
    r s hr hrs hs (M r).model (M s).model (M r).smooth (M s).smooth (M r).points_eq (M s).points_eq
  have assembleOverField :=
    @unramifiedMoyPrasadAssemblyStatement unramifiedMoyPrasadOrderedFactors
      unramifiedMoyPrasadLieGrading F _ _ _ _
  have assembleAtLift := @assembleOverField _ _ A.buildingData A.centralizer_isTorus
    (A.e x) r s hr hrs hs
  have assembleForModels := assembleAtLift (M r).model (M s).model
    (M r).smooth (M s).smooth (M r).points_eq (M s).points_eq
  have assembleWithActions := assembleForModels (K ≃ₐ[F] K)
    (fun σ => (rationalConjugate F K G σ).toMonoidHom) (genericLieGaloisMap G)
  have assembleWithTorus := assembleWithActions (by
    obtain ⟨φ, hsurj, hker, hgal⟩ := hTorus
    with_reducible
      refine ⟨φ, hsurj, hker, ?_⟩
      intro σ g X h
      exact transported_representatives
        (U := A.buildingData.torusImageWith
          (A.buildingData.minimalCongruentTorusFiltration A.centralizer_isTorus) r)
        (W := (A.buildingData.minimalCongruentTorusLie A.centralizer_isTorus r).toAddSubgroup)
        (⇑φ) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
        (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K G σ)) _).symm
        (genericLieGaloisMap_apply G σ X).symm (hgal σ g X h))
  have hAssembled := assembleWithTorus (by
    obtain ⟨φ, hφ, hgal⟩ := hRoot
    with_reducible
      refine ⟨φ, hφ, ?_⟩
      intro σ a g X h
      refine Exists.imp ?_ (hgal σ a g X h)
      intro b hb
      exact transported_representatives
        (U := A.buildingData.rootBlockSubgroup (A.e x) r b.1)
        (W := ((M r).model.lieLattice ⊓ A.buildingData.rootLieSpace b.1).toAddSubgroup)
        (⇑(φ b)) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
        (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K G σ)) _).symm
        (genericLieGaloisMap_apply G σ X).symm hb)
  obtain ⟨φ, hsurj, hker, hgal⟩ := hAssembled
  have hlift :=
    MoyPrasadHom.hasEquivariantComparison_of_representatives
      (A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) r)
      (A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) s)
      (M r).model.lieLattice.toAddSubgroup (M s).model.lieLattice.toAddSubgroup
      (fun σ => (rationalConjugate F K G σ).toMonoidHom) (genericLieGaloisMap G) φ hsurj hker hgal
  exact hlift

end ParahoricBuildingData

end Langlands.Geometry.Building
