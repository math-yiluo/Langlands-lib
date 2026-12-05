import Langlands.Correspondence.Laumon.PointStalkActionTransfer
import Langlands.Correspondence.Laumon.VanishingStalkActionComparison
import Langlands.Tactic.OpaqueExpand

/-!
# Equivariant stalks from a comparison of vanishing cycles

A comparison `Θ : Lm^* G ≅ B[2]` along a map `m` of strict special fibres induces, at points
`x ↦ y = x ≫ m`, an isomorphism from the stalk cohomology of `G` at `y` in degree `-1` to the
stalk cohomology of `B` at `x` in degree `1`. If `Θ` intertwines the arithmetic maps, so does
this isomorphism. Applied to the chart comparison of Laumon's Lemme (2.4.2.1)(ii), this identifies
the degree `-1` stalk at the image of the closed pair of the vanishing cycles of the shifted
extended Fourier kernel `B̄_K[1]` on the global chart with the local Fourier stalk, compatibly with
the arithmetic actions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Generic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (.of A)) (f₂ : X₂ ⟶ Spec (.of A))
  (m : strictChartSpecial ι f₁ ⟶ strictChartSpecial ι f₂)
  (G : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f₂)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f₂))))
  (B : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f₁)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f₁))))
  (Θ : L((m)^*⟦Λ⟧).obj G ⟶ B⟦(2 : ℤ)⟧) [IsIso Θ]
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f₁)
  (y : Spec (.of F) ⟶ strictChartSpecial ι f₂) (h : x ≫ m = y)

/-- The isomorphism from the stalk cohomology of `G` at `y` in degree `-1` to the stalk
cohomology of `B` at `x` in degree `1` induced by an isomorphism `Θ : Lm^* G ⟶ B[2]`, for `x ≫ m = y`. -/
def chartComparisonStalkIso :
    pointStalkCohomology Λ f₂ G y (-1) ≅ pointStalkCohomology Λ f₁ B x 1 :=
  (pointStalkCohomologyPullbackIso Λ f₁ f₂ m G x y h (-1)).symm ≪≫
    pointStalkCohomologyMapIso Λ f₁ (asIso Θ) x (-1) ≪≫
    pointStalkCohomologyShiftIso Λ f₁ B x 2 (-1) 1 (by norm_num)

/-- **Equivariance of the stalk isomorphism**: if `Θ` intertwines the maps on `Lm^* G` obtained
from `actG σ` through the pullback comparison with the shift of `actB σ`, then
`chartComparisonStalkIso` intertwines the actions of `σ` on the stalk cohomologies. -/
theorem chartComparisonStalkIso_hom_comm
    (actG : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj G ⟶ G)
    (actB : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj B ⟶ B)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (sq : CommSq m (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) m)
    (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj (L((m)^*⟦Λ⟧).obj G) ⟶ L((m)^*⟦Λ⟧).obj G)
    (hact : act₁ σ hσ = (pullbackSquareComparison Λ sq).hom.app G ≫ L((m)^*⟦Λ⟧).map (actG σ hσ))
    (hΘ : L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map Θ ≫
        (L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).commShiftIso (2 : ℤ)).hom.app B ≫
        (actB σ hσ) ⟦(2 : ℤ)⟧' =
      (pullbackSquareComparison Λ sq).hom.app G ≫ L((m)^*⟦Λ⟧).map (actG σ hσ) ≫ Θ)
    (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hy : y ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ y) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (pointStalkAction Λ f₂ G actG y σ hσ τ hy) ≫
        (chartComparisonStalkIso Λ f₁ f₂ m G B Θ x y h).hom =
      (chartComparisonStalkIso Λ f₁ f₂ m G B Θ x y h).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 1).map
          (pointStalkAction Λ f₁ B actB x σ hσ τ hx) := by
  let act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj (B⟦(2 : ℤ)⟧) ⟶ B⟦(2 : ℤ)⟧ :=
    fun σ hσ => (L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).commShiftIso (2 : ℤ)).hom.app B ≫
      (actB σ hσ) ⟦(2 : ℤ)⟧'
  have w : act₁ σ hσ ≫ (asIso Θ).hom =
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map (asIso Θ).hom ≫ act' σ hσ := by
    rw [asIso_hom, hact, Category.assoc]
    exact hΘ.symm
  have h₁ := pointStalkCohomologyPullbackIso_hom_comm Λ m σ hσ sq G actG act₁ hact x y h τ hx hy
    (-1)
  have h₂ := pointStalkCohomologyMapIso_hom_comm Λ x σ hσ τ hx (asIso Θ) act₁ act' w (-1)
  have h₃ := pointStalkCohomologyShiftIso_hom_comm Λ x σ hσ τ hx B actB 2 (-1) 1 (by norm_num)
    act' rfl
  have h₁' : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (pointStalkAction Λ f₂ G actG y σ hσ τ hy) ≫
        (pointStalkCohomologyPullbackIso Λ f₁ f₂ m G x y h (-1)).inv =
      (pointStalkCohomologyPullbackIso Λ f₁ f₂ m G x y h (-1)).inv ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
          (pointStalkAction Λ f₁ (L((m)^*⟦Λ⟧).obj G) act₁ x σ hσ τ hx) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
  simp only [chartComparisonStalkIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁', reassoc_of% h₂, h₃]

end Generic


section LocalFourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

/-- The isomorphism from the degree `-1` stalk of the global vanishing cycles of `B̄_K[1]` at the
image of the closed pair to the local Fourier stalk of `V`, induced by an invertible comparison
`Θ` of vanishing cycles on the strict local special fibre (as in
`LocalFourierChartComparisonStatement`). -/
def localFourierChartStalkIso (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) [IsIso Θ] :
    pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (φ.globalChart k)
        (localFourierGlobalVanishingCycles ℓ ψ φ K) (localFourierGlobalStrictPoint k φ) (-1) ≅
      localFourierStalk ℓ ψ φ (localFourierInput ℓ V) :=
  chartComparisonStalkIso (Profinite.padicAlgClRingObj ℓ) (localFourierChart k) (φ.globalChart k)
    (strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
      (localFourierGlobalChartMap_comp k φ))
    (localFourierGlobalVanishingCycles ℓ ψ φ K)
    (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)))
    Θ (localFourierStrictPoint k) (localFourierGlobalStrictPoint k φ)
    (localFourierStrictPoint_comp k φ)

set_option maxHeartbeats 400000 in
/-- **Equivariance of the chart stalk isomorphism.** If `Θ` is equivariant in the sense of
`IsLocalFourierChartEquivariant`, the isomorphism `localFourierChartStalkIso` intertwines the
action of the global system on the degree `-1` global stalk with the action of the local system
on the local Fourier stalk. -/
theorem localFourierChartStalkIso_hom_comm
    (S : VanishingCyclesMaps (endStrictRingHom k) (φ.globalChart k)) (T : LocalFourierSystem k)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) [IsIso Θ]
    (hΘ : IsLocalFourierChartEquivariant ℓ ψ φ S T K
      ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) Θ)
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map (localFourierGlobalStalkAction ℓ ψ φ S K σ) ≫
        (localFourierChartStalkIso ℓ ψ φ K V Θ).hom =
      (localFourierChartStalkIso ℓ ψ φ K V Θ).hom ≫
        localFourierStalkAction ℓ ψ φ T (localFourierInput ℓ V) σ := by
  refine (hΘ σ).elim fun sq hsq => ?_
  have E := opaque_app% [pointStalkComplex, pointStalkCohomology, IsLocalFourierChartEquivariant,
      pulledBackActionMaps]
    (chartComparisonStalkIso_hom_comm (Profinite.padicAlgClRingObj ℓ) (localFourierChart k)
      (φ.globalChart k) _ _ _ Θ (localFourierStrictPoint k) (localFourierGlobalStrictPoint k φ)
      (localFourierStrictPoint_comp k φ)
      (S.act _ ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K))
      (T.1.act _ ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)))
      σ (strictRingGalois_comp_endStrictRingHom σ) sq
      (pulledBackActionMaps _ _ (fun σ' _ => (hΘ σ').fst) _
        (S.act _ ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K))) rfl
      (by opaque_cast [] hsq) (strictResidueGalois σ) (rationalStrictChartPoint_galois _ _ σ)
      (rationalStrictChartPoint_galois _ _ σ))
  opaque_cast [localFourierGlobalStalkAction, localFourierStalkAction, rationalPointStalkAction,
    localFourierStalk, localFourierVanishingCycles, pointStalkComplex, pointStalkCohomology,
    localFourierChartStalkIso] E

end LocalFourier

end Langlands.Henniart.Laumon
