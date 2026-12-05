import Langlands.Correspondence.Laumon.LocalFourierStalkTransport
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Tactic.CongrMemo

/-!
# The degree-one stalk of a local Fourier transform as a global stalk

An equivariant comparison `Θ : Lg^* Φ_glob ≅ P⟦2⟧` of the global vanishing cycles of a phase with
the shifted local vanishing cycles, as in `LocalFourierChartComparisonStatement`, identifies the
degree `−1` stalk of the global vanishing cycles at the image of the closed pair with the
degree-one stalk `localFourierStalk` of the local vanishing cycles, compatibly with the arithmetic
actions.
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

section General

variable {D : Type*} [Category D]

/-- Composing two intertwining maps of transports. -/
theorem transport_comp_intertwine (LT : D ⥤ D) {X Y Z : D} (T₂ : LT.obj X ⟶ X)
    (T₁ : LT.obj Y ⟶ Y) (R : LT.obj Z ⟶ Z) (a : X ⟶ Y) (b : Y ⟶ Z)
    (h₁ : T₂ ≫ a = LT.map a ≫ T₁) (h₂ : T₁ ≫ b = LT.map b ≫ R) :
    T₂ ≫ (a ≫ b) = LT.map (a ≫ b) ≫ R := by
  rw [reassoc_of% h₁, h₂, Functor.map_comp, Category.assoc]

variable {M : Type*} [Category M] [HasShift D ℤ]

/-- An endomorphism intertwined, through `Ψ : X ⟶ Y⟦n⟧`, with the shift of another induces on
`H(X)` and `H'(Y)` intertwined endomorphisms, for `ι : shift ⋙ H ≅ H'`. -/
theorem homology_shift_intertwine (n : ℤ) (H H' : D ⥤ M) (ι : shiftFunctor D n ⋙ H ≅ H')
    {X Y : D} (Ψ : X ⟶ (shiftFunctor D n).obj Y) (E₂ : X ⟶ X) (E₁ : Y ⟶ Y)
    (h : E₂ ≫ Ψ = Ψ ≫ (shiftFunctor D n).map E₁) :
    H.map E₂ ≫ (H.map Ψ ≫ ι.hom.app Y) = (H.map Ψ ≫ ι.hom.app Y) ≫ H'.map E₁ := by
  rw [← H.map_comp_assoc, h, H.map_comp, Category.assoc, Category.assoc]
  congr 1
  exact ι.hom.naturality E₁

end General

/-- Composing two maps intertwining endomorphisms. -/
theorem comp_intertwine {D : Type*} [Category D] {X Y Z : D} (E₂ : X ⟶ X) (E' : Y ⟶ Y)
    (E₁ : Z ⟶ Z) (a : X ⟶ Y) (b : Y ⟶ Z) (h₁ : E₂ ≫ a = a ≫ E') (h₂ : E' ≫ b = b ≫ E₁) :
    E₂ ≫ (a ≫ b) = (a ≫ b) ≫ E₁ := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

section Generic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι₀ : A →+* endStrictRing k}
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (g : strictChartSpecial ι₀ f₁ ⟶ strictChartSpecial ι₀ f₂)
  (C₁ : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₁)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι₀ f₁))))
  (C₂ : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₂)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι₀ f₂)))) (n : ℤ)
  (Θ : L((g)^*⟦Λ⟧).obj C₂ ⟶ (shiftFunctor _ n).obj C₁)
  {F : Type u} [CommRing F] (x₁ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₁)
  (x₂ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₂) (hx : x₁ ≫ g = x₂)

/-- The map `Lx₂^* C₂ ≅ Lx₁^* Lg^* C₂ ⟶ Lx₁^*(C₁⟦n⟧) ≅ (Lx₁^* C₁)⟦n⟧` of stalks induced by a
comparison `Θ : Lg^* C₂ ⟶ C₁⟦n⟧`, for points with `x₁ ≫ g = x₂`. -/
def stalkComparisonMap :
    L((x₂)^*⟦Λ⟧).obj C₂ ⟶ (shiftFunctor _ n).obj (L((x₁)^*⟦Λ⟧).obj C₁) :=
  ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map Θ) ≫
    (L((x₁)^*⟦Λ⟧).commShiftIso n).hom.app C₁

instance [IsIso Θ] : IsIso (stalkComparisonMap Λ g C₁ C₂ n Θ x₁ x₂ hx) := by
  unfold stalkComparisonMap
  infer_instance

/-- The map of stalk coefficient complexes induced by `stalkComparisonMap`, followed by the shift
compatibility `pointSectionsShiftIso`. -/
def stalkComplexComparison :
    pointStalkComplex Λ f₂ C₂ x₂ ⟶ (shiftFunctor _ n).obj (pointStalkComplex Λ f₁ C₁ x₁) :=
  pointComplexMap Λ (stalkComparisonMap Λ g C₁ C₂ n Θ x₁ x₂ hx) ≫
    (pointSectionsShiftIso Λ _ n).hom

instance [IsIso Θ] : IsIso (stalkComplexComparison Λ g C₁ C₂ n Θ x₁ x₂ hx) := by
  unfold stalkComplexComparison
  infer_instance

/-- The identification of the degree `a` stalk cohomology of `C₂` at `x₂` with the degree
`b = n + a` stalk cohomology of `C₁` at `x₁` induced by an invertible comparison
`Θ : Lg^* C₂ ≅ C₁⟦n⟧`. -/
def stalkComparisonIso [IsIso Θ] (a b : ℤ) (hab : n + a = b) :
    (DerivedCategory.homologyFunctor _ a).obj (pointStalkComplex Λ f₂ C₂ x₂) ≅
      (DerivedCategory.homologyFunctor _ b).obj (pointStalkComplex Λ f₁ C₁ x₁) :=
  (DerivedCategory.homologyFunctor _ a).mapIso
      (asIso (stalkComplexComparison Λ g C₁ C₂ n Θ x₁ x₂ hx)) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso n a b hab).app _

/-- **The stalk comparison intertwines the stalk actions.** If `Θ : Lg^* C₂ ≅ C₁⟦n⟧`
intertwines the action maps of `σ` along a square `g ≫ s_σ = s_σ ≫ g`, then
`stalkComparisonIso` intertwines the actions `pointStalkAction` of `σ` on the stalk cohomology of
`C₂` at `x₂` and of `C₁` at `x₁`. -/
theorem stalkComparisonIso_comm [IsIso Θ] (a b : ℤ) (hab : n + a = b)
    (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj C₁ ⟶ C₁)
    (act₂ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj C₂ ⟶ C₂)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    (sq : CommSq g (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) g)
    (hΘ : L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map Θ ≫
        (L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app C₁ ≫
          (shiftFunctor _ n).map (act₁ σ hσ) =
      (pullbackSquareComparison Λ sq).hom.app C₂ ≫ L((g)^*⟦Λ⟧).map (act₂ σ hσ) ≫ Θ)
    (τ : F →+* F)
    (hx₁ : x₁ ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₁)
    (hx₂ : x₂ ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₂) :
    (DerivedCategory.homologyFunctor _ a).map (pointStalkAction Λ f₂ C₂ act₂ x₂ σ hσ τ hx₂) ≫
        (stalkComparisonIso Λ g C₁ C₂ n Θ x₁ x₂ hx a b hab).hom =
      (stalkComparisonIso Λ g C₁ C₂ n Θ x₁ x₂ hx a b hab).hom ≫
        (DerivedCategory.homologyFunctor _ b).map
          (pointStalkAction Λ f₁ C₁ act₁ x₁ σ hσ τ hx₁) := by
  have c1 := pointStalkSemilinearTransport_comparison_shift Λ g C₁ C₂ act₁ act₂ n Θ σ hσ sq hΘ
    x₁ x₂ hx τ hx₁ hx₂
  have c2 := pointStalkSemilinearTransport_shiftedActionMaps Λ f₁ C₁ act₁ n x₁ σ hσ τ hx₁
  have c3 := transport_comp_intertwine L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧) _ _ _ _ _ c1 c2
  have c4 := semilinearStalkEndo_naturality Λ τ _ _ _ c3
  have c5 := semilinearStalkEndo_shift Λ τ (L((x₁)^*⟦Λ⟧).obj C₁)
    (pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ hσ τ hx₁) n
  have c6 := comp_intertwine _ _ _ _ _ c4 c5
  exact homology_shift_intertwine n (DerivedCategory.homologyFunctor _ a)
    (DerivedCategory.homologyFunctor _ b)
    ((DerivedCategory.homologyFunctor _ 0).shiftIso n a b hab)
    (stalkComplexComparison Λ g C₁ C₂ n Θ x₁ x₂ hx) _ _ c6

end Generic


section LocalFourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

/-- The identification of the degree `−1` stalk of the global vanishing cycles of a phase at the
image of the closed pair with the degree-one stalk at the closed pair of the local vanishing
cycles of `B`, induced by an invertible comparison `Θ : Lg^* Φ_glob ≅ Φ(B)⟦2⟧`. -/
abbrev localFourierStalkComparisonIso
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (localFourierProduct k)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (localFourierProduct k))))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (shiftFunctor _ (2 : ℤ)).obj (vanishingCycles (Profinite.padicAlgClRingObj ℓ)
        (ι := endStrictRingHom k) (localFourierChart k) B)) [IsIso Θ] :=
  stalkComparisonIso (Profinite.padicAlgClRingObj ℓ) _ _ _ 2 Θ (localFourierStrictPoint k)
    (localFourierGlobalStrictPoint k φ) (localFourierStrictPoint_comp k φ) (-1) 1 (by norm_num)

set_option maxHeartbeats 400000 in
/-- An invertible equivariant chart comparison identifies the degree `−1` stalk of the global
vanishing cycles with the degree-one stalk of the local vanishing cycles, intertwining the action
of the global system with that of the local system. -/
theorem localFourierStalkComparisonIso_comm
    (S : VanishingCyclesMaps (endStrictRingHom k) (φ.globalChart k)) (T : LocalFourierSystem k)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (localFourierProduct k)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (localFourierProduct k))))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (shiftFunctor _ (2 : ℤ)).obj (vanishingCycles (Profinite.padicAlgClRingObj ℓ)
        (ι := endStrictRingHom k) (localFourierChart k) B)) [IsIso Θ]
    (heq : IsLocalFourierChartEquivariant ℓ ψ φ S T K B Θ)
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map (localFourierGlobalStalkAction ℓ ψ φ S K σ) ≫
        (localFourierStalkComparisonIso ℓ ψ φ K B Θ).hom =
      (localFourierStalkComparisonIso ℓ ψ φ K B Θ).hom ≫
        (DerivedCategory.homologyFunctor _ 1).map
          (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
            (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k)
              (localFourierChart k) B)
            (T.1.act (Profinite.padicAlgClRingObj ℓ) B) (localFourierClosedPoint k)
            (localFourierClosedPoint_chart k) σ) := by
  obtain ⟨sq, hsq⟩ := heq σ
  have key := stalkComparisonIso_comm (Profinite.padicAlgClRingObj ℓ) _ _ _ 2 Θ
    (localFourierStrictPoint k) (localFourierGlobalStrictPoint k φ)
    (localFourierStrictPoint_comp k φ) (-1) 1 (by norm_num)
    (T.1.act (Profinite.padicAlgClRingObj ℓ) B)
    (S.act (Profinite.padicAlgClRingObj ℓ) ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K))
    σ (strictRingGalois_comp_endStrictRingHom σ) sq (by congr_memo hsq)
    (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois _ _ σ) (rationalStrictChartPoint_galois _ _ σ)
  unfold rationalPointStalkAction
  congr_memo key

end LocalFourier

end Langlands.Henniart.Laumon
