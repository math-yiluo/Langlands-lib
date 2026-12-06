import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseInputs
import Langlands.Correspondence.Laumon.LocalFourierStalkComparison
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs
import Langlands.Correspondence.Laumon.LocalFourierConcentrationPhases
import Langlands.Correspondence.Laumon.VanishingBaseLineTwistSquare
import Langlands.Correspondence.Laumon.VanishingCyclesActionUniqueness

/-!
# The stalk identification at `(∞, s̄)` for the phase `(∞,0')`

For a representative `e : L(q)^* K ≅ V[1]` at the phase `(∞,0')`, the isomorphism
`localFourierInfinityZeroStalkIso` identifies the degree `−1` stalk at `(∞, s̄)` of the vanishing
cycles of the shifted kernel of `K` on the strict finite chart at the origin with the local Fourier
transform `localFourierInfinityZero ℓ ψ V`. It is the generic stalk comparison
`stalkComparisonIso` of the chart comparison `localFourierChartComparison`.
`localFourierInfinityZeroStalkIso_comm` shows that it intertwines the arithmetic actions, and
`localFourierInfinityZeroStalkIso_naturality` that it is natural in `(K, V, e)`, given the
naturality square of the chart comparisons at the closed pair of the local chart. The module also
proves the naturality of the generic stalk comparison and the shift bookkeeping it needs.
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

section ShiftBookkeeping

variable {D : Type*} [Category D] [HasShift D ℤ]

/-- If `u ≫ E' = E ≫ m⟦1⟧` for isomorphisms `E : P ≅ Q⟦1⟧` and `E' : P' ≅ Q'⟦1⟧`, then the
induced isomorphisms `P⟦-1⟧ ≅ Q` and `P'⟦-1⟧ ≅ Q'` intertwine `u⟦-1⟧` and `m`. -/
theorem shiftNegOneIso_naturality {P P' Q Q' : D} (u : P ⟶ P') (m : Q ⟶ Q')
    (E : P ≅ (shiftFunctor D (1 : ℤ)).obj Q) (E' : P' ≅ (shiftFunctor D (1 : ℤ)).obj Q')
    (h : u ≫ E'.hom = E.hom ≫ (shiftFunctor D (1 : ℤ)).map m) :
    (shiftFunctor D (-1 : ℤ)).map u ≫
        ((shiftFunctor D (-1 : ℤ)).mapIso E' ≪≫
          (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by norm_num)).app Q').hom =
      ((shiftFunctor D (-1 : ℤ)).mapIso E ≪≫
          (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by norm_num)).app Q).hom ≫ m := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, Category.assoc]
  congr 1
  exact (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by norm_num)).hom.naturality m

variable {C : Type*} [Category C] [HasShift C ℤ]

/-- For a functor `F` commuting with the shift, if `u ≫ e' = e ≫ m⟦1⟧` then
`F u ≫ (F e' ≫ c) = (F e ≫ c) ≫ (F m)⟦1⟧`, where `c` is the shift compatibility of `F`. -/
theorem functor_shiftOneIso_naturality (F : C ⥤ D) [F.CommShift ℤ] {A A' X X' : C} (u : A ⟶ A')
    (m : X ⟶ X') (e : A ≅ (shiftFunctor C (1 : ℤ)).obj X)
    (e' : A' ≅ (shiftFunctor C (1 : ℤ)).obj X')
    (h : u ≫ e'.hom = e.hom ≫ (shiftFunctor C (1 : ℤ)).map m) :
    F.map u ≫ (F.mapIso e' ≪≫ (F.commShiftIso (1 : ℤ)).app X').hom =
      (F.mapIso e ≪≫ (F.commShiftIso (1 : ℤ)).app X).hom ≫
        (shiftFunctor D (1 : ℤ)).map (F.map m) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← F.map_comp_assoc, h, F.map_comp_assoc, Category.assoc]
  congr 1
  exact (F.commShiftIso (1 : ℤ)).hom.naturality m

end ShiftBookkeeping

section GenericNaturality

/-- Pasting a square in `C`, mapped by `H`, with a square in `M`. -/
private theorem functor_map_comp_square {C M : Type*} [Category C] [Category M] (H : C ⥤ M)
    {X X' Y Y' : C} {Z Z' : M} (p : X ⟶ X') (s : X ⟶ Y) (s' : X' ⟶ Y') (q : Y ⟶ Y')
    (N : H.obj Y ⟶ Z) (N' : H.obj Y' ⟶ Z') (r : Z ⟶ Z') (e : p ≫ s' = s ≫ q)
    (hn : H.map q ≫ N' = N ≫ r) :
    H.map p ≫ H.map s' ≫ N' = (H.map s ≫ N) ≫ r := by
  rw [← H.map_comp_assoc, e, H.map_comp_assoc, hn, Category.assoc]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The map of stalk coefficient complexes of a composite is the composite of the maps. -/
private theorem pointComplexMap_comp' {F : Type u} [CommRing F]
    {D₁ D₂ D₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (a : D₁ ⟶ D₂) (b : D₂ ⟶ D₃) :
    pointComplexMap Λ (a ≫ b) = pointComplexMap Λ a ≫ pointComplexMap Λ b := by
  simp only [pointComplexMap, Functor.map_comp]

/-- `pointSectionsShiftIso` is natural. -/
theorem pointSectionsShiftIso_hom_naturality {F : Type u} [CommRing F]
    {D₁ D₂ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (m : D₁ ⟶ D₂) (n : ℤ) :
    pointComplexMap Λ ((shiftFunctor _ n).map m) ≫ (pointSectionsShiftIso Λ D₂ n).hom =
      (pointSectionsShiftIso Λ D₁ n).hom ≫ (shiftFunctor _ n).map (pointComplexMap Λ m) := by
  have e1 := (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).commShiftIso n).hom.naturality m
  have e2 := ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.commShiftIso n).hom.naturality
    (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map m)
  simp only [Functor.comp_map] at e1 e2
  simp only [pointSectionsShiftIso, pointComplexMap, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Functor.map_comp_assoc, e1, Functor.map_comp_assoc, e2]
  exact (Category.assoc _ _ _).symm

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι₀ : A →+* endStrictRing k}
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (g : strictChartSpecial ι₀ f₁ ⟶ strictChartSpecial ι₀ f₂)
  {C₁ C₁' : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₁)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι₀ f₁)))}
  {C₂ C₂' : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₂)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι₀ f₂)))} (n : ℤ)
  (Θ : L((g)^*⟦Λ⟧).obj C₂ ⟶ (shiftFunctor _ n).obj C₁)
  (Θ' : L((g)^*⟦Λ⟧).obj C₂' ⟶ (shiftFunctor _ n).obj C₁')
  (u₁ : C₁ ⟶ C₁') (u₂ : C₂ ⟶ C₂')
  {F : Type u} [CommRing F] (x₁ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₁)
  (x₂ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₂) (hx : x₁ ≫ g = x₂)

/-- `stalkComparisonMap` is natural for maps `u₂ : C₂ ⟶ C₂'` and `u₁ : C₁ ⟶ C₁'` compatible with
the comparisons after pullback to the point `x₁`. -/
theorem stalkComparisonMap_naturality
    (h : L((x₁)^*⟦Λ⟧).map (L((g)^*⟦Λ⟧).map u₂ ≫ Θ') =
      L((x₁)^*⟦Λ⟧).map (Θ ≫ (shiftFunctor _ n).map u₁)) :
    L((x₂)^*⟦Λ⟧).map u₂ ≫ stalkComparisonMap Λ g C₁' C₂' n Θ' x₁ x₂ hx =
      stalkComparisonMap Λ g C₁ C₂ n Θ x₁ x₂ hx ≫
        (shiftFunctor _ n).map (L((x₁)^*⟦Λ⟧).map u₁) := by
  have e1 := (leftDerivedUpperStarCompOfEq Λ hx).hom.naturality u₂
  have e2 := (L((x₁)^*⟦Λ⟧).commShiftIso n).hom.naturality u₁
  simp only [Functor.comp_map] at e1 e2
  simp only [stalkComparisonMap, Category.assoc]
  rw [reassoc_of% e1, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]
  exact congrArg (fun t => (leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫
    L((x₁)^*⟦Λ⟧).map Θ ≫ t) e2

/-- `stalkComplexComparison` is natural. -/
theorem stalkComplexComparison_naturality
    (h : L((x₁)^*⟦Λ⟧).map (L((g)^*⟦Λ⟧).map u₂ ≫ Θ') =
      L((x₁)^*⟦Λ⟧).map (Θ ≫ (shiftFunctor _ n).map u₁)) :
    pointComplexMap Λ (L((x₂)^*⟦Λ⟧).map u₂) ≫ stalkComplexComparison Λ g C₁' C₂' n Θ' x₁ x₂ hx =
      stalkComplexComparison Λ g C₁ C₂ n Θ x₁ x₂ hx ≫
        (shiftFunctor _ n).map (pointComplexMap Λ (L((x₁)^*⟦Λ⟧).map u₁)) := by
  have e := stalkComparisonMap_naturality Λ g n Θ Θ' u₁ u₂ x₁ x₂ hx h
  simp only [stalkComplexComparison]
  rw [← Category.assoc, ← pointComplexMap_comp', e, pointComplexMap_comp', Category.assoc,
    Category.assoc, pointSectionsShiftIso_hom_naturality]

/-- The forward map of `stalkComparisonIso`. -/
theorem stalkComparisonIso_hom_eq [IsIso Θ] (a b : ℤ) (hab : n + a = b) :
    (stalkComparisonIso Λ g C₁ C₂ n Θ x₁ x₂ hx a b hab).hom =
      (DerivedCategory.homologyFunctor _ a).map (stalkComplexComparison Λ g C₁ C₂ n Θ x₁ x₂ hx) ≫
        ((DerivedCategory.homologyFunctor _ 0).shiftIso n a b hab).hom.app _ := rfl

/-- **`stalkComparisonIso` is natural**: maps `u₂ : C₂ ⟶ C₂'` and `u₁ : C₁ ⟶ C₁'` whose squares
with the comparisons `Θ`, `Θ'` commute after pullback to `x₁` induce a commutative square of
stalk cohomologies. -/
theorem stalkComparisonIso_naturality (hΘ : IsIso Θ) (hΘ' : IsIso Θ') (a b : ℤ)
    (hab : n + a = b)
    (h : L((x₁)^*⟦Λ⟧).map (L((g)^*⟦Λ⟧).map u₂ ≫ Θ') =
      L((x₁)^*⟦Λ⟧).map (Θ ≫ (shiftFunctor _ n).map u₁)) :
    (DerivedCategory.homologyFunctor _ a).map (pointComplexMap Λ (L((x₂)^*⟦Λ⟧).map u₂)) ≫
        (haveI := hΘ'; stalkComparisonIso Λ g C₁' C₂' n Θ' x₁ x₂ hx a b hab).hom =
      (haveI := hΘ; stalkComparisonIso Λ g C₁ C₂ n Θ x₁ x₂ hx a b hab).hom ≫
        (DerivedCategory.homologyFunctor _ b).map (pointComplexMap Λ (L((x₁)^*⟦Λ⟧).map u₁)) := by
  have e := stalkComplexComparison_naturality Λ g n Θ Θ' u₁ u₂ x₁ x₂ hx h
  rw [stalkComparisonIso_hom_eq, stalkComparisonIso_hom_eq]
  exact functor_map_comp_square (DerivedCategory.homologyFunctor _ a) _ _ _ _ _ _ _ e
    (((DerivedCategory.homologyFunctor _ 0).shiftIso n a b hab).hom.naturality _)

end GenericNaturality

section PointMaps

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι' : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

/-- Two functorial systems of vanishing-cycles maps have the same maps at a point where the
pulled-back special term of the source triangle vanishes. -/
theorem VanishingCyclesMaps.map_map_eq_of_isZero (S S' : VanishingCyclesMaps ι' f)
    (hS : S.IsFunctorial) (hS' : S'.IsFunctorial)
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι' f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι' f)))} (g : K ⟶ K')
    {F : Type u} [CommRing F] (y : Spec (.of F) ⟶ strictChartSpecial ι' f)
    (hz : IsZero (L((y)^*⟦Λ⟧).obj (chartVanishingTriangle Λ f K).obj₁)) :
    L((y)^*⟦Λ⟧).map (S.map Λ g) = L((y)^*⟦Λ⟧).map (S'.map Λ g) :=
  VanishingCyclesMaps.map_map_eq_of_isFunctorial Λ S S' hS hS' g L((y)^*⟦Λ⟧)
    (((L((y)^*⟦Λ⟧).mapTriangle.obj (chartVanishingTriangle Λ f K)).isZero₁_iff_isIso₂
      (L((y)^*⟦Λ⟧).map_distinguished _ (chosenCoconeTriangle_distinguished _))).mp hz)

/-- `VanishingCyclesMaps.map_map_eq_of_isZero` at a point `y₁` equal to a point `y₀` at which the
pulled-back special term of the source triangle vanishes. -/
theorem VanishingCyclesMaps.map_map_eq_of_isZero_of_eq (S S' : VanishingCyclesMaps ι' f)
    (hS : S.IsFunctorial) (hS' : S'.IsFunctorial)
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι' f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι' f)))} (g : K ⟶ K')
    {F : Type u} [CommRing F] {y₀ y₁ : Spec (.of F) ⟶ strictChartSpecial ι' f} (hy : y₀ = y₁)
    (hz : IsZero (L((y₀)^*⟦Λ⟧).obj (chartVanishingTriangle Λ f K).obj₁)) :
    L((y₁)^*⟦Λ⟧).map (S.map Λ g) = L((y₁)^*⟦Λ⟧).map (S'.map Λ g) := by
  subst hy
  exact VanishingCyclesMaps.map_map_eq_of_isZero Λ S S' hS hS' g y₀ hz

end PointMaps

section General

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The identification on the strict local chart induced by an invertible `d` is invertible. -/
theorem isIso_localFourierStrictKernelIso (bc : LocalFourierKernelIdentification ℓ ψ φ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    {Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab)
      (condensedRingObj Λ (endTrait k .zero)))}
    (d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) [IsIso d] :
    IsIso (localFourierStrictKernelIso ℓ ψ φ bc K d) := by
  unfold localFourierStrictKernelIso
  infer_instance

/-- The chart comparison induced by an invertible `d`, an exchange with invertible third
component and an invertible shift comparison is invertible. -/
theorem isIso_localFourierChartComparison_of_exchange (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ φ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    {Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab)
      (condensedRingObj Λ (endTrait k .zero)))}
    (d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) [IsIso d]
    (t : LocalFourierChartExchange ℓ ψ φ K) (ht : IsLocalFourierChartExchange ℓ ψ φ K t)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
          ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧)
    (hθ : IsIso θ) :
    IsIso (localFourierChartComparison ℓ ψ φ T bc K d t θ) := by
  have := ht.2.2
  have := isIso_localFourierStrictKernelIso ℓ ψ φ bc K d
  have := VanishingCyclesMaps.isIso_map T.1 T.2.1 Λ (localFourierStrictKernelIso ℓ ψ φ bc K d)
  unfold localFourierChartComparison
  infer_instance

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- Two compatible actions induce the same action on the stalk at a rational point `x₁` equal to
a rational point `x₀` at which the stalk of the special fibre `Li^* B^nr` vanishes. -/
theorem rationalPointStalkAction_eq_of_isVanishingCyclesAction_of_eq
    {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {φ₁ φ₂ : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ f B) ⟶
        vanishingCycles Λ f B}
    (h₁ : IsVanishingCyclesAction Λ f B φ₁) (h₂ : IsVanishingCyclesAction Λ f B φ₂)
    {x₀ x₁ : Spec (.of k) ⟶ X} (hx : x₀ = x₁)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hx₁ : x₁ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hB : IsZero (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).obj
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))))
    (σ : Gal(endGenericClosure k/endField k)) :
    rationalPointStalkAction Λ (vanishingCycles Λ f B) φ₁ x₁ hx₁ σ =
      rationalPointStalkAction Λ (vanishingCycles Λ f B) φ₂ x₁ hx₁ σ := by
  subst hx
  exact rationalPointStalkAction_eq_of_isVanishingCyclesAction Λ B h₁ h₂ x₀ hx₀ hB σ

end General

section InfinityZero

variable (k : Type u) [Field k]

/-- The closed pair of the local `(∞,0')` chart maps to the point `(∞, s̄)` of the strict
finite chart at the origin. -/
theorem localFourierStrictPoint_comp_infinityZero :
    localFourierStrictPoint k ≫ strictChartSpecialMap (endStrictRingHom k)
        (localFourierGlobalChartMap k .infinityZero) (localFourierGlobalChartMap_comp k .infinityZero) =
      finiteFourierInfinityStrictPoint k (0 : k) :=
  (localFourierStrictPoint_comp k .infinityZero).trans (localFourierGlobalStrictPoint_infinityZero k)

variable {k} [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The identification of degree `−1` of the stalk at `(∞, s̄)` of the vanishing cycles of the
shifted extended kernel on the strict finite chart at the origin with the degree-one stalk at
the closed pair of the local vanishing cycles of `B`, induced by an invertible comparison
`Θ : Lg^* Φ_glob ≅ Φ(B)⟦2⟧` on the `(∞,0')` chart. -/
def localFourierInfinityZeroChartStalkIso (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (localFourierProduct k)) Ab.{u + 1})
      (condensedRingObj Λ (localFourierProduct k))))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k .infinityZero)
        (localFourierGlobalChartMap_comp k .infinityZero))^*⟦Λ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ .infinityZero K) ⟶
      (shiftFunctor _ (2 : ℤ)).obj (vanishingCycles Λ (ι := endStrictRingHom k)
        (localFourierChart k) B)) (hΘ : IsIso Θ) :
    pointStalkCohomology Λ
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k)))
        (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
        (finiteFourierInfinityStrictPoint k (0 : k)) (-1) ≅
      pointStalkCohomology Λ (localFourierChart k)
        (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k) B)
        (localFourierStrictPoint k) 1 :=
  haveI := hΘ
  stalkComparisonIso Λ _ _ _ 2 Θ (localFourierStrictPoint k) (finiteFourierInfinityStrictPoint k (0 : k))
    (localFourierStrictPoint_comp_infinityZero k) (-1) 1 (by norm_num)

set_option maxHeartbeats 400000 in
/-- `localFourierInfinityZeroChartStalkIso` intertwines the action of the global system at
`(∞, s̄)` with that of the local system at the closed pair, when `Θ` is equivariant. -/
theorem localFourierInfinityZeroChartStalkIso_comm
    (Sg : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero))
    (T : LocalFourierSystem k) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (localFourierProduct k)) Ab.{u + 1})
      (condensedRingObj Λ (localFourierProduct k))))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k .infinityZero)
        (localFourierGlobalChartMap_comp k .infinityZero))^*⟦Λ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ .infinityZero K) ⟶
      (shiftFunctor _ (2 : ℤ)).obj (vanishingCycles Λ (ι := endStrictRingHom k)
        (localFourierChart k) B)) (hΘ : IsIso Θ)
    (heq : IsLocalFourierChartEquivariant ℓ ψ .infinityZero Sg T K B Θ)
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
          (Sg.act Λ (finiteFourierChartKernel ℓ ψ (0 : k) K))
          (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k)) σ) ≫
        (localFourierInfinityZeroChartStalkIso ℓ ψ K B Θ hΘ).hom =
      (localFourierInfinityZeroChartStalkIso ℓ ψ K B Θ hΘ).hom ≫
        (DerivedCategory.homologyFunctor _ 1).map
          (rationalPointStalkAction Λ
            (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k) B)
            (T.1.act Λ B) (localFourierClosedPoint k) (localFourierClosedPoint_chart k) σ) := by
  have := hΘ
  obtain ⟨sq, hsq⟩ := heq σ
  have key := stalkComparisonIso_comm Λ _ _ _ 2 Θ (localFourierStrictPoint k)
    (finiteFourierInfinityStrictPoint k (0 : k)) (localFourierStrictPoint_comp_infinityZero k)
    (-1) 1 (by norm_num) (T.1.act Λ B)
    (Sg.act Λ ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).obj K))
    σ (strictRingGalois_comp_endStrictRingHom σ) sq (by congr_memo hsq)
    (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois _ _ σ) (rationalStrictChartPoint_galois _ _ σ)
  unfold rationalPointStalkAction
  congr_memo key

/-- The identification of degree `−1` of the stalk at `(∞, s̄)` of the vanishing cycles of the
shifted extended kernel of `K` with `F^(∞,0')(V)`, for a representative `e : L(q)^* K ≅ V[1]`:
`localFourierInfinityZeroChartStalkIso` for the chart comparison induced by the shifted source
identification of `e`, an exchange `t` and a shift comparison `θ`. -/
def localFourierInfinityZeroStalkIso (T₀ : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ .infinityZero) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
    (e : LocalFourierRepresentative ℓ K V .infinityZero)
    (t : LocalFourierChartExchange ℓ ψ .infinityZero K)
    (ht : IsLocalFourierChartExchange ℓ ψ .infinityZero K t)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
          ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧)
    (hθ : IsIso θ) :
    pointStalkCohomology Λ
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k)))
        (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
        (finiteFourierInfinityStrictPoint k (0 : k)) (-1) ≅ localFourierInfinityZero ℓ ψ V :=
  localFourierInfinityZeroChartStalkIso ℓ ψ K
    ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))
    (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom t θ)
    (isIso_localFourierChartComparison_of_exchange ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom
      t ht θ hθ)

set_option maxHeartbeats 400000 in
/-- `localFourierInfinityZeroStalkIso` intertwines the arithmetic action of any compatible system
`S` on the strict finite chart with that of any local system `T`, when the chart comparison is
equivariant for some compatible system `S₀` and the local system `T₀` used to build it. -/
theorem localFourierInfinityZeroStalkIso_comm
    (S : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))))
    (hS : S.IsSystem)
    (S₀ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero))
    (hS₀ : S₀.IsSystem) (T₀ T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ .infinityZero) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
    (e : LocalFourierRepresentative ℓ K V .infinityZero)
    (t : LocalFourierChartExchange ℓ ψ .infinityZero K)
    (ht : IsLocalFourierChartExchange ℓ ψ .infinityZero K t)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
          ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧)
    (hθ : IsIso θ)
    (heq : IsLocalFourierChartEquivariant ℓ ψ .infinityZero S₀ T₀ K
      ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))
      (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom t θ))
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
          (S.act Λ (finiteFourierChartKernel ℓ ψ (0 : k) K))
          (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k)) σ) ≫
        (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ).hom =
      (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ).hom ≫
        localFourierInfinityZeroAction ℓ ψ T V σ := by
  have h1 := rationalPointStalkAction_eq_of_isVanishingCyclesAction_of_eq ℓ
    (f := LocalFourierPhase.globalChart k .infinityZero)
    ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).obj K) (hS.2.1.1 Λ _) (hS₀.2.1.1 Λ _)
    (localFourierGlobalPoint_infinityZero k) (localFourierGlobalPoint_comp k .infinityZero)
    (finiteFourierInfinityPoint_comp k (0 : k))
    (isZero_localFourierGlobalKernel_specialStalk ℓ ψ .infinityZero K) σ
  have h2 := localFourierInfinityZeroChartStalkIso_comm ℓ ψ S₀ T₀ K
    ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))
    (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom t θ)
    (isIso_localFourierChartComparison_of_exchange ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom
      t ht θ hθ) heq σ
  have h3 := localFourierStalkAction_eq_of_systems ℓ ψ .infinityZero T₀ T (localFourierInput ℓ V) σ
  refine (congrArg (fun m => (DerivedCategory.homologyFunctor _ (-1)).map m ≫
      (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ).hom) h1).trans ?_
  refine h2.trans ?_
  exact congrArg (fun m => (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ).hom ≫ m) h3

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The shifted source identifications of two representatives intertwine the shifted source
restriction of `g : K ⟶ K'` with the extension by zero of `h : V ⟶ V'`, when the
representatives intertwine the restriction of `g` to `η_∞` with `h⟦1⟧`. -/
theorem shiftedSourceIso_naturality_infinityZero {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧}
    {V V' : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)}
    (e : LocalFourierRepresentative ℓ K V .infinityZero)
    (e' : LocalFourierRepresentative ℓ K' V' .infinityZero) (g : K ⟶ K') (h : V ⟶ V')
    (hgh : L((puncturedEndToLine k .infinity)^*⟦Λ⟧).map
            ((boundedConstructible _).ι.map g) ≫ (show _ ≅ _ from e').hom =
          (show _ ≅ _ from e).hom ≫
            (shiftFunctor _ (1 : ℤ)).map (localFourierLisseInputMap ℓ (e := .infinity) h)) :
    (shiftFunctor _ (-1 : ℤ)).map ((localFourierSourceRestriction ℓ .infinityZero).map g) ≫
        (e'.shiftedSourceIso ℓ).hom =
      (e.shiftedSourceIso ℓ).hom ≫
        D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map
          (localFourierLisseInputMap ℓ (e := .infinity) h) :=
  shiftNegOneIso_naturality _ _ _ _
    (functor_shiftOneIso_naturality D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) _ _ e e' hgh)

/-- Any two functorial systems on the strict finite chart at the origin induce the same map of
stalk coefficient complexes at `(∞, s̄)` of the vanishing cycles: there the special fibre of the
shifted extended kernel vanishes. (Degree `-1` is taken only later, when the homology functor is
applied.) -/
theorem finiteFourierOriginChartStalkMap_eq_of_isFunctorial
    (S S' : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))))
    (hS : S.IsFunctorial) (hS' : S'.IsFunctorial) {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧}
    (g : K ⟶ K') :
    finiteFourierOriginChartStalkMap ℓ ψ S g = finiteFourierOriginChartStalkMap ℓ ψ S' g :=
  congrArg (pointComplexMap Λ)
    (VanishingCyclesMaps.map_map_eq_of_isZero_of_eq Λ S S' hS hS' _
      (localFourierGlobalStrictPoint_infinityZero k)
      (isZero_localFourierGlobalKernel_specialStalk ℓ ψ .infinityZero K))

set_option maxHeartbeats 400000 in
/-- `localFourierInfinityZeroStalkIso` is natural for the global system `S₀` and the local system
`T₀` used to build it, given the naturality square of the chart comparisons after pullback to the
closed pair `x`. -/
theorem localFourierInfinityZeroStalkIso_naturality_of_chart
    (S₀ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero))
    (T₀ : LocalFourierSystem k) (bc : LocalFourierKernelIdentification ℓ ψ .infinityZero)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} {V V' : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)}
    (e : LocalFourierRepresentative ℓ K V .infinityZero)
    (e' : LocalFourierRepresentative ℓ K' V' .infinityZero)
    (t : LocalFourierChartExchange ℓ ψ .infinityZero K)
    (ht : IsLocalFourierChartExchange ℓ ψ .infinityZero K t)
    (t' : LocalFourierChartExchange ℓ ψ .infinityZero K')
    (ht' : IsLocalFourierChartExchange ℓ ψ .infinityZero K' t')
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
          ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧)
    (hθ : IsIso θ)
    (θ' : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
          ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V'))) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V'))) ⟦(2 : ℤ)⟧)
    (hθ' : IsIso θ') (g : K ⟶ K') (h : V ⟶ V')
    (hchart : L((localFourierStrictPoint k)^*⟦Λ⟧).map
        (L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k .infinityZero)
            (localFourierGlobalChartMap_comp k .infinityZero))^*⟦Λ⟧).map
          (S₀.map Λ (L((strictChartProjection (endStrictRingHom k)
            (LocalFourierPhase.globalChart k .infinityZero))^*⟦Λ⟧).map
              ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).map g))) ≫
          localFourierChartComparison ℓ ψ .infinityZero T₀ bc K' (e'.shiftedSourceIso ℓ).hom t' θ') =
      L((localFourierStrictPoint k)^*⟦Λ⟧).map
        (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom t θ ≫
          (shiftFunctor _ (2 : ℤ)).map (T₀.1.map Λ
            (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
              ((localFourierTraitKernel ℓ ψ .infinityZero).map
                (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map
                  (localFourierLisseInputMap ℓ (e := .infinity) h))))))) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (pointComplexMap Λ (L((finiteFourierInfinityStrictPoint k (0 : k))^*⟦Λ⟧).map
          (S₀.map Λ (L((strictChartProjection (endStrictRingHom k)
            (LocalFourierPhase.globalChart k .infinityZero))^*⟦Λ⟧).map
              ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).map g))))) ≫
        (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K' V' e' t' ht' θ' hθ').hom =
      (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ).hom ≫
        localFourierStalkMap ℓ ψ .infinityZero T₀ (localFourierLisseInputMap ℓ (e := .infinity) h) :=
  stalkComparisonIso_naturality Λ _ 2
    (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom t θ)
    (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K' (e'.shiftedSourceIso ℓ).hom t' θ')
    (T₀.1.map Λ (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
      ((localFourierTraitKernel ℓ ψ .infinityZero).map
        (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map
          (localFourierLisseInputMap ℓ (e := .infinity) h)))))
    (S₀.map Λ (L((strictChartProjection (endStrictRingHom k)
      (LocalFourierPhase.globalChart k .infinityZero))^*⟦Λ⟧).map
        ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).map g)))
    (localFourierStrictPoint k) (finiteFourierInfinityStrictPoint k (0 : k))
    (localFourierStrictPoint_comp_infinityZero k)
    (isIso_localFourierChartComparison_of_exchange ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom
      t ht θ hθ)
    (isIso_localFourierChartComparison_of_exchange ℓ ψ .infinityZero T₀ bc K' (e'.shiftedSourceIso ℓ).hom
      t' ht' θ' hθ')
    (-1) 1 (by norm_num) hchart

set_option maxHeartbeats 400000 in
/-- **Naturality of `localFourierInfinityZeroStalkIso`** for any functorial system `S` on the
strict finite chart at the origin and any local system `T`, given the naturality square of the
chart comparisons built from a functorial global system `S₀` and the local system `T₀`. -/
theorem localFourierInfinityZeroStalkIso_naturality
    (S : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))))
    (hS : S.IsFunctorial)
    (S₀ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero))
    (hS₀ : S₀.IsFunctorial) (T₀ T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ .infinityZero)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} {V V' : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)}
    (e : LocalFourierRepresentative ℓ K V .infinityZero)
    (e' : LocalFourierRepresentative ℓ K' V' .infinityZero)
    (t : LocalFourierChartExchange ℓ ψ .infinityZero K)
    (ht : IsLocalFourierChartExchange ℓ ψ .infinityZero K t)
    (t' : LocalFourierChartExchange ℓ ψ .infinityZero K')
    (ht' : IsLocalFourierChartExchange ℓ ψ .infinityZero K' t')
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
          ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧)
    (hθ : IsIso θ)
    (θ' : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
          ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V'))) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V'))) ⟦(2 : ℤ)⟧)
    (hθ' : IsIso θ') (g : K ⟶ K') (h : V ⟶ V')
    (hchart : L((localFourierStrictPoint k)^*⟦Λ⟧).map
        (L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k .infinityZero)
            (localFourierGlobalChartMap_comp k .infinityZero))^*⟦Λ⟧).map
          (S₀.map Λ (L((strictChartProjection (endStrictRingHom k)
            (LocalFourierPhase.globalChart k .infinityZero))^*⟦Λ⟧).map
              ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).map g))) ≫
          localFourierChartComparison ℓ ψ .infinityZero T₀ bc K' (e'.shiftedSourceIso ℓ).hom t' θ') =
      L((localFourierStrictPoint k)^*⟦Λ⟧).map
        (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom t θ ≫
          (shiftFunctor _ (2 : ℤ)).map (T₀.1.map Λ
            (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
              ((localFourierTraitKernel ℓ ψ .infinityZero).map
                (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map
                  (localFourierLisseInputMap ℓ (e := .infinity) h))))))) :
    (DerivedCategory.homologyFunctor _ (-1)).map (finiteFourierOriginChartStalkMap ℓ ψ S g) ≫
        (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K' V' e' t' ht' θ' hθ').hom =
      (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ).hom ≫
        localFourierStalkMap ℓ ψ .infinityZero T (localFourierLisseInputMap ℓ (e := .infinity) h) := by
  have h1 := finiteFourierOriginChartStalkMap_eq_of_isFunctorial ℓ ψ S S₀ hS hS₀ g
  have h2 := localFourierInfinityZeroStalkIso_naturality_of_chart ℓ ψ S₀ T₀ bc e e' t ht t' ht'
    θ hθ θ' hθ' g h hchart
  have h3 := localFourierStalkMap_eq_of_systems ℓ ψ .infinityZero T₀ T
    (localFourierLisseInputMap ℓ (e := .infinity) h)
  refine (congrArg (fun m => (DerivedCategory.homologyFunctor _ (-1)).map m ≫
      (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K' V' e' t' ht' θ' hθ').hom) h1).trans ?_
  refine h2.trans ?_
  exact congrArg (fun m => (localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ).hom ≫ m) h3

end InfinityZero

end Langlands.Henniart.Laumon
