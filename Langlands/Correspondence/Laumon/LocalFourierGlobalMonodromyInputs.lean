import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LocalFourierRankSwanReduction
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.StationaryPhaseSupportGeometry
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.CurveLocalTermsShift
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Additive
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftProperties

/-!
# Inputs of the global monodromy comparison for `F^(0,∞')`

Laumon 1987, (2.5.5), printed p. 168, identifies the generic monodromy at `∞'` of the transform
`M = FTψ(j_!F[1])[-1]` of a lisse sheaf `F` on `𝔾_m`, tame at `∞`, with `F^(0,∞')(F|η₀)`.
By the stationary phase (2.3.3.1)(iii), p. 161, this monodromy is the product of the stalks of
the vanishing cycles of the kernel at the two points `(0, ∞')` and `(∞, ∞')` outside
`𝔾_m × ∞'`. By Lemme (2.4.2.1), p. 162, these stalks are `F^(0,∞')(F|η₀)` and
`F^(∞,∞')(F|η_∞)`, and the second vanishes because `F` is tame at `∞` ((2.5.3), p. 165).

This module states four of the inputs of that argument as propositions: the identification of
the generic monodromy with the nearby stalk, the singular points of `𝔾_m`, the identification of
the stalk at `(0, ∞')` and the vanishing of the stalk at `(∞, ∞')`. It also proves the general
lemmas used to assemble them: an additive functor sends the projection of a finite fan to its
only nonzero factor to an isomorphism, stalk identifications compose with equivariant
isomorphisms, and the degree-`n` stalk cohomology functor on a point is additive.
-/
noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace CategoryTheory.Limits.Fan.IsLimit

/-- In a preadditive category, let `P` be the limit of a finite fan. An additive functor that
kills every factor but the one at `j₀` sends the projection to that factor to an isomorphism:
the fan is a biproduct, and the image of the total decomposition `∑ π j ≫ ι j = 𝟙` reduces to
the single term at `j₀`. -/
theorem isIso_map_proj_of_isZero {C : Type*} [Category C] [Preadditive C]
    {D : Type*} [Category D] [Preadditive D] {J : Type*} [hJ : Finite J] {X : J → C} {P : C}
    {π : ∀ j, P ⟶ X j} (hP : IsLimit (Fan.mk P π)) (G : C ⥤ D) [G.Additive] (j₀ : J)
    (hz : ∀ j, j ≠ j₀ → IsZero (G.obj (X j))) : IsIso (G.map (π j₀)) := by
  classical
  have := Fintype.ofFinite J
  let b := Bicone.ofLimitCone hP
  have htot := IsBilimit.total (biconeIsBilimitOfLimitConeOfIsLimit hP)
  have hι : b.ι j₀ ≫ π j₀ = 𝟙 _ := bicone_ι_π_self b j₀
  refine ⟨⟨G.map (b.ι j₀), ?_, by rw [← G.map_comp, hι, G.map_id]⟩⟩
  have h := congrArg G.map htot
  rw [G.map_sum, G.map_id, Finset.sum_eq_single j₀ (fun j _ hj => ?_)
    (fun h => absurd (Finset.mem_univ j₀) h)] at h
  · rw [← G.map_comp]
    exact h
  · rw [G.map_comp, (hz j hj).eq_zero_of_tgt (G.map (b.π j)), zero_comp]

end CategoryTheory.Limits.Fan.IsLimit

namespace Langlands.Henniart.Laumon

section Points

variable (k : Type u) [Field k]

/-- The image of the closed pair `(0, ∞')` in the global chart at `∞'` lies over the geometric
special point of the trait. -/
theorem localFourierGlobalStrictPoint_zeroInfinity_comp :
    localFourierGlobalStrictPoint k .zeroInfinity ≫ infiniteFourierChartSpecialMap k =
      finiteFourierTargetPoint k := by
  have hp := localFourierGlobalPoint_comp k .zeroInfinity
  simp only [localFourierGlobalPoint, Category.assoc] at hp
  apply pullback.hom_ext
  · simp only [localFourierGlobalStrictPoint, infiniteFourierChartSpecialMap,
      finiteFourierTargetPoint, rationalStrictChartPoint, strictChartSpecialMap, strictChartMap,
      pullback.map, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, Category.comp_id]
      exact congrArg (fun t => Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ t) hp
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · simp only [localFourierGlobalStrictPoint, infiniteFourierChartSpecialMap,
      finiteFourierTargetPoint, rationalStrictChartPoint, strictChartSpecialMap, pullback.map,
      Category.assoc, pullback.lift_snd, Category.comp_id]

end Points

section Shift

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The lisse pullbacks to `η_∞` of the cohomology sheaves of a shifted complex:
`(𝓗ᵃ(K[n]))|η_∞ ≅ (𝓗ᵃ'K)|η_∞` for `n + a = a'`. -/
def infinityEndLisseSheafShiftIso
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n a a' : ℤ)
    (h : n + a = a') :
    infinityEndLisseSheaf k ℓ ((shiftFunctor _ n).obj K) a ≅ infinityEndLisseSheaf k ℓ K a' :=
  ObjectProperty.isoMk _ ((puncturedEndToLine k .infinity)^*ᵃ[ℓ].mapIso
    (curveCohomologySheafShiftIso ℓ (fourierLine k).left K n a a' h))

/-- The cohomology sheaves of `j_!F[1]` are lisse on `𝔾_m`. -/
theorem isAdicLisseSheaf_zeroExtendedShift (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (n : ℤ) :
    IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left (zeroExtendedShift k ℓ F) n)) :=
  (isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction k ℓ (fourierLine k) (gmOpen k) F
    (1 + n)).of_iso (((gmOpen k).ι)^*ᵃ[ℓ].mapIso
      (curveCohomologySheafShiftIso ℓ (fourierLine k).left
        (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F) 1 n (1 + n) rfl)).symm

end Shift

section Statements

/-- **The generic monodromy of the transform at `∞'` is its nearby stalk** (SGA 7 XIII
(2.1.4); Laumon 1987, (2.3.3.1), printed p. 161). For a bounded constructible `K` on `A` and
every degree `n`, the field monodromy of `(𝓗ⁿ FTψ(K))|η_∞'` is linearly isomorphic to the
degree-`n` stalk at `s̄` of the nearby cycles `Ψ_{S_∞}(M̄_K)` of the compactified transform on
the henselian trait at `∞'`, and the isomorphism intertwines the arithmetic Galois actions. -/
def InfiniteFourierTargetMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ),
    let W := fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
      (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n)
    ∃ θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj
        (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
          (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) n),
      IsLocalFourierStalkIdentification ℓ
        (fun σ => (DerivedCategory.homologyFunctor _ n).map
          (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
            (infiniteFourierTargetNearbyCycles ℓ ψ K)
            (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
              (infiniteFourierTargetComplex ℓ ψ K))
            (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ)) W θ

/-- **The singular points of `𝔾_m` at `∞'`.** Consider the geometric points of the special
fibre `D × s̄` of the chart at `∞'` that lie over `s̄` and outside `𝔾_m × s̄`. The image of the
closed pair `(0, ∞')` lies outside `𝔾_m × s̄`, so it is one of them, and every one of them is
the image of `(0, ∞')` or of `(∞, ∞')`. -/
def InfiniteFourierGmSingularPointsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k],
    (∀ y, localFourierGlobalStrictPoint k .zeroInfinity y ∉
      infiniteFourierLisseSpecialOpen k (gmOpen k)) ∧
    ∀ x : infiniteFourierSingularPoints k (gmOpen k),
      x.1 = localFourierGlobalStrictPoint k .zeroInfinity ∨
        x.1 = localFourierGlobalStrictPoint k .infinityInfinity

/-- **The stalk at `(0, ∞')` of the global vanishing cycles of `j_!F[1]` is `F^(0,∞')(V)`**
(Laumon 1987, Lemme (2.4.2.1)(i), printed p. 162, used in (2.5.5), p. 168). Let `ψ ≠ 1` and
`F` a lisse sheaf on `𝔾_m` whose restriction to the punctured trait at the origin is isomorphic
to `V`. For some system `S` on the global chart at `∞'` and some system `T` on the local chart,
degree `-1` of the stalk at the image of the closed pair `(0, ∞')` of the vanishing cycles of the
shifted kernel of `j_!F[1]` is isomorphic to `F^(0,∞')(V)`, intertwining the arithmetic
actions. -/
def LocalFourierZeroInfinityGlobalStalkStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
      Nonempty (F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V) →
      ∃ (S : VanishingCyclesMaps (endStrictRingHom k)
          (LocalFourierPhase.globalChart k .zeroInfinity))
        (T : LocalFourierSystem k)
        (d : pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
            (LocalFourierPhase.globalChart k .zeroInfinity)
            (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity (zeroExtendedShift k ℓ F))
            (localFourierGlobalStrictPoint k .zeroInfinity) (-1) ≅
          localFourierZeroInfinity ℓ ψ V),
        S.IsSystem ∧
          ∀ σ : Gal(endGenericClosure k/endField k),
            (DerivedCategory.homologyFunctor _ (-1)).map
                (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S (zeroExtendedShift k ℓ F) σ) ≫
              d.hom =
            d.hom ≫ localFourierZeroInfinityAction ℓ ψ T V σ

/-- **The stalk at `(∞, ∞')` of the global vanishing cycles of `j_!F[1]` vanishes for `F` tame
at `∞`** (Laumon 1987, Lemme (2.4.2.1)(iii), printed p. 162, and (2.5.3), p. 165, used in
(2.5.5), p. 168). Let `ψ ≠ 1` and `F` a lisse sheaf on `𝔾_m` tame at `∞`. Degree `-1` of the
stalk at the image of the closed pair `(∞, ∞')` of the vanishing cycles of the shifted kernel of
`j_!F[1]` is zero: it is `F^(∞,∞')(F|η_∞)`, which vanishes for tame inputs. -/
def LocalFourierInfinityInfinityGlobalVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ F : ProEtale.LisseSheaf ℓ (gmOpen k), IsTameLisseAt k ℓ .infinity F →
      IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (LocalFourierPhase.globalChart k .infinityInfinity)
        (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity (zeroExtendedShift k ℓ F))
        (localFourierGlobalStrictPoint k .infinityInfinity) (-1))

end Statements

section Identification

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Composing an identification with an isomorphism of stalks that intertwines the actions gives
an identification for the new actions. -/
theorem IsLocalFourierStalkIdentification.trans_iso {G : Type u} [Group G]
    {M N : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    {act : G → (M ⟶ M)} {act' : G → (N ⟶ N)}
    {W : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G}
    {θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    (hθ : IsLocalFourierStalkIdentification ℓ act W θ) (g : M ≅ N)
    (hg : ∀ σ, act σ ≫ g.hom = g.hom ≫ act' σ) :
    IsLocalFourierStalkIdentification ℓ act' W
      (θ ≪≫ₗ ((localFourierStalkScalars ℓ).mapIso g).toLinearEquiv) := by
  intro σ v
  change ((localFourierStalkScalars ℓ).map g.hom).hom (θ (W.representation σ v)) =
    ((localFourierStalkScalars ℓ).map (act' σ)).hom
      (((localFourierStalkScalars ℓ).map g.hom).hom (θ v))
  rw [hθ σ v]
  have h := congrArg (fun f => ((localFourierStalkScalars ℓ).map f).hom (θ v)) (hg σ)
  simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using h

end Identification

section Additivity

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Degree `n` of the stalk coefficient complex of a complex on a point: the derived direct image
to `Spec ℤ`, the derived terminal sections and the `n`-th cohomology. -/
abbrev pointCohomologyFunctor (F : Type u) [CommRing F] (n : ℤ) :
    DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of F)))) ⥤
      ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj ℓ)) :=
  R((toSpecZ (Spec (.of F)))_*⟦Profinite.padicAlgClRingObj ℓ⟧) ⋙
    (condensedRingCoefficientSections (Profinite.padicAlgClRingObj ℓ) specZ).rightDerivedFunctor ⋙
    DerivedCategory.homologyFunctor _ n

/-- The homology functors of a derived category are additive. -/
theorem additive_derivedHomologyFunctor (C : Type*) [Category C] [Abelian C] [HasDerivedCategory C]
    (n : ℤ) : (DerivedCategory.homologyFunctor C n).Additive :=
  inferInstance

/-- The degree-`n` stalk cohomology functor on a point is additive. -/
theorem additive_pointCohomologyFunctor (F : Type u) [CommRing F] (n : ℤ) :
    (pointCohomologyFunctor ℓ F n).Additive := by
  let : CommRing (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := inferInstance
  have h₁ : (R((toSpecZ (Spec (.of F)))_*⟦Profinite.padicAlgClRingObj ℓ⟧)).Additive :=
    Functor.additive_rightDerivedFunctor _
  have h₂ : (condensedRingCoefficientSections (Profinite.padicAlgClRingObj ℓ)
      specZ).rightDerivedFunctor.Additive :=
    Functor.additive_rightDerivedFunctor _
  have h₃ := additive_derivedHomologyFunctor
    (ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))) n
  refine ⟨fun {X Y f g} => ?_⟩
  simp only [pointCohomologyFunctor, Functor.comp_map, Functor.map_add]

end Additivity

end Langlands.Henniart.Laumon
