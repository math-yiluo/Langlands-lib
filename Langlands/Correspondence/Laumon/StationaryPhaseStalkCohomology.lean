import Langlands.Correspondence.Laumon.StationaryPhase
import Langlands.Correspondence.Laumon.PerverseLisseOpenProof

/-!
# Concentration of the Fourier stalk factors

The stationary-phase product on the empty source open contains every point of the special fibre
over the strict residue point. Concentration of the target cohomology passes to each such stalk.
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

set_option maxHeartbeats 24000

private theorem isZero_obj_of_isLimit_fan {C D I : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (G : C ⥤ D)
    {F : I → C} {P : C} (π : ∀ i, P ⟶ F i) (hπ : IsLimit (Fan.mk P π))
    (hP : IsZero (G.obj P)) (i : I) : IsZero (G.obj (F i)) := by
  classical
  let maps (j : I) : F i ⟶ F j := if h : i = j then eqToHom (congrArg F h) else 0
  let s := Fan.IsLimit.lift hπ maps
  have hs : s ≫ π i = 𝟙 _ := (Fan.IsLimit.fac hπ maps i).trans (by simp [maps])
  refine (IsZero.iff_id_eq_zero _).2 ?_
  calc
    𝟙 (G.obj (F i)) = G.map (s ≫ π i) := by rw [hs, G.map_id]
    _ = G.map s ≫ G.map (π i) := G.map_comp _ _
    _ = 0 := by rw [hP.eq_of_tgt (G.map s) 0, zero_comp]

section Point

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {P : Scheme.{u}} (p : P ⟶ specZ)

local notation "𝒟" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology P) Ab) (condensedRingObj Λ P))

private abbrev coefficientCohomology (X : 𝒟) (n : ℤ) :=
  (DerivedCategory.homologyFunctor _ n).obj
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj (R((p)_*⟦Λ⟧).obj X))

private theorem isZero_pointCohomology_of_isLimit_fan {I : Type u} {B : I → 𝒟} {Q : 𝒟}
    (π : ∀ i, Q ⟶ B i) (hπ : IsLimit (Fan.mk Q π)) (n : ℤ)
    (hQ : IsZero (coefficientCohomology Λ p Q n)) (i : I) :
    IsZero (coefficientCohomology Λ p (B i) n) :=
  isZero_obj_of_isLimit_fan (condensedRingOrdinaryCoefficientComplex Λ p ⋙
    DerivedCategory.homologyFunctor (ModuleCat (MonObj.Γ Λ)) n) π hπ hQ i

end Point

section Chart

variable {k : Type u} [Field k]

local notation "A" => Over.left (fourierLine k)
local notation "f" => fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "Dₛ" => fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "Sₛ" => strictChartSpecial (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "Ωₛ" => Spec (CommRingCat.of (strictResidueRing k))
local notation "t" => finiteFourierTargetPoint k
private def singularPointOfPoint {x : Ωₛ ⟶ Dₛ} (hx : x ≫ infiniteFourierChartSpecialMap k = t) :
    infiniteFourierSingularPoints k ⊥ :=
  ⟨x, hx, fun y hy ↦ by
    change infiniteFourierSpecialToSource k (x y) ∈
      Set.range ((⊥ : Scheme.Opens A).ι ≫ (fourierDualChart k).left).base at hy
    obtain ⟨z, _⟩ := hy
    exact z.2⟩

section Coefficients

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

private theorem isZero_stalkCohomology_of_limit (C : 𝒟[Sₛ]) (B : 𝒟[Dₛ])
    (π : ∀ a : infiniteFourierSingularPoints k ⊥, L((t)^*⟦Λ⟧).obj C ⟶ L((a.1)^*⟦Λ⟧).obj B)
    (hπ : Nonempty (IsLimit (Fan.mk (L((t)^*⟦Λ⟧).obj C) π))) (n : ℤ)
    (hC : IsZero (pointStalkCohomology Λ (𝟙 (Spec (CommRingCat.of (endRing k)))) C t n))
    (x : Ωₛ ⟶ Dₛ) (hx : x ≫ infiniteFourierChartSpecialMap k = t) :
    IsZero (pointStalkCohomology Λ f B x n) := by
  obtain ⟨hπ⟩ := hπ
  let z := toSpecZ Ωₛ
  have limitResult := @isZero_pointCohomology_of_isLimit_fan Λ _ _ Ωₛ z
    (infiniteFourierSingularPoints k ⊥)
  with_reducible_and_instances
    have h := @limitResult _ _ π hπ n hC (singularPointOfPoint hx)
    dsimp only [singularPointOfPoint, z, coefficientCohomology] at h
    exact h

end Coefficients

section Fourier

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem isAdicLisseSheaf_curveCohomologySheaf_bot (K : Dᵇc(A)⟦Λ⟧) (n : ℤ) :
    IsAdicLisseSheaf (((⊥ : Scheme.Opens A).ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A K n)) :=
  isAdicLisseSheaf_upperStar_ι_of_forall ⊥ fun _ hz ↦ False.elim hz

/-- The stalk product at the empty lisse open transfers the cohomology vanishing of the target
nearby cycles to every chart vanishing-cycles stalk over the strict residue point. -/
theorem isZero_infiniteFourierChartStalkCohomology_of_stationaryPhase
    (ψ : AddChar k (PadicAlgCl ℓ)) (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (K : Dᵇc(A)⟦Λ⟧) (hS : IsInfiniteFourierStationaryPhase ℓ ψ S K)
    (n : ℤ) (hC : IsZero (pointStalkCohomology Λ (𝟙 (Spec (CommRingCat.of (endRing k))))
      (infiniteFourierTargetNearbyCycles ℓ ψ K) t n))
    (x : Ωₛ ⟶ Dₛ) (hx : x ≫ infiniteFourierChartSpecialMap k = t) :
    IsZero (pointStalkCohomology Λ f (infiniteFourierChartVanishingCycles ℓ ψ K) x n) := by
  have hπ := (hS.2.1 ⊥ (isAdicLisseSheaf_curveCohomologySheaf_bot ℓ K)).2
  exact isZero_stalkCohomology_of_limit Λ (infiniteFourierTargetNearbyCycles ℓ ψ K)
    (infiniteFourierChartVanishingCycles ℓ ψ K)
    (fun a ↦ infiniteFourierStalkRestriction ℓ ψ K a.1 a.2.1) hπ n hC x hx

end Fourier

end Chart

/-- Vanishing of target stalk cohomology implies vanishing at every chart stalk whenever the
stationary-phase product conditions hold. -/
def InfiniteFourierStalkCohomologyReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    let Λ := Profinite.padicAlgClRingObj ℓ
    let f := fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
    ∀ (ψ : AddChar k (PadicAlgCl ℓ)) (S : VanishingCyclesMaps (endStrictRingHom k) f)
      (K : Dᵇc((fourierLine k).left)⟦Λ⟧),
      IsInfiniteFourierStationaryPhase ℓ ψ S K →
      ∀ n : ℤ,
        IsZero (pointStalkCohomology Λ (𝟙 (Spec (CommRingCat.of (endRing k))))
          (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) n) →
        ∀ x : Spec (CommRingCat.of (strictResidueRing k)) ⟶
            fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k),
          x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k →
          IsZero (pointStalkCohomology Λ f (infiniteFourierChartVanishingCycles ℓ ψ K) x n)

theorem infiniteFourierStalkCohomologyReduction : InfiniteFourierStalkCohomologyReductionStatement.{u} := by
  intro k _ _ ℓ _ _ Λ f ψ S K hS n hC x hx
  exact isZero_infiniteFourierChartStalkCohomology_of_stationaryPhase ℓ ψ S K hS n hC x hx

end Langlands.Henniart.Laumon
