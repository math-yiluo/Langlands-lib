import Langlands.Geometry.Building.UnramifiedMultipliableRootLattice
import Langlands.GroupScheme.Rational.RootPointLieTorusCommutator
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.RootSubgroupRealizationProof

/-! # Intrinsic point-to-Lie coordinates of the root blocks -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Matrix
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

section Extension

variable {Γ M : Type*} [Group Γ] [AddCommGroup M] {U : Subgroup Γ}

open Classical in
/-- The extension by zero of an additive point coordinate on a subgroup. -/
def extendPointLie (θ : Additive U →+ M) (g : Γ) : M :=
  if hg : g ∈ U then θ (Additive.ofMul ⟨g, hg⟩) else 0

@[simp] theorem extendPointLie_of_mem (θ : Additive U →+ M) {g : Γ} (hg : g ∈ U) :
    extendPointLie θ g = θ (Additive.ofMul ⟨g, hg⟩) := by
  classical
  simp only [extendPointLie, dite_eq_left hg]

theorem extendPointLie_mul (θ : Additive U →+ M) {g h : Γ} (hg : g ∈ U) (hh : h ∈ U) :
    extendPointLie θ (g * h) = extendPointLie θ g + extendPointLie θ h := by
  rw [extendPointLie_of_mem θ (U.mul_mem hg hh), extendPointLie_of_mem θ hg,
    extendPointLie_of_mem θ hh]
  exact θ.map_add (Additive.ofMul ⟨g, hg⟩) (Additive.ofMul ⟨h, hh⟩)

theorem extendPointLie_eq_zero_iff (θ : Additive U →+ M) (hinj : Function.Injective θ)
    {g : Γ} (hg : g ∈ U) : extendPointLie θ g = 0 ↔ g = 1 := by
  rw [extendPointLie_of_mem θ hg, ← θ.map_zero, hinj.eq_iff]
  exact ⟨fun h => congrArg (fun x : Additive U => x.toMul.val) h,
    fun h => congrArg Additive.ofMul (Subtype.ext h)⟩

end Extension

section RootPoints

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp) {a : characterLattice S}
    (ha : a ≠ 0) (hhigh : HasNoHigherRoots i a)
    (R : Type u) [CommRing R] [Algebra R k]

/-- A root vector coordinate on the ambient rational points, defined on the root group
by the intrinsic weight identification and extended by zero. -/
def rootVectorLie (g : rationalPoints H) : GenericLie R H :=
  extendPointLie (vectorRootPointLie i hS ha hhigh R) g

theorem vectorRootPointLie_injective : Function.Injective (vectorRootPointLie i hS ha hhigh R) :=
  (GenericLie.equiv R H).symm.injective.comp
    (Subtype.val_injective.comp (rootPointLieEquiv hS i ha hhigh).injective)

/-- The vector root coordinate has the specified weight on the root group. -/
theorem rootVectorLie_mem_weightSpace {g : rationalPoints H} (hg : g ∈ rootGroupPoints i a) :
    GenericLie.equiv R H (rootVectorLie i hS ha hhigh R g) ∈ weightSpace i a := by
  rw [rootVectorLie, extendPointLie_of_mem _ hg, equiv_vectorRootPointLie]
  exact (rootPointLieEquiv hS i ha hhigh (Additive.ofMul ⟨g, hg⟩)).property

theorem rootVectorLie_commutator {g : rationalPoints H} (hg : g ∈ rootGroupPoints i a) :
    IsTorusCommutatorTangent i a ⊥ g (GenericLie.equiv R H (rootVectorLie i hS ha hhigh R g)) := by
  rw [rootVectorLie, extendPointLie_of_mem _ hg, equiv_vectorRootPointLie]
  exact rootPointLieEquiv_isTorusCommutatorTangent hS i ha hhigh ⟨g, hg⟩

theorem rootVectorLie_eq_zero_iff {g : rationalPoints H} (hg : g ∈ rootGroupPoints i a) :
    rootVectorLie i hS ha hhigh R g = 0 ↔ g = 1 :=
  extendPointLie_eq_zero_iff _ (vectorRootPointLie_injective i hS ha hhigh R) hg

theorem rootVectorLie_mul {g h : rationalPoints H} (hg : g ∈ rootGroupPoints i a)
    (hh : h ∈ rootGroupPoints i a) :
    rootVectorLie i hS ha hhigh R (g * h) = rootVectorLie i hS ha hhigh R g +
      rootVectorLie i hS ha hhigh R h :=
  extendPointLie_mul _ hg hh

include hS ha hhigh in
/-- The root group of a nonzero character without any root on its positive ray is trivial
on rational points. -/
theorem rootGroupPoints_eq_bot_of_not_mem_relativeRoots (h : a ∉ relativeRoots i) :
    rootGroupPoints i a = ⊥ := by
  have hw : weightSpace i a = ⊥ := by
    by_contra hn
    exact h ⟨ha, hn⟩
  apply bot_unique
  intro g hg
  rw [Subgroup.mem_bot, ← rootVectorLie_eq_zero_iff i hS ha hhigh k hg]
  apply (GenericLie.equiv k H).map_eq_zero_iff.mp
  have hmem := rootVectorLie_mem_weightSpace i hS ha hhigh k hg
  rwa [hw, Submodule.mem_bot] at hmem

end RootPoints

section BlockCoordinate

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    (i : S.toGrp ⟶ H) (a : characterLattice S) (R : Type u) [CommRing R] [Algebra R k]

/-- A point coordinate on the first factor of a root block, with its weight, doubled-root
kernel and infinitesimal torus commutator characterization. -/
def IsBlockVectorLie (θ : rationalPoints H → GenericLie R H) : Prop :=
  (∀ g ∈ rootGroupPoints i a, ∀ h ∈ rootGroupPoints i a, θ (g * h) = θ g + θ h) ∧
  (∀ g ∈ rootGroupPoints i a, θ g = 0 ↔ g ∈ rootGroupPoints i (2 • a)) ∧
  ∀ g ∈ rootGroupPoints i a,
    GenericLie.equiv R H (θ g) ∈ weightSpace i a ∧
      IsTorusCommutatorTangent i a (subgroup i (2 • a)) g (GenericLie.equiv R H (θ g))

end BlockCoordinate

section CoordinateProperties

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp) {a : characterLattice S}
    (ha : a ≠ 0) (hhigh : ∀ n : ℕ, 3 ≤ n → n • a ∉ relativeRoots i)
    (R : Type u) [CommRing R] [Algebra R k]

include hhigh in
private theorem isBlockVectorLie_of_noHigherRoots (h₂ : 2 • a ∉ relativeRoots i)
    (ha' : HasNoHigherRoots i a) :
    IsBlockVectorLie i a R (rootVectorLie i hS ha ha' R) := by
  have hbot : rootGroupPoints i (2 • a) = ⊥ :=
    rootGroupPoints_eq_bot_of_not_mem_relativeRoots i hS (hS.nsmul_ne_zero ha (by decide))
      (hasNoHigherRoots_two_nsmul hhigh) h₂
  refine ⟨fun g hg h hh => rootVectorLie_mul i hS ha ha' R hg hh, ?_, ?_⟩
  · intro g hg
    rw [rootVectorLie_eq_zero_iff i hS ha ha' R hg, hbot, Subgroup.mem_bot]
  · intro g hg
    refine ⟨rootVectorLie_mem_weightSpace i hS ha ha' R hg, ?_⟩
    have hc := rootVectorLie_commutator i hS ha ha' R hg
    intro A _ _ f t ht
    have hz := hc A f t ht
    rw [SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hz
    dsimp only
    rw [hz]
    exact Subgroup.one_mem _

variable {U U₂ : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom]
    {j : U ⟶ H} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ H} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    (C : DoubleRootCommutatorPairing i a hj hj₂) [IsAffineHom C.V.X.hom]

private theorem isBlockVectorLie_quotient :
    IsBlockVectorLie i a R (extendPointLie (C.quotientRootPointLie hS ha hhigh R)) := by
  let θ := C.quotientRootPointLie hS ha hhigh R
  have hrep (g : rationalPoints H) (hg : g ∈ rootGroupPoints i a) :
      ∃ p : rationalPoints U, rationalPoints.map j p = g ∧
      GenericLie.equiv R H (extendPointLie θ g) =
        (C.rootQuotientPointLieEquiv hS ha hhigh (Additive.ofMul (rationalPoints.map C.q p))).val := by
    let g₀ : rootGroupPoints i a := ⟨g, hg⟩
    let p := (hj.pointsEquiv (Over.mk (𝟙 _))).symm g₀
    refine ⟨p, hj.pointsEquiv_symm_comp g₀, ?_⟩
    rw [extendPointLie_of_mem θ hg]
    have hp : hj.pointsEquiv (Over.mk (𝟙 _)) p = g₀ := MulEquiv.apply_symm_apply _ _
    change GenericLie.equiv R H (θ (Additive.ofMul g₀)) = _
    rw [← hp]
    exact C.equiv_quotientRootPointLie_map hS ha hhigh R p
  refine ⟨fun g hg h hh => extendPointLie_mul θ hg hh, ?_, ?_⟩
  · intro g hg
    obtain ⟨p, hp, hθ⟩ := hrep g hg
    have hz : (rationalPoints.map C.q p = 1) ↔ g ∈ rootGroupPoints i (2 • a) := by
      rw [← hp]
      change p ≫ C.q.hom.hom = 1 ↔ p ∈ ((subgroup i (2 • a)).comap j).carrier _
      rw [← C.isFppfQuotient.2.2.2, mem_range_kernelι_iff]
    have hq : extendPointLie θ g = 0 ↔ rationalPoints.map C.q p = 1 := by
      rw [← (GenericLie.equiv R H).map_eq_zero_iff, hθ]
      constructor
      · intro hv
        have h₀ : C.rootQuotientPointLieEquiv hS ha hhigh
            (Additive.ofMul (rationalPoints.map C.q p)) = 0 := Subtype.ext hv
        rw [← (C.rootQuotientPointLieEquiv hS ha hhigh).map_zero,
          (C.rootQuotientPointLieEquiv hS ha hhigh).injective.eq_iff] at h₀
        exact congrArg Additive.toMul h₀
      · intro hp₀
        rw [hp₀, ofMul_one, map_zero]
        rfl
    exact hq.trans hz
  · intro g hg
    obtain ⟨p, hp, hθ⟩ := hrep g hg
    rw [hθ, ← hp]
    exact ⟨(C.rootQuotientPointLieEquiv hS ha hhigh
      (Additive.ofMul (rationalPoints.map C.q p))).property,
      C.rootQuotientPointLieEquiv_isTorusCommutatorTangent hS ha hhigh p⟩

end CoordinateProperties

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "𝒪" => fixedFieldIntegers F

set_option maxHeartbeats 3200000 in
/-- The point coordinates of a relative root block, with the vector coordinate
characterized by weight and the infinitesimal torus commutator. For any supplied family of
smooth block models, their mapped Lie lattices are computed by these two coordinates. -/
theorem exists_blockVectorLie_of_models
    {H U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    [Smooth H.X.hom] [IsAffineHom U.X.hom] (B : BuildingData F H) (a : relativeRoots B.i)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a.val ∉ relativeRoots B.i)
    {j : U ⟶ H} (hj : (subgroup B.i a.val).IsRepresentedBy j) (x : B.Apartment)
    (N : ℝ≥0 → IntegralModel 𝒪 K U) (hN : ∀ t, (N t).IsSmooth)
    (hpts : ∀ t, ((N t).integralPoints.map (rationalPoints.map j) : Set (rationalPoints H)) =
      B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.val) :
    ∃ θ : rationalPoints H → GenericLie 𝒪 H, IsBlockVectorLie B.i a.val 𝒪 θ ∧
      ∀ (t : ℝ≥0) (X : GenericLie 𝒪 H), X ∈ (N t).lieLattice.map (GenericLie.map 𝒪 j) ↔
        ∃ g ∈ B.filtration x a.val t, ∃ w ∈ B.apartment.doubleFiltration x a.val t,
          θ g + rootVectorLie B.i B.isMaximalSplitTorus.1.1
            (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.property.1 (by decide : (2 : ℕ) ≠ 0))
            (hasNoHigherRoots_two_nsmul hhigh) 𝒪 w = X := by
  let hS := B.isMaximalSplitTorus.1.1
  let h₂₀ : 2 • a.val ≠ 0 := hS.nsmul_ne_zero a.property.1 (by decide)
  let h₂high := hasNoHigherRoots_two_nsmul hhigh
  let θW := rootVectorLie B.i hS h₂₀ h₂high 𝒪
  by_cases h₂ : 2 • a.val ∈ relativeRoots B.i
  · obtain ⟨U₂, j₂, hj₂, hc, _, _, _, _, _, _⟩ :=
      rootSubgroupRealization K H B.isConnectedReductive B.S B.i B.isMaximalSplitTorus _ h₂
    have : IsAffineHom U₂.X.hom := hc.isAffineHom
    let C := doubleRootCommutatorPairing hS B.i a.property.1 hhigh hj hj₂
    have : IsAffineHom C.V.X.hom := C.isAffineHom_V
    let θ := C.quotientRootPointLie hS a.property.1 hhigh 𝒪
    refine ⟨extendPointLie θ, isBlockVectorLie_quotient B.i hS a.property.1 hhigh 𝒪 C, ?_⟩
    intro t X
    rw [B.mem_map_lieLattice_iff_multipliableRoot a h₂ hhigh hj hj₂ C x t (N t) (hN t) (hpts t),
      B.apartment.doubleFiltration_of_mem x a.val t h₂]
    constructor
    · rintro ⟨g, hg, w, hw, hX⟩
      refine ⟨g, hg, w, hw, ?_⟩
      change extendPointLie θ (g : rationalPoints H) + θW w = X
      rw [extendPointLie_of_mem θ g.property]
      change _ + extendPointLie (vectorRootPointLie B.i hS h₂₀ h₂high 𝒪) w = _
      rw [extendPointLie_of_mem _ w.property]
      exact hX
    · rintro ⟨g, hg, w, hw, hX⟩
      have hga := B.filtration_le_rootGroup x _ _ hg
      have hwa := B.filtration_le_rootGroup x _ _ hw
      refine ⟨⟨g, hga⟩, hg, ⟨w, hwa⟩, hw, ?_⟩
      change extendPointLie θ g + extendPointLie (vectorRootPointLie B.i hS h₂₀ h₂high 𝒪) w =
        X at hX
      rwa [extendPointLie_of_mem θ hga, extendPointLie_of_mem _ hwa] at hX
  · have ha' : HasNoHigherRoots B.i a.val := by
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn'
      · exact h₂
      · exact hhigh n hn'
    let θ := rootVectorLie B.i hS a.property.1 ha' 𝒪
    refine ⟨θ, isBlockVectorLie_of_noHigherRoots B.i hS a.property.1 hhigh 𝒪 h₂ ha', ?_⟩
    obtain ⟨d, e, he⟩ := weightVectorCoordinatesOfNoHigherRoots hS B.i a.property.1 ha' hj
    intro t X
    obtain ⟨C, hC⟩ := B.exists_vectorRootCoordinateLattice a ha' hj he x t
    have hpts' : (N t).integralPoints.map (rationalPoints.map j) = B.filtration x a.val t := by
      apply SetLike.coe_injective
      rw [hpts t, KPApartmentData.filtrationBlock, B.apartment.doubleFiltration_of_not_mem x a.val t h₂,
        Subgroup.coe_bot, Set.mul_singleton]
      simp
    have : Mono j.hom.hom := hj.1
    have hinj : Function.Injective (rationalPoints.map j) := fun _ _ h => (cancel_mono j.hom.hom).mp h
    have hcm (g : rationalPoints U) := (Subgroup.mem_map_iff_mem hinj).symm.trans
      (hpts' ▸ hC g)
    rw [mem_map_lieLattice_iff_vectorRootPointLie_of_coordinates B.i hS a.property.1 ha' hj he
      (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
      (N t) (hN t) C hcm, B.apartment.doubleFiltration_of_not_mem x a.val t h₂]
    have h₁ : θW 1 = 0 :=
      (rootVectorLie_eq_zero_iff B.i hS h₂₀ h₂high 𝒪 (Subgroup.one_mem _)).mpr rfl
    constructor
    · rintro ⟨p, hp, hpX⟩
      have hg := Subgroup.mem_map_of_mem (rationalPoints.map j) hp
      rw [hpts'] at hg
      refine ⟨_, hg, 1, Subgroup.one_mem _, ?_⟩
      change θ (rationalPoints.map j p) + θW 1 = X
      rw [h₁, add_zero, show θ (rationalPoints.map j p) =
        vectorRootPointLie B.i hS a.property.1 ha' 𝒪 (Additive.ofMul (hj.pointsEquiv _ p))
        from extendPointLie_of_mem _ (hj.pointsEquiv _ p).property]
      exact hpX
    · rintro ⟨g, hg, w, hw, hX⟩
      have hw₁ : w = 1 := Subgroup.mem_bot.mp hw
      subst w
      change θ g + θW 1 = X at hX
      rw [h₁, add_zero] at hX
      rw [← hpts'] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact ⟨p, hp, (extendPointLie_of_mem _ (hj.pointsEquiv _ p).property).symm.trans hX⟩

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
