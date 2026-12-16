import Langlands.Representation.RealReductive.VoganParabolicInflation
import Langlands.Representation.RealReductive.Vogan.RealParabolicCompactPair

/-! # A real parabolic inside the Levi of a theta-stable parabolic -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

/-- The section of the projection to the Levi pair. -/
def leviSection : Q.levi.group.harishChandraPair.RelativePairHom Q.parabolicPair where
  groupHom := MonoidHom.id _
  lieHom := Q.leviToLie
  map_kAlgebra X h := ⟨X,h,rfl⟩
  map_ad k X := Subtype.ext (Q.levi.map_pairAdjoint k X)

theorem leviSection_isGeometric : Q.leviSection.IsGeometric := by
  refine ⟨continuous_id, ?_⟩
  rintro γ X ⟨h0,Y,rfl,hY⟩
  refine ⟨?_, Q.levi.lieInclusion Y, rfl, ?_⟩
  · change Q.levi.compactInclusion (γ 0) = 1
    rw [h0,map_one]
  · rw [Q.levi.toUnits_eq] at hY
    exact hY

@[simp] theorem projection_leviToLie (X : Q.levi.group.complexLieAlgebra) :
    Q.projection (Q.leviToLie X) = X := Q.projectionOnLevi X

theorem exists_levi_add_nil (X : Q.lie) :
    ∃ (Y : Q.levi.group.complexLieAlgebra) (N : Q.nilradical), X = Q.leviToLie Y + N.val := by
  refine ⟨Q.projection X, ⟨X - Q.leviToLie (Q.projection X), ?_⟩, (add_sub_cancel _ _).symm⟩
  change Q.projection _ = 0
  rw [map_sub,Q.projection_leviToLie,sub_self]

variable (P : ParabolicPair Q.levi.group)

/-- Inverse image of the complexified real parabolic under the Levi projection. -/
def mixedLie : LieSubalgebra ℂ Q.lie := P.complexParabolicLie.comap Q.projection

def mixedSectionLie : P.complexParabolicLie →ₗ⁅ℂ⁆ Q.mixedLie P where
  toLinearMap := (Q.leviToLie.toLinearMap.comp P.complexParabolicLie.incl.toLinearMap).codRestrict
    (Q.mixedLie P).toSubmodule fun X => by
      change Q.projection (Q.leviToLie X) ∈ P.complexParabolicLie
      rw [Q.projection_leviToLie]
      exact X.prop
  map_lie' {X Y} := Subtype.ext (LieHom.map_lie Q.leviToLie X.val Y.val)

def mixedProjectionLie : Q.mixedLie P →ₗ⁅ℂ⁆ P.complexParabolicLie where
  toLinearMap := (Q.projection.toLinearMap.comp (Q.mixedLie P).incl.toLinearMap).codRestrict
    P.complexParabolicLie.toSubmodule fun X => X.prop
  map_lie' {X Y} := Subtype.ext (LieHom.map_lie Q.projection X.val Y.val)

@[simp] theorem mixedProjection_section (X : P.complexParabolicLie) :
    Q.mixedProjectionLie P (Q.mixedSectionLie P X) = X :=
  Subtype.ext (Q.projection_leviToLie X)

/-- The nilradical of the theta-stable parabolic belongs to every such inverse image. -/
def mixedNil : Q.nilradical →ₗ[ℂ] Q.mixedLie P :=
  Q.nilradical.subtype.codRestrict (Q.mixedLie P).toSubmodule fun N => by
    change Q.projection N.val ∈ P.complexParabolicLie
    rw [show Q.projection N.val = 0 from N.prop]
    exact Submodule.zero_mem _

theorem exists_mixedSection_add_nil (X : Q.mixedLie P) :
    ∃ (Y : P.complexParabolicLie) (N : Q.nilradical),
      X = Q.mixedSectionLie P Y + Q.mixedNil P N := by
  refine ⟨Q.mixedProjectionLie P X, ⟨X.val - Q.leviToLie (Q.projection X.val), ?_⟩,
    Subtype.ext (add_sub_cancel _ _).symm⟩
  change Q.projection _ = 0
  rw [map_sub,Q.projection_leviToLie,sub_self]

def mixedAdjoint : Representation ℂ P.zeroLevi.maximalCompact (Q.mixedLie P) :=
  Representation.subrepresentation (Q.parabolicPair.ad.comp P.zeroLeviCompactMap) (Q.mixedLie P).toSubmodule
    fun k X hX => by
      change Q.projectionMap.lieHom (Q.parabolicPair.ad (P.zeroLeviCompactMap k) X) ∈
        P.complexParabolicLie
      rw [Q.projectionMap.map_ad]
      exact (P.realParabolicPair.ad k ⟨Q.projection X,hX⟩).prop

theorem mixedSection_ad (k : P.zeroLevi.maximalCompact) (X : P.complexParabolicLie) :
    Q.mixedSectionLie P (P.realParabolicPair.ad k X) =
      Q.mixedAdjoint P k (Q.mixedSectionLie P X) :=
  Subtype.ext (Q.leviSection.map_ad (P.zeroLeviCompactMap k) X.val)

/-- Pair of the inverse image, with compact group the compact zero Levi of `P`. -/
def mixedPair : HarishChandraPair P.zeroLevi.maximalCompact (Q.mixedLie P) where
  kAlgebra := P.realParabolicPair.kAlgebra.map (Q.mixedSectionLie P)
  realForm := (Q.mixedLie P).incl ⁻¹' Q.parabolicPair.realForm
  ad := Q.mixedAdjoint P
  ad_lie k X Y := Subtype.ext (Q.parabolicPair.ad_lie (P.zeroLeviCompactMap k) X Y)
  ad_mem_kAlgebra k X hX := by
    obtain ⟨Y,hY,rfl⟩ := hX
    exact ⟨_,P.realParabolicPair.ad_mem_kAlgebra k Y hY,Q.mixedSection_ad P k Y⟩
  IsTangent γ X := ∃ Y, P.realParabolicPair.IsTangent γ Y ∧ Q.mixedSectionLie P Y = X

def mixedSection : P.realParabolicPair.RelativePairHom (Q.mixedPair P) where
  groupHom := MonoidHom.id _
  lieHom := Q.mixedSectionLie P
  map_kAlgebra X h := ⟨X,h,rfl⟩
  map_ad := Q.mixedSection_ad P

theorem mixedSection_isGeometric : (Q.mixedSection P).IsGeometric :=
  ⟨continuous_id,fun _ _ h => ⟨_,h,rfl⟩⟩

def mixedProjection : (Q.mixedPair P).RelativePairHom P.realParabolicPair where
  groupHom := MonoidHom.id _
  lieHom := Q.mixedProjectionLie P
  map_kAlgebra _ h := by
    obtain ⟨Y,hY,rfl⟩ := h
    change Q.mixedProjectionLie P (Q.mixedSectionLie P Y) ∈ P.realParabolicPair.kAlgebra
    rwa [Q.mixedProjection_section]
  map_ad k X := Subtype.ext (Q.projectionMap.map_ad (P.zeroLeviCompactMap k) X.val)

theorem mixedProjection_isGeometric : (Q.mixedProjection P).IsGeometric := by
  refine ⟨continuous_id,?_⟩
  rintro γ X ⟨Y,hY,rfl⟩
  change P.realParabolicPair.IsTangent γ (Q.mixedProjectionLie P (Q.mixedSectionLie P Y))
  rwa [Q.mixedProjection_section]

/-- Inclusion into the theta-stable parabolic pair. -/
def mixedInclusion : (Q.mixedPair P).RelativePairHom Q.parabolicPair where
  groupHom := P.zeroLeviCompactMap
  lieHom := (Q.mixedLie P).incl
  map_kAlgebra _ h := by
    obtain ⟨Y,hY,rfl⟩ := h
    exact Q.leviSection.map_kAlgebra _ (P.realParabolicPairInclusion.map_kAlgebra Y hY)
  map_ad _ _ := rfl

theorem mixedInclusion_isGeometric : (Q.mixedInclusion P).IsGeometric := by
  refine ⟨P.zeroLeviCompactMap_continuous,?_⟩
  rintro γ X ⟨Y,hY,rfl⟩
  exact Q.leviSection_isGeometric.2 _ _ ((P.realParabolicZuckermanMap_isGeometric.comp
    P.realParabolicCoinductionMap_isGeometric).2 γ Y hY)

end Langlands.RealReductive.VoganThetaParabolic
