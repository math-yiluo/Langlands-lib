import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # Lie lattice reflection for fixed-point models -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

section LieKernel

variable {R : CommRingCat.{u}} {A : Type u} [CommRing A] [Algebra R A]
  {G H : GroupScheme (Spec R)} {Θ : Type u} [Group Θ]
  {θ : Θ →* Aut H} {c : G ⟶ H}

/-- The tangent points of the fixed-point scheme are the fixed tangent points
of the ambient group. -/
theorem IsFixedPointRepresentation.mem_range_targetMap_iff
    (hc : IsFixedPointRepresentation θ c) (y : lieKernel H A) :
    y ∈ (Lie.targetMap c A).range ↔
      ∀ t : Θ, Lie.targetMap (θ t).asIso.hom A y = y := by
  let : Mono c.hom.hom := hc.1
  constructor
  · rintro ⟨x, rfl⟩ t
    apply Subtype.ext
    exact ((hc.2 _ _).mp ⟨x.val, rfl⟩) t
  · intro hy
    obtain ⟨x, hx⟩ := (hc.2 _ y.val).mpr fun t =>
      congrArg (fun z : lieKernel H A => z.val) (hy t)
    have hx₀ : (x : Lie.AffinePoints G (DualNumber A)) ∈ (Lie.reduction G (A := A)).ker := by
      apply mem_lieKernel_of_comp c
      rw [hx]
      exact y.property
    exact ⟨⟨x, hx₀⟩, Subtype.ext hx⟩

end LieKernel

section IntegralModels

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {Θ : Type u} [Group Θ] {θ : Θ →* Aut H} {c : G ⟶ H}
  {M : IntegralModel R K G} {N : IntegralModel R K H}
  {θN : Θ →* Aut N.group} (incl : M.Hom N c)

/-- If the model represents fixed points and the generic action is compatible,
membership in the model's Lie lattice is reflected by the generic differential. -/
theorem lieLattice_comap_eq_of_fixedPointRepresentation
    (hc : IsFixedPointRepresentation θ c)
    (hincl : IsFixedPointRepresentation θN incl.hom)
    (hN : ∀ t : Θ,
      (GroupScheme.baseChange (Spec.algebraMap R K)).map (θN t).asIso.hom ≫ N.genericIso.hom =
        N.genericIso.hom ≫ (θ t).asIso.hom) :
    N.lieLattice.comap (GenericLie.map R c) = M.lieLattice := by
  apply le_antisymm
  · intro X hX
    obtain ⟨Y, hY⟩ := (N.mem_lieLattice (GenericLie.map R c X)).mp hX
    have hgen : ∀ t : Θ, GenericLie.map R (θ t).asIso.hom (GenericLie.map R c X) =
        GenericLie.map R c X := by
      intro t
      exact congrArg Additive.ofMul
        ((hc.mem_range_targetMap_iff (Lie.targetMap c K (Additive.toMul X))).mp
          ⟨Additive.toMul X, rfl⟩ t)
    have hfixed : ∀ t : Θ, Lie.targetMap (θN t).asIso.hom R (Additive.toMul Y) =
        Additive.toMul Y := by
      intro t
      let a : N.Hom N (θ t).asIso.hom := ⟨(θN t).asIso.hom, hN t⟩
      apply Additive.ofMul.injective
      apply N.lieMap_injective
      change N.lieMap (Lie.targetMapLinear a.hom R Y) = N.lieMap Y
      rw [a.lieMap_naturality, hY, hgen t]
    obtain ⟨Z, hZ⟩ := (hincl.mem_range_targetMap_iff (Additive.toMul Y)).mpr hfixed
    refine ⟨Additive.ofMul Z, ?_⟩
    let : Mono c.hom.hom := hc.1
    have hinj : Function.Injective (GenericLie.map R c) :=
      Lie.targetMapLinear_injective c K
    apply hinj
    rw [← incl.lieMap_naturality, ← hY]
    exact congrArg (fun z : lieKernel N.group R => N.lieMap (Additive.ofMul z)) hZ
  · intro X hX
    exact incl.map_lieLattice_le (Submodule.mem_map_of_mem hX)

end IntegralModels

namespace MaximalUnramified

/-- At any depth at which smooth fixed-point descent holds, the Lie lattice
of the lower group pulls back from the lattice of the upper model. -/
def FixedPointLieLatticeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (Θ : Type u) [Group Θ] (θ : Θ →* Aut H) (c : G ⟶ H),
    IsFixedPointRepresentation θ c →
    ∀ (P : Subgroup (rationalPoints G)) (Q : Subgroup (rationalPoints H)),
      HasFixedPointModel F θ c P Q →
      ∀ (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G)
        (N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H),
        M.IsSmooth → M.integralPoints = P → N.IsSmooth → N.integralPoints = Q →
        N.lieLattice.comap (GenericLie.map (fixedFieldIntegers F) c) = M.lieLattice

theorem fixedPointLieLattice : FixedPointLieLatticeStatement.{u} := by
  intro F _ _ _ _ G H _ _ Θ _ θ c hc P Q hfix M N hM hMP hN hNQ
  obtain ⟨θN, hθN, M', incl, hM', hM'P, hincl⟩ := hfix.2 N hN hNQ
  exact (lieLattice_comap_eq_of_fixedPointRepresentation incl hc hincl hθN).trans
    (IntegralModel.lieLattice_eq_of_integralPoints_eq
      (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
      hM' hM (hM'P.trans hMP.symm))

end MaximalUnramified

end Langlands.Geometry.Building
