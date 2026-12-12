import Langlands.Representation.RealReductive.Vogan.RealParabolicCompactIntersection
import Langlands.Representation.RealReductive.Vogan.CompactTypes

/-!
# Infinitesimal covariance for the real parabolic compact intersection

A linear map from an ambient compact module to a real parabolic module
intertwines the Lie actions on the compact intersection if it
intertwines the action of the compact group of the zero Levi.
-/

open scoped TensorProduct
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private def compactZeroLeviInclusion : P.zeroLevi.kAlgebra →ₗ⁅ℂ⁆ R.kAlgebra := by
  let j := (P.complexParabolicLie.incl.comp P.complexParabolicZeroLeviInclusion).comp
    P.zeroLevi.kAlgebra.incl
  exact
    { toLinearMap := j.toLinearMap.codRestrict R.kAlgebra.toSubmodule
        fun X => P.complexParabolicZeroLeviInclusion_mem_compact X.prop
      map_lie' := fun {X Y} => Subtype.ext (LieHom.map_lie j X Y) }

variable (E : ModuleRep.{v, u, w} R.compactPair)
  (W : ModuleRep.{v, u, z} P.realParabolicPair)
  (f : E.Space →ₗ[ℂ] W.Space)
  (hF : ∀ k x, f (E.groupAction (P.zeroLeviCompactMap k) x) = W.groupAction k (f x))

include hF in
private theorem covariance_on_zeroLeviCompactLie (Z : P.zeroLevi.kAlgebra) (x : E.Space) :
    f (E.lieAction (P.compactZeroLeviInclusion Z) x) =
      W.lieAction (P.complexParabolicZeroLeviInclusion Z.val) (f x) := by
  let A : P.zeroLevi.kAlgebra →ₗ[ℂ] W.Space := f.comp
    ((LinearMap.applyₗ (R := ℂ) x).comp (E.lieAction.comp P.compactZeroLeviInclusion).toLinearMap)
  let B : P.zeroLevi.kAlgebra →ₗ[ℂ] W.Space := (LinearMap.applyₗ (R := ℂ) (f x)).comp
    (W.lieAction.comp (P.complexParabolicZeroLeviInclusion.comp P.zeroLevi.kAlgebra.incl)).toLinearMap
  let D := LinearMap.ker (A - B)
  have hLe : P.zeroLevi.kAlgebra.toSubmodule ≤ D.map P.zeroLevi.kAlgebra.incl.toLinearMap := by
    rw [RealReductiveGroup.kAlgebra_toSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨Y, hY, rfl⟩
    let X := P.zeroLevi.compactTmul 1 ⟨Y, hY⟩
    refine ⟨X, ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    change f (E.lieAction (P.compactZeroLeviInclusion X) x) -
      W.lieAction (P.complexParabolicZeroLeviInclusion X.val) (f x) = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    rw [map_sub]
    apply sub_eq_zero.mpr
    let γ := P.zeroLevi.maximalCompactOneParameter hY
    have hγ : P.realParabolicPair.IsTangent γ (P.complexParabolicZeroLeviInclusion X.val) :=
      ⟨X.val, P.zeroLevi.isPairTangent_maximalCompactOneParameter hY, rfl⟩
    have hAmb : R.compactPair.IsTangent (fun t => P.zeroLeviCompactMap (γ t))
        (P.compactZeroLeviInclusion X) :=
      (P.realParabolicZuckermanMap_isGeometric.comp P.realParabolicCoinductionMap_isGeometric).2
        γ _ hγ
    have hE := E.isGKModule.2.2.1 (fun t => P.zeroLeviCompactMap (γ t)) _ hAmb x (ℓ.comp f)
    have hW := W.isGKModule.2.2.1 γ _ hγ (f x) ℓ
    exact hE.unique (hW.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => congrArg ℓ (hF (γ t) x)))
  obtain ⟨Y, hY, hZ⟩ := hLe Z.prop
  have he : Y = Z := Subtype.ext hZ
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he ▸ hY))

/-- Compact group covariance implies Lie covariance along the intersection
of the real parabolic and compact Lie algebras. -/
def RealParabolicCompactCovarianceStatement : Prop :=
  (∀ k x, f (E.groupAction (P.zeroLeviCompactMap k) x) = W.groupAction k (f x)) →
  ∀ (X : ↥(P.complexParabolicLie ⊓ R.kAlgebra)) (x : E.Space),
    f (E.lieAction (LieSubalgebra.inclusion inf_le_right X) x) =
      W.lieAction (LieSubalgebra.inclusion inf_le_left X) (f x)

theorem realParabolicCompactCovariance : P.RealParabolicCompactCovarianceStatement E W f := by
  intro hf X x
  have hI : P.realParabolicIntermediatePair.kAlgebra = P.complexParabolicLie ⊓ R.kAlgebra :=
    P.realParabolicCompactIntersection
  have hX : X.val ∈ P.realParabolicIntermediatePair.kAlgebra := hI.symm ▸ X.prop
  obtain ⟨Y, ⟨Z, hZ, rfl⟩, hXY⟩ := hX
  let M : P.zeroLevi.kAlgebra := ⟨Z, hZ⟩
  have hQ : LieSubalgebra.inclusion inf_le_left X = P.complexParabolicZeroLeviInclusion Z :=
    Subtype.ext hXY.symm
  have hK : LieSubalgebra.inclusion inf_le_right X = P.compactZeroLeviInclusion M :=
    Subtype.ext hXY.symm
  rw [hQ, hK]
  exact P.covariance_on_zeroLeviCompactLie E W f hf M x

#check RealParabolicCompactCovarianceStatement

end Langlands.RealReductive.ParabolicPair
