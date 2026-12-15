import Langlands.Representation.RealReductive.VoganCoinduced

/-! # Evaluation and the universal property of compact finite coinduction -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic.Coinduced

open Langlands.Archimedean.HarishChandraPair Langlands.FiniteVectors
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "B" => Q.levi.group.maximalCompact

variable (W : ModuleRep.{v,u,w} Q.parabolicPair) (T : ModuleRep.{v,u,z} Q.intermediatePair)

theorem adjoint_covariance (k : B) (a : U) (x : T.Space) :
    T.groupAction k (lift ℂ T.lieAction a x) =
      lift ℂ T.lieAction (adjoint Q k a) (T.groupAction k x) := by
  induction a using envInduction generalizing x with
  | algebraMap c =>
    rw [adjoint_apply, AlgEquiv.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul]
    rfl
  | ι X => rw [adjoint_generator, lift_ι_apply, lift_ι_apply, T.isGKModule.2.2.2]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    rw [map_mul (lift ℂ T.lieAction), Module.End.mul_apply, ha, hb, adjoint_mul,
      map_mul (lift ℂ T.lieAction), Module.End.mul_apply]

variable (f : T.Space →ₗ[ℂ] W.Space)
  (hK : ∀ k x, f (T.groupAction k x) = W.groupAction k (f x))
  (hL : ∀ (X : Q.lie) x, f (T.lieAction (X : R.complexLieAlgebra) x) = W.lieAction X (f x))

/-- The matrix coefficient map for a linear map to the inducing module. -/
def coefficient : T.Space →ₗ[ℂ] (U) →ₗ[ℂ] W.Space :=
  (LinearMap.llcomp ℂ (U) T.Space W.Space f).comp (lift ℂ T.lieAction).toLinearMap.flip

theorem coefficient_apply (x : T.Space) (a : U) :
    coefficient Q W T f x a = f (lift ℂ T.lieAction a x) := rfl

include hK in
theorem coefficient_group (k : B) (x : T.Space) :
    coefficient Q W T f (T.groupAction k x) = ambientAction Q W k (coefficient Q W T f x) := by
  ext a
  change f (lift ℂ T.lieAction a (T.groupAction k x)) =
    W.groupAction k (f (lift ℂ T.lieAction (adjoint Q k⁻¹ a) x))
  rw [← hK, adjoint_covariance, ← Module.End.mul_apply (adjoint Q k), ← map_mul, mul_inv_cancel,
    map_one, Module.End.one_apply]

include hK hL in
theorem coefficient_mem (x : T.Space) : coefficient Q W T f x ∈ space Q W := by
  constructor
  · apply (mem_algebraic_iff Q W _).mpr
    intro X a
    rw [coefficient_apply, coefficient_apply, map_mul (lift ℂ T.lieAction),
      Module.End.mul_apply, lift_ι_apply, hL]
  · let j : T.groupAction.IntertwiningMap (ambientAction Q W) :=
      (coefficient Q W T f).intertwiningMap_of_isIntertwiningMap _ _ (coefficient_group Q W T f hK)
    exact (T.isGKModule.1 x).map j

/-- The transpose of a parabolic intertwiner under coinduction. -/
def transpose (hK : ∀ k x, f (T.groupAction k x) = W.groupAction k (f x))
    (hL : ∀ (X : Q.lie) x, f (T.lieAction (X : R.complexLieAlgebra) x) = W.lieAction X (f x)) :
    T.Space →ₗ[ℂ] (moduleRep Q W).Space :=
  (coefficient Q W T f).codRestrict _ (coefficient_mem Q W T f hK hL)

theorem transpose_intertwines : T.Intertwines (moduleRep Q W) (transpose Q W T f hK hL) := by
  refine ⟨fun k x => Subtype.ext (coefficient_group Q W T f hK k x), ?_⟩
  intro X x
  apply Subtype.ext
  ext a
  change f (lift ℂ T.lieAction a (T.lieAction X x)) = f (lift ℂ T.lieAction (a * ι ℂ X) x)
  rw [map_mul (lift ℂ T.lieAction), Module.End.mul_apply, lift_ι_apply]

theorem counit_transpose : (counit Q W).comp (transpose Q W T f hK hL) = f := by
  ext x
  change f (lift ℂ T.lieAction 1 x) = f x
  rw [map_one, Module.End.one_apply]

theorem intertwiner_apply (g : T.Space →ₗ[ℂ] (moduleRep Q W).Space)
    (hg : T.Intertwines (moduleRep Q W) g) (x : T.Space) (a : U) :
    (g x : space Q W).val a = counit Q W (g (lift ℂ T.lieAction a x)) := by
  have he (b : U) : (g x : space Q W).val (b * a) =
      (g (lift ℂ T.lieAction a x) : space Q W).val b := by
    induction a using envInduction generalizing x b with
    | algebraMap c =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, map_smul, LinearMap.smul_apply, Module.End.one_apply, map_smul]
      rfl
    | ι X => rw [lift_ι_apply, hg.2]; rfl
    | add a c ha hc =>
      rw [mul_add, map_add, ha, hc, map_add, LinearMap.add_apply, map_add]
      rfl
    | mul a c ha hc =>
      rw [← mul_assoc, hc, ha, map_mul (lift ℂ T.lieAction), Module.End.mul_apply]
  have h := he 1
  rw [one_mul] at h
  exact h

variable (M : ModuleRep.{v,u,max u w} Q.parabolicPair)

set_option maxHeartbeats 800000 in
theorem isRightAdjointValue :
    ModuleRep.IsRightAdjointValue Q.coinductionMap M (moduleRep Q M) (counit Q M) := by
  refine ⟨Q.coinductionMap_isGeometric, ?_, ?_, ?_⟩
  · intro k x
    change M.groupAction k ((x : space Q M).val (adjoint Q k⁻¹ 1)) =
      M.groupAction k ((x : space Q M).val 1)
    rw [adjoint_apply, map_one]
  · intro X x
    change (x : space Q M).val (1 * ι ℂ (X : R.complexLieAlgebra)) =
      M.lieAction X ((x : space Q M).val 1)
    rw [one_mul]
    simpa only [mul_one] using (mem_algebraic_iff Q M _).mp (x : space Q M).property.1 X 1
  · intro S p hk hl
    refine ⟨transpose Q M S p hk hl, ⟨transpose_intertwines Q M S p hk hl,
      counit_transpose Q M S p hk hl⟩, ?_⟩
    rintro g ⟨hg, he⟩
    ext1 x
    apply Subtype.ext
    ext a
    change (g x : space Q M).val a = p (lift ℂ S.lieAction a x)
    rw [intertwiner_apply Q M S g hg]
    exact LinearMap.congr_fun he _

end Langlands.RealReductive.VoganThetaParabolic.Coinduced
