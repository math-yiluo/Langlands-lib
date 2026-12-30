import Langlands.GroupScheme.IntegralModel.GeometricBounded
import Langlands.GroupScheme.IntegralModel.GeometricSpecialFibre
import Langlands.GroupScheme.IntegralModel.KernelPower
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Reduction of inertia-fixed sections in a smooth ground model -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison GaloisPoint
open Langlands.LocalGalois Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
set_option maxRecDepth 12000

namespace GeometricReduction

private theorem lift {A B C : Type u} [Group A] [Group B] [Group C]
    (i : B →* C) (hi : Function.Injective i) (f : A →* C) (hf : ∀ x, f x ∈ i.range) :
    ∃ t : A →* B, ∀ x, i (t x) = f x := by
  choose t ht using show ∀ x, ∃ b, i b = f x from hf
  exact ⟨{ toFun := t
           map_one' := hi (by rw [ht, map_one, map_one])
           map_mul' := fun x y => hi (by rw [ht, map_mul, map_mul, ht, ht]) }, ht⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F

local instance geoReductionNontriviallyNormedField : NontriviallyNormedField F := localNormedField F
local instance geoReductionIsUltrametricDist : IsUltrametricDist F := localNormedField_ultrametric F
local instance geoReductionCompleteSpace : CompleteSpace F := localNormedField_complete F
local instance geoReductionAlgebra : Algebra ↥𝒪[F] (sepClosureIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := valuation F) (vA := sepClosureValuation F)
local instance geoReductionIsScalarTower : IsScalarTower ↥𝒪[F] (sepClosureIntegers F) (SeparableClosure F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := valuation F) (vA := sepClosureValuation F)
local instance geoReductionIsLocalHom : IsLocalHom (algebraMap ↥𝒪[F] (sepClosureIntegers F)) :=
  integerToSepClosure_isLocalHom F

private theorem kernel_conj {J : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (M P : IntegralModel O K J) (b : rationalPoints J)
    (x : M.integralSections) (y : P.integralSections)
    (he : b * M.integralPointMap x * b⁻¹ = P.integralPointMap y) (hx : M.reduction x = 1) :
    ∃ n : ℕ, P.reduction y ^ (ringChar 𝓀[F] ^ n) = 1 := by
  let : NontriviallyNormedField K := sepClosureNormedField F
  let : TopologicalSpace (rationalPoints J) := rationalPointTopology K J.X
  let : IsTopologicalGroup (rationalPoints J) := rationalPoint_isTopologicalGroup K J
  have hp : (ringChar 𝓀[F] : O) ∈ maximalIdeal O := by
    apply (residue_eq_zero_iff _).mp
    rw [map_natCast, ← map_natCast (residueToSepClosure F), CharP.cast_eq_zero, map_zero]
  have hm (z : O) : z ∈ maximalIdeal O ↔ ‖algebraMap O K z‖ < 1 := by
    rw [Valuation.mem_maximalIdeal_iff (v := sepClosureValuation F)]
    exact NNReal.coe_lt_coe.symm
  have hi (z : O) : ‖algebraMap O K z‖ ≤ 1 := NNReal.coe_le_coe.mpr z.property
  have hc : Continuous (MulAut.conj b).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact M.kernel_pow_map P Topology.IsInducing.subtypeVal hi hm hp
    (MulAut.conj b).toMonoidHom hc x y he hx

variable {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "J" => baseChanged F K G
local notation "e" => baseChangeCoeffEquiv F K G

private theorem compare [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (M : IntegralModel O K J) (a : Lie.AffinePoints G K) (A : Subgroup M.integralSections)
    (hi : ∀ σ ∈ separableInertia F, ∀ x : A,
      conjugate F K G σ (a⁻¹ * e (M.integralPointMap x.val) * a) =
        a⁻¹ * e (M.integralPointMap x.val) * a)
    (hs : ∀ σ : Gal(K/F), ∀ x : A, ∃ y : A,
      a⁻¹ * e (M.integralPointMap y.val) * a =
        conjugate F K G σ (a⁻¹ * e (M.integralPointMap x.val) * a))
    (σ : Gal(K/F)) (hσ : ∀ z, separableResidueHom F σ z = z ^ Nat.card 𝓀[F]) :
    ∃ N : IntegralModel 𝒪[F] F G, N.IsSmooth ∧
      ∃ (ρ : A →* Lie.AffinePoints N.specialFibre (AlgebraicClosure 𝓀[F]))
        (φ : Gal(AlgebraicClosure 𝓀[F]/𝓀[F])),
        (∀ z, φ z = z ^ Nat.card 𝓀[F]) ∧
        (∀ x y : A, a⁻¹ * e (M.integralPointMap y.val) * a =
          conjugate F K G σ (a⁻¹ * e (M.integralPointMap x.val) * a) →
          ρ y = conjugate 𝓀[F] (AlgebraicClosure 𝓀[F]) N.specialFibre φ (ρ x)) ∧
        (∀ x : A, M.reduction x.val = 1 → ∃ n : ℕ, ρ x ^ (ringChar 𝓀[F] ^ n) = 1) ∧
        (∀ x : A, ρ x = 1 → ∃ n : ℕ, M.reduction x.val ^ (ringChar 𝓀[F] ^ n) = 1) := by
  let f : A →* Lie.AffinePoints G K :=
    { toFun := fun x => a⁻¹ * e (M.integralPointMap x.val) * a
      map_one' := by simp
      map_mul' := by intro x y; simp only [Subgroup.coe_mul, map_mul]; group }
  obtain ⟨N, hn, hN⟩ := exists_containing_model M a f
    (fun x => ⟨_, ⟨x.val, rfl⟩, rfl⟩) hi hs
  let P := N.baseChange O K
  obtain ⟨t, ht⟩ := lift P.integralPointMap P.integralPointMap_injective
    ((e).symm.toMonoidHom.comp f) hN
  have ht' (x : A) : e (P.integralPointMap (t x)) = f x := by
    rw [ht]
    exact (e).apply_symm_apply _
  obtain ⟨r, φ, hr, hφ, he⟩ := exists_geometric_map N σ hσ
  let ρ := r.comp (P.reduction.comp t)
  let _ : IsAffineHom (J).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  let _ : IsAffine (J).X.left := isAffine_of_isAffineHom (J).X.hom
  let _ : LocallyOfFiniteType (J).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  let b := (e).symm a
  have hb (x : A) : b⁻¹ * M.integralPointMap x.val * b = P.integralPointMap (t x) := by
    apply (e).injective
    rw [ht', map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨N, hn, ρ, φ, hφ, ?_, ?_, ?_⟩
  · intro x y hxy
    apply he (t x) (t y)
    exact (ht' y).trans (hxy.trans (congrArg (conjugate F K G σ) (ht' x).symm))
  · intro x hx
    obtain ⟨n, h⟩ := kernel_conj M P b⁻¹ x.val (t x) (by rw [inv_inv]; exact hb x) hx
    refine ⟨n, ?_⟩
    change r (P.reduction (t x)) ^ (ringChar 𝓀[F] ^ n) = 1
    rw [← map_pow, h, map_one]
  · intro x hx
    have hy : P.reduction (t x) = 1 := hr (hx.trans (map_one r).symm)
    exact kernel_conj P M b (t x) x.val (by rw [← hb]; group) hy

end GeometricReduction

/-- Compare geometric reductions using a smooth integral model over the ground field. -/
theorem geometricReduction : GeometricReductionStatement.{u} := by
  intro F _ _ _ _ G _ _ M a A
  exact GeometricReduction.compare M a A

end Langlands.GroupScheme.IntegralModel
