import Langlands.Representation.RealReductive.CartanIncidenceGraphStatement
import Langlands.Representation.RealReductive.AdjointPolynomialGraphProof
import Langlands.Representation.RealReductive.CartanFlagGraphProof
import Langlands.Representation.RealReductive.CartanGalleryGraphProof
import Langlands.Representation.RealReductive.CartanFlagDifferentialProof
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Module Topology Langlands.RealReductive.AdjointEnd Langlands.LinearLieGroup
open Langlands.LinearAlgebra.WeightedBasis
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

set_option maxHeartbeats 1800000 in
theorem cartanIncidenceGraph
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanIncidenceGraphStatement R := by
  intro h hh B f W r L E Y H w P k
  obtain ⟨m, n, b, hb, hb'⟩ := adjointPolynomialGraph R
  obtain ⟨l, d, hd, hd', hdv⟩ := cartanFlagGraph L _ B.b w k.val
  obtain ⟨s, t, hs, ht, hs'⟩ := cartanGalleryGraph R h B f W r
  let F : H →ₗ[ℝ] A × E := LinearMap.fst _ _ _
  let V : H →ₗ[ℝ] E × E × Y := LinearMap.snd _ _ _
  let U : H →ₗ[ℝ] E × Y := (LinearMap.snd _ _ _).comp V
  let I : H →ₗ[ℝ] E × E × E := ((LinearMap.snd _ _ _).comp F).prod
    (((LinearMap.fst _ _ _).comp V).prod ((LinearMap.fst _ _ _).comp U))
  let p := fun y : H => (b (F y), d (I y), s (U y))
  let q := fun y : H => t (U y)
  refine ⟨m, n, l, p, q, (hb.comp (.linear F)).pair
    ((hd.comp (.linear I)).pair (hs.comp (.linear U))), ht.comp (.linear U), ?_⟩
  intro g N T D hr K x a y hK hN _ _ hu hT heq hdet
  obtain ⟨ht', ⟨c, hc, hc', hcs⟩, J, hJ, hprod⟩ := hs' T.val D hr
  refine ⟨ht', ⟨c, hc, hc', ?_⟩, ?_⟩
  · filter_upwards [hcs] with Z hZ g' N' hn hz hi ho ha
    exact Prod.ext (hb' g').1 (Prod.ext (hd' _ _ _ hn hz hi ho ha) hZ)
  have hLie : ∀ X Z, T.val ⁅X, Z⁆ = ⁅T.val X, T.val Z⁆ := by
    simpa only [D.start] using D.lie 0 (Nat.zero_le _)
  obtain ⟨e, he, hsolve⟩ := cartanFlagDifferential R h hh B f k N T a
    hK hN hLie hu hT heq hdet
  refine ⟨e, J, he, ?_, hprod⟩
  intro v hv
  have db := ((hb.contDiffAt (F y) (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have dd := ((hd.contDiffAt (I y) (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have ds := ((hs.contDiffAt (U y) (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have dt := ((ht.contDiffAt (U y) (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have dp : HasFDerivAt p _ y := (db.comp y F.toContinuousLinearMap.hasFDerivAt).prodMk
    ((dd.comp y I.toContinuousLinearMap.hasFDerivAt).prodMk
      (ds.comp y U.toContinuousLinearMap.hasFDerivAt))
  have dq : HasFDerivAt q _ y := dt.comp y U.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ p y v = 0 at hv
  rw [dp.fderiv] at hv
  obtain ⟨X, hx, ha⟩ := (hb' g).2 v.1 (congrArg Prod.fst hv)
  obtain ⟨hbr, hz, hi, ho, hcj⟩ := hdv a N.val T.val v.1.2 v.2.1 v.2.2.1
    (congrArg (fun z => z.2.1) hv)
  obtain ⟨hzero, hj⟩ := hJ v.2.2 (congrArg (fun z => z.2.2) hv)
  change v.1.2 = a * LieAlgebra.ad ℂ L ((1 : ℂ) ⊗ₜ[ℝ] X) at ha
  rw [ha] at hcj
  obtain ⟨hn, hZ⟩ := hsolve ((1 : ℂ) ⊗ₜ[ℝ] X) _ _ hbr hz hi ho hcj
  refine ⟨?_, X, hx, hn, hZ, ?_⟩
  · intro hvx
    have hX : X = 0 := by
      apply Subtype.ext
      change (X : A) = 0
      rw [← Units.inv_mul_cancel_left (R.toUnits g) (X : A), ← hx, hvx, mul_zero]
    subst X
    simp only [TensorProduct.tmul_zero, map_zero, sub_zero, mul_zero, neg_zero] at ha hn hZ
    exact Prod.ext (Prod.ext hvx ha) (Prod.ext hn (Prod.ext hZ (hzero hZ)))
  · rw [dq.fderiv]
    exact hj

end Langlands.RealReductive
