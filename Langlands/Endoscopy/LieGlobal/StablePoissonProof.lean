import Langlands.Endoscopy.LieGlobal.StablePoisson
import Langlands.Endoscopy.LieGlobal.StableClassesProof
import Langlands.Endoscopy.LieGlobal.SupportedPoissonProof
import Langlands.Endoscopy.LieGlobal.ToralRegularityProof

/-! # Proof of the iterated orbital expansion and Poisson equality -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Opposite
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme Weighted.RationalLie

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "V" => Additive (lieKernel G k)

set_option maxHeartbeats 800000 in
theorem regular_of_stable (hG : IsConnectedReductive G) {K : Type u} [Field K] [Algebra k K]
    {X Y : V} (hX : RegularTorus X) (hY : Y ∈ LieKernel.stable G K X) :
    RegularTorus Y := by
  obtain ⟨a, ha⟩ := hY
  let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
  let : IsAffineHom H.X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
    infer_instance
  let : LocallyOfFiniteType H.X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
    infer_instance
  let t := (Lie.affineBaseChangeEquiv k K G K).symm a
  let s := HomScheme.basePointOfAffine H t
  have ht : H.constantPoint s ((algSpec (CommRingCat.of K)).obj
      (op (CommAlgCat.of (CommRingCat.of K) K))) = t := by
    dsimp only [s]
    rw [HomScheme.constantPoint_basePointOfAffine,
      show Algebra.ofId (CommRingCat.of K) K = AlgHom.id _ _ from Subsingleton.elim _ _,
      Lie.affineMap_id]
  have he : Lie.targetMapLinear (H.innerIso s).hom K
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G X.toMul)) =
      Additive.ofMul (Lie.kernelFieldExtension (K := K) G Y.toMul) := by
    rw [Lie.targetMapLinear_innerIso, ht]
    apply (Lie.kernelBaseChangeLinearEquiv k K G K).injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint]
    dsimp only [t]
    rw [MulEquiv.apply_symm_apply]
    change adjoint G K a ((Lie.kernelBaseChangeLinearEquiv k K G K)
      ((Lie.kernelBaseChangeLinearEquiv k K G K).symm _)) =
      (Lie.kernelBaseChangeLinearEquiv k K G K) ((Lie.kernelBaseChangeLinearEquiv k K G K).symm _)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact ha
  have h := ((toralRegularity hG X).2 K (H.innerIso s)).mp hX
  rw [he] at h
  apply ((toralRegularity hG Y).2 K (Iso.refl H)).mpr
  rw [Iso.refl_hom, Lie.targetMapLinear_id]
  exact h

variable [NumberField k] {n : ℕ} {f : Additive (lieKernel G (Adeles k)) → ℂ}

local notation "L" => AlgebraicClosure k
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

set_option maxHeartbeats 1000000 in
theorem stableExpansion (hG : IsConnectedReductive G) (c : Lie.FiniteCoordinates G n)
    (hf : HasEllipticProjection f) {s : ℂ} (hs : HasLieOrbitalExpansion.{u,u} f s) :
    HasStableExpansion f s := by
  let : Countable (V) := (lieRow c (.of k k)).injective.countable
  refine ⟨fun X hX => (hf.toral hX).regular hG, (stableClasses L (contributing f)).1, ?_⟩
  intro P hP hreg I r hr D v
  obtain ⟨hv, hu, hc⟩ := (stableClasses L P).2 r hr
  have hcover : CoversLieOrbits f v := by
    refine ⟨hu, ?_⟩
    intro g X hX
    obtain ⟨i, hi⟩ := hr.2.2 X (hP ⟨g, hX⟩)
    obtain ⟨d, hd⟩ := hc i X hi
    exact ⟨⟨i,d⟩, hd⟩
  constructor
  · intro d
    have h : RegularTorus (v d) := regular_of_stable hG (hreg _ (hr.1 d.1)) (hv d)
    exact ⟨h, (lieOrbital hG c (v d)).2.2.1 (toral_of_regular h).commute⟩
  · intro M
    obtain ⟨hi, hsum⟩ := hs v hcover M
    refine ⟨fun d => ⟨(hi d).1, fun hd => ?_⟩, hsum.summable.sigma_factor,
      hsum.sigma (fun i => (hsum.summable.sigma_factor i).hasSum)⟩
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (M d).rational_compatible.nonzero)
      ((hi d).2 hd)

theorem stablePoisson : StablePoissonStatement.{u} := by
  intro k _ _ G _ _ hG n c B hB ψ hψ f hf he he'
  obtain ⟨hs, hs'⟩ := orbitalPoisson.{u,u} hG c B hB ψ hψ f hf he.elliptic he'.elliptic
  exact ⟨stableExpansion hG c he hs, stableExpansion hG c he' hs'⟩

end Langlands.Endoscopy.LieGlobal
