import Langlands.Endoscopy.GeometricTransfer.ArchNormClasses
import Langlands.Endoscopy.GeometricTransfer.TorusCharacteristic
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Topology for analytic descent of the geometric norm -/

noncomputable section
open Set Topology CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances

universe u
namespace TwistedTrace.Embedding
variable {F : Type u} [RCLike F] (e : Embedding F)
local notation "K" => AlgebraicClosure F

theorem surjective : Function.Surjective e.map := by
  let f := (e.map.comp (algebraMap F K)).comp (algebraMap ℝ F)
  have hf : Continuous f := e.continuous.comp (continuous_algebraMap ℝ F)
  have hr (r : ℝ) : e.map (algebraMap F K (algebraMap ℝ F r)) = (r : ℂ) :=
    DFunLike.congr_fun (Complex.ringHom_eq_ofReal_of_continuous hf) r
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) zero_lt_two
  have hi' : e.map i ^ 2 = Complex.I ^ 2 := by
    rw [Complex.I_sq, ← map_pow, hi, map_neg, map_one]
  have hI : ∃ j, e.map j = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi' with h | h
    · exact ⟨i, h⟩
    · exact ⟨-i, by rw [map_neg, h, neg_neg]⟩
  obtain ⟨j, hj⟩ := hI
  intro z
  refine ⟨algebraMap F K (algebraMap ℝ F z.re) + algebraMap F K (algebraMap ℝ F z.im) * j, ?_⟩
  rw [map_add, map_mul, hr, hr, hj, Complex.re_add_im]

/-- The norm on the geometric field induced by the chosen embedding. -/
abbrev field : NormedField K := NormedField.induced K ℂ e.map e.map.injective

def homeo : letI := e.field
    K ≃ₜ ℂ := by
  let := e.field
  let h := Equiv.ofBijective e.map ⟨e.map.injective, e.surjective⟩
  have hi : Isometry e.map := fun _ _ => rfl
  exact ⟨h, hi.continuous, hi.isEmbedding.isInducing.continuous_iff.mpr
    (by rw [show e.map ∘ h.invFun = id from funext h.apply_symm_apply]; exact continuous_id)⟩

theorem properSpace : letI := e.field
    ProperSpace K := by
  let := e.field
  have hi : Isometry e.map := fun _ _ => rfl
  refine ⟨fun x r => ?_⟩
  rw [← hi.preimage_closedBall]
  exact e.homeo.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (e.map x) r)

open TorusCharacteristic
open scoped Matrix

variable {n : ℕ}

theorem pair_map (M : GL (Fin n) K) : letI := e.field
    pair (Matrix.GeneralLinearGroup.map e.map M) =
      (e.map ∘ (pair M).1, e.map ∘ (pair M).2) := by
  let := e.field
  have hc (A : GL (Fin n) K) :
      coeff (Matrix.GeneralLinearGroup.map e.map A).val = e.map ∘ coeff A.val := by
    funext j
    change (A.val.map e.map).charpoly.coeff j.val = e.map (A.val.charpoly.coeff j.val)
    rw [Matrix.charpoly_map, Polynomial.coeff_map]
  exact Prod.ext (hc M) (by
    change coeff ((Matrix.GeneralLinearGroup.map e.map M)⁻¹).val = _
    rw [← map_inv]
    exact hc M⁻¹)

theorem proper_torus {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffine H.X.left]
    {S : CommGroupScheme (Spec (CommRingCat.of K))} [IsAffine S.X.left] (hS : IsSplitTorus S.toGrp)
    (j : S.toGrp ⟶ H) (hj : IsClosedSubgroup j)
    (σ : MatrixRepresentation H (Fin n)) (hσ : IsClosedSubgroup σ) :
    letI := e.field
    letI := rationalPointTopology K S.toGrp.X
    IsProperMap (fun t : rationalPoints S.toGrp => pair
      (Matrix.GeneralLinearGroup.map e.map (σ.rationalMatrix (rationalPoints.map j t)))) := by
  let := e.field
  have := e.properSpace
  let := rationalPointTopology K S.toGrp.X
  let f : (Fin n → K) ≃ₜ (Fin n → ℂ) := Homeomorph.piCongrRight fun _ => e.homeo
  simp_rw [e.pair_map]
  exact (f.prodCongr f).isProperMap.comp (TorusCharacteristic.proper_torus hS j hj σ hσ)

end TwistedTrace.Embedding

namespace GeometricNorm

theorem quotient {k : Type u} [NormedField k] [ProperSpace k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (j : G ⟶ H) (hj : Function.Surjective (rationalPoints.map j)) :
    letI := rationalPointTopology k G.X
    letI := rationalPointTopology k H.X
    IsQuotientMap (rationalPoints.map j) := by
  let := rationalPointTopology k G.X
  let := rationalPointTopology k H.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup k G
  let : IsTopologicalGroup (rationalPoints H) := rationalPoint_isTopologicalGroup k H
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace k G
  let : LocallyCompactSpace (rationalPoints H) := rationalPoint_locallyCompactSpace k H
  let : T2Space (rationalPoints G) := rationalPoint_t2Space k G
  let : T2Space (rationalPoints H) := rationalPoint_t2Space k H
  let : SecondCountableTopology (RingPoint k G.X k) := affineSchemePointSecondCountability k k G.X
  let : SecondCountableTopology (rationalPoints G) :=
    (rationalPointHomeomorph k G.X).isEmbedding.secondCountableTopology
  have hc : Continuous (rationalPoints.map j) := continuous_rationalPointMap k j.hom.hom
  exact ((rationalPoints.map j).isOpenMap_of_sigmaCompact hj hc).isQuotientMap hc hj

/-- Continuously extend a function constant on the fibers of a quotient followed
by a proper map. -/
theorem extend {T U X : Type*} [TopologicalSpace T] [TopologicalSpace U]
    [TopologicalSpace X] [NormalSpace X] {m : ℕ}
    {q : T → U} (hq : IsQuotientMap q) {f : U → X} (hf : IsProperMap f)
    {g : T → Fin m → ℂ} (hg : Continuous g)
    (h : ∀ ⦃a b⦄, f (q a) = f (q b) → g a = g b) :
    ∃ w : C(X, Fin m → ℂ), ∀ t, w (f (q t)) = g t := by
  have hr : IsQuotientMap (rangeFactorization f) :=
    (hf.isClosedMap.codRestrict (fun x => mem_range_self x)).isQuotientMap
      hf.continuous.rangeFactorization rangeFactorization_surjective
  let r : C(T, range f) := ⟨_, (hr.comp hq).continuous⟩
  have hd : IsQuotientMap r := hr.comp hq
  let v : C(T, Fin m → ℂ) := ⟨g, hg⟩
  have he : Function.FactorsThrough v r := fun _ _ hab => h (congrArg Subtype.val hab)
  obtain ⟨w, hw⟩ := ContinuousMap.exists_restrict_eq hf.isClosedMap.isClosed_range (hd.lift v he)
  exact ⟨w, fun t => (DFunLike.congr_fun hw (r t)).trans
    (DFunLike.congr_fun (hd.lift_comp v he) t)⟩

end GeometricNorm
end Langlands.Endoscopy.GeometricTransfer
