import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeyl
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRayConjugation
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.Representation.RealReductive.ParabolicNilradicalLangMap

/-! # Split directions contracting the inversion subgroup -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace Langlands.RealReductive.ParabolicPair

variable (P : ParabolicPair R)

private theorem tendsto_exp_mul_iff (x c : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (t * x) * c) atTop (𝓝 0) ↔ (c ≠ 0 → x < 0) := by
  constructor
  · intro h hc
    by_contra! hx
    have h' : |c| ≤ |(0 : ℝ)| := by
      refine ge_of_tendsto h.abs ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg ht hx))
    simp only [abs_zero, not_le.mpr (abs_pos.mpr hc)] at h'
  · intro h
    by_cases hc : c = 0
    · simp [hc]
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (h hc))
    simpa only [Function.comp_apply, id_eq, zero_mul] using he.mul_const c

private theorem split_coord (H : P.splitPart) (X : P.nilradical)
    (i : Σ α : P.positiveRoots, Fin (Module.finrank ℝ (P.positiveRootSpace α))) :
    P.nilradicalRootBasis.repr (P.nilradicalLeviAd (P.splitPartExp H) X) i =
      Real.exp (i.1.val H) * P.nilradicalRootBasis.repr X i := by
  classical
  let b := P.nilradicalRootBasis
  have h : (b.coord i).comp (P.nilradicalLeviAd (P.splitPartExp H)).toLinearMap =
      Real.exp (i.1.val H) • b.coord i := by
    apply b.ext
    intro j
    have hj : P.nilradicalLeviAd (P.splitPartExp H) (b j) =
        Real.exp (j.1.val H) • b j := by
      apply Subtype.ext
      rw [coe_nilradicalLeviAd, unitConjugation_apply, ← R.ad_apply]
      exact P.ad_splitPartExp_of_mem_rootSpace H (P.nilradicalRootBasis_mem j)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hj, map_smul,
      LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    split
    · subst j
      rfl
    · simp
  exact DFunLike.congr_fun h X

/-- A split direction contracts a given radical element precisely when it is
strictly negative on every root occurring in its logarithm. -/
theorem tendsto_splitFlow_exp_iff (H : P.splitPart) (X : P.nilradical) :
    Tendsto (P.splitFlow H (P.nilradicalExpHomeomorph X : G)) atTop (𝓝 1) ↔
      ∀ i, P.nilradicalRootBasis.repr X i ≠ 0 → i.1.val H < 0 := by
  classical
  let _ : Fintype P.positiveRoots := P.positiveRoots_finite.fintype
  let b := P.nilradicalRootBasis
  let e := b.equivFun.toContinuousLinearEquiv
  let f (t : ℝ) := P.nilradicalLeviAd (P.splitPartExp (t • H)) X
  have he : (Tendsto f atTop (𝓝 0)) ↔
      Tendsto (P.splitFlow H (P.nilradicalExpHomeomorph X : G)) atTop (𝓝 1) := by
    rw [P.nilradicalExpHomeomorph.isEmbedding.tendsto_nhds_iff,
      Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    simp only [Function.comp_def, f, P.nilradicalExpHomeomorph_nilradicalLeviAd,
      P.nilradicalExpHomeomorph_zero, Subgroup.coe_one, coe_nilradicalLeviConj]
    rfl
  rw [← he, e.toHomeomorph.isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  apply forall_congr'
  intro i
  change Tendsto (fun t => b.repr (f t) i) atTop (𝓝 (b.repr 0 i)) ↔ _
  simp only [b, f, split_coord, map_smul, smul_eq_mul, map_zero, Finsupp.zero_apply]
  exact tendsto_exp_mul_iff _ _

theorem tendsto_splitFlow_mono {H H' : P.splitPart} {n : G} (hn : n ∈ P.nilradicalSubgroup)
    (h : Tendsto (P.splitFlow H n) atTop (𝓝 1))
    (h' : ∀ α ∈ P.positiveRoots, α H < 0 → α H' < 0) :
    Tendsto (P.splitFlow H' n) atTop (𝓝 1) := by
  obtain ⟨X, hX⟩ := P.nilradicalExpHomeomorph.surjective ⟨n, hn⟩
  have he : (P.nilradicalExpHomeomorph X : G) = n := congrArg Subtype.val hX
  rw [← he, tendsto_splitFlow_exp_iff] at h ⊢
  exact fun i hi => h' _ i.1.property (h i hi)

theorem tendsto_splitFlow_neg_regular {n : G} (hn : n ∈ P.nilradicalSubgroup) :
    Tendsto (P.splitFlow (-P.regularElement) n) atTop (𝓝 1) := by
  obtain ⟨X, hX⟩ := P.nilradicalExpHomeomorph.surjective ⟨n, hn⟩
  have he : (P.nilradicalExpHomeomorph X : G) = n := congrArg Subtype.val hX
  rw [← he, tendsto_splitFlow_exp_iff]
  intro i _
  rw [map_neg, neg_lt_zero]
  exact i.1.property.2

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {P Q : ParabolicPair R} (w : WeylLift P Q)

/-- Positive source roots whose transports are negative in the target chamber. -/
def inversions : Set (Module.Dual ℝ P.splitPart) :=
  {α | α ∈ P.positiveRoots ∧ α (w.split Q.regularElement) < 0}

theorem inversions_finite : w.inversions.Finite :=
  P.positiveRoots_finite.subset fun _ h => h.1

theorem splitFlow_conj (H : Q.splitPart) (n : G) (t : ℝ) :
    P.splitFlow (w.split H) (w.rep⁻¹ * n * w.rep) t =
      w.rep⁻¹ * Q.splitFlow H n t * w.rep := by
  have h := w.conjA (t • H)
  rw [map_smul, P.coverA_id, Q.coverA_id, ← P.coe_splitPartExp, ← Q.coe_splitPartExp] at h
  rw [ParabolicPair.splitFlow, ParabolicPair.splitFlow, h]
  group

/-- To contract the integration subgroup it suffices to impose inequalities
only on the roots reversed by the lift. -/
theorem contracts_of_inversions (H : P.splitPart) (hH : ∀ α ∈ w.inversions, 0 < α H)
    (u : radical Q) (n : P.coverNbar (MonoidHom.id G))
    (he : w.rep⁻¹ * (u : G)⁻¹ * w.rep = n) :
    Tendsto (P.splitFlow H (n : G)) atTop (𝓝 1) := by
  have hu : (u : G)⁻¹ ∈ Q.nilradicalSubgroup := by
    rw [← Q.coverN_id]
    exact (radical Q).inv_mem u.property
  have hn : (n : G) ∈ P.oppositePair.nilradicalSubgroup := by
    rw [← P.coverNbar_id]
    exact n.property
  have hc : Tendsto (P.splitFlow (w.split (-Q.regularElement)) (n : G)) atTop (𝓝 1) := by
    rw [← he]
    simp only [show P.splitFlow (w.split (-Q.regularElement)) (w.rep⁻¹ * (u : G)⁻¹ * w.rep) =
      fun t => w.rep⁻¹ * Q.splitFlow (-Q.regularElement) (u : G)⁻¹ t * w.rep from
        funext (w.splitFlow_conj _ _)]
    simpa only [mul_one, inv_mul_cancel] using
      ((Q.tendsto_splitFlow_neg_regular hu).const_mul w.rep⁻¹).mul_const w.rep
  apply P.oppositePair.tendsto_splitFlow_mono hn hc
  intro α hα hneg
  have ha : -α ∈ P.positiveRoots := by
    refine ⟨P.isRoot_neg hα.1, ?_⟩
    have he' : 0 < α (-P.regularElement) := hα.2
    simpa only [LinearMap.neg_apply, map_neg] using he'
  have hi : -α ∈ w.inversions := by
    refine ⟨ha, ?_⟩
    simpa only [map_neg, LinearMap.neg_apply] using hneg
  simpa only [LinearMap.neg_apply, neg_pos] using hH _ hi

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
