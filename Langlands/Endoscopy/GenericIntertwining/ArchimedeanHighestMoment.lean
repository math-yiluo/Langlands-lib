import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExceptionalMoment
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluationShift
import Langlands.Representation.Archimedean.ParabolicRootDecomposition
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Reduction to a highest moment modulo meromorphically extendible moments -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.RealReductive.ParabolicPair Module MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem maximal_joint {ι : Type*} [Nontrivial V] (A : ι → End ℂ V)
    (hA : ∀ i k x, A i (A k x) = A k (A i x)) (i : ι) :
    ∃ (v : V) (a : ℂ), v ≠ 0 ∧ A i v = a • v ∧
      (∀ k, ∃ z : ℂ, A k v = z • v) ∧
      ∀ t : ℝ, 0 < t → ∀ y, A i y = (a + (t : ℂ)) • y → y = 0 := by
  classical
  let s := (A i).finite_hasEigenvalue.toFinset
  have hs (a : ℂ) : a ∈ s ↔ (A i).HasEigenvalue a := Set.Finite.mem_toFinset _
  obtain ⟨z, hz⟩ := (A i).exists_eigenvalue
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image Complex.re ⟨z, (hs z).mpr hz⟩
  let U := (A i).eigenspace a
  let F : Set (Submodule ℂ V) := {W | W ≤ U ∧ W ≠ ⊥ ∧ ∀ k, ∀ x ∈ W, A k x ∈ W}
  have stable (k : ι) (c : ℂ) (l : ι) (x : V) (hx : x ∈ (A k).eigenspace c) :
      A l x ∈ (A k).eigenspace c := by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hA, hx, map_smul]
  have hU : U ∈ F := ⟨le_rfl, (hs a).mp ha, stable i a⟩
  obtain ⟨W, ⟨hWU, hW, hstable⟩, hmin⟩ := wellFounded_lt.has_min F ⟨U, hU⟩
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  refine ⟨v, a, hne, Module.End.mem_eigenspace_iff.mp (hWU hv), ?_, ?_⟩
  · intro k
    let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    let B : End ℂ W := (A k).restrict (fun x hx => hstable k x hx)
    obtain ⟨c, hc⟩ := B.exists_eigenvalue
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    have hx' : x.val ∈ (A k).eigenspace c := by
      apply Module.End.mem_eigenspace_iff.mpr
      exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx.1)
    have hF : W ⊓ (A k).eigenspace c ∈ F := by
      refine ⟨inf_le_left.trans hWU, ?_, fun l y hy =>
        ⟨hstable l y hy.1, stable k c l y hy.2⟩⟩
      exact (Submodule.ne_bot_iff _).mpr ⟨x.val, ⟨x.property, hx'⟩,
        fun h => hx.2 (Subtype.ext h)⟩
    have he := eq_of_le_of_not_lt inf_le_left (hmin _ hF)
    have hv' : v ∈ W ⊓ (A k).eigenspace c := he.symm ▸ hv
    exact ⟨c, Module.End.mem_eigenspace_iff.mp hv'.2⟩
  · intro t ht y hy
    by_contra hne'
    have hc : (A i).HasEigenvalue (a + (t : ℂ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hy, hne'⟩)
    have hle := hmax _ ((hs _).mpr hc)
    rw [Complex.add_re, Complex.ofReal_re] at hle
    exact (lt_add_of_pos_right a.re ht).not_ge hle

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

private theorem maximal_mod {L : Type*} [AddCommGroup L] [Module ℝ L]
    (A : L →ₗ[ℝ] End ℂ V) (H : L) (S : Submodule ℂ V) (hS : S ≠ ⊤)
    (hA : ∀ X Y, A X * A Y = A Y * A X) (hstable : ∀ X, ∀ x ∈ S, A X x ∈ S) :
    ∃ (e : V) (c : L →ₗ[ℝ] ℂ), e ∉ S ∧ (∀ X, A X e - c X • e ∈ S) ∧
      ∀ T : End ℂ V, (∀ x ∈ S, T x ∈ S) → ∀ t : ℝ, 0 < t →
        A H * T - T * A H = (t : ℂ) • T → T e ∈ S := by
  let : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
  let B : L → End ℂ (V ⧸ S) := fun X => S.mapQ S (A X) (fun {x} hx => hstable X x hx)
  have hB (X Y : L) (x : V ⧸ S) : B X (B Y x) = B Y (B X x) := by
    obtain ⟨e, rfl⟩ := S.mkQ_surjective x
    exact congrArg S.mkQ (DFunLike.congr_fun (hA X Y) e)
  obtain ⟨v, a, hv, ha, heig, hmax⟩ := maximal_joint B hB H
  obtain ⟨e, rfl⟩ := S.mkQ_surjective v
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let c := ((ℓ.comp S.mkQ).restrictScalars ℝ).comp
    (((LinearMap.applyₗ e : End ℂ V →ₗ[ℂ] V).restrictScalars ℝ).comp A)
  have mem (x : V) : x ∈ S ↔ S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).symm
  refine ⟨e, c, fun h => hv ((mem e).mp h), ?_, ?_⟩
  · intro X
    obtain ⟨z, hz⟩ := heig X
    change S.mkQ (A X e) = z • S.mkQ e at hz
    have hc : c X = z := by
      change ℓ (S.mkQ (A X e)) = z
      rw [hz, map_smul, hℓ, smul_eq_mul, mul_one]
    rw [mem, map_sub, map_smul, hz, hc, sub_self]
  · intro T hT t ht htT
    let C := S.mapQ S T (fun {x} hx => hT x hx)
    have hcomm : B H (C (S.mkQ e)) - C (B H (S.mkQ e)) = (t : ℂ) • C (S.mkQ e) := by
      have h := congrArg S.mkQ (DFunLike.congr_fun htT e)
      rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul] at h
      exact h
    rw [mem]
    apply hmax t ht
    change B H (C (S.mkQ e)) = (a + (t : ℂ)) • C (S.mkQ e)
    rw [ha, map_smul] at hcomm
    rw [sub_eq_iff_eq_add.mp hcomm, add_smul, add_comm]

end Linear

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q) {j : ℕ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} [BorelSpace w.domain]
  (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)

local notation "E" => P.nilradicalCoeffSpace j
local notation "δ" => P.determinantShift j
local notation "H" => Q.regularElement
local notation "d" => IsTranslationSpace.leftDerivative (P.isTranslationSpace_nilradicalCoeffSpace j) R
local notation "S" => w.meromorphicCoeffs hσ hμ j

/-- A coefficient of split weight `c` modulo the meromorphic moments, killed there by
the target nilradical and with nonexceptional weight at the regular element. -/
def IsHighestMoment (e : E) (c : Q.ComplexDual) : Prop :=
  (∀ X : Q.splitPart, d (Q.splitLieMap X) e - c X • e ∈ S) ∧
  (∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ Q.nilradical → d Y e ∈ S) ∧
  c H ≠ -(δ (w.split H))

variable [IsFiniteMeasureOnCompacts μ] (hw : w.HasOppositeRepresentatives)

include hw in
theorem exists_highestMoment (hS : S ≠ ⊤) :
    ∃ (e : E) (c : Q.ComplexDual), e ∉ S ∧ w.IsHighestMoment hσ hμ e c := by
  let A := (d).comp Q.splitLieMap
  have hA (X Y : Q.splitPart) : A X * A Y = A Y * A X := by
    have h : ⁅Q.splitLieMap X, Q.splitLieMap Y⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr (Q.commute X X.property Y Y.property))
    apply sub_eq_zero.mp
    change ⁅d (Q.splitLieMap X), d (Q.splitLieMap Y)⁆ = 0
    rw [← IsTranslationSpace.leftDerivative_lie, h, map_zero]
  obtain ⟨e, c, he, hc, hmax⟩ := maximal_mod A H S hS hA
    (fun X _ hx => w.split_mem_meromorphicCoeffs hσ hμ hx X)
  refine ⟨e, c, he, hc, ?_, ?_⟩
  · intro Y hY
    have hy : Y ∈ Q.nilradical.comap R.lieAlgebra.toSubmodule.subtype := hY
    rw [Q.nilradical_comap_eq_iwasawaNilpotentSpace] at hy
    change Y ∈ ⨆ t : {t : ℝ // 0 < t},
      (LieAlgebra.ad ℝ R.lieAlgebra Q.regularLie).eigenspace t.val at hy
    refine Submodule.iSup_induction _ (motive := fun Z => d Z e ∈ S) hy ?_ ?_ ?_
    · intro t Z hZ
      have hn : Z ∈ Q.nilradical.comap R.lieAlgebra.toSubmodule.subtype := by
        rw [Q.nilradical_comap_eq_iwasawaNilpotentSpace]
        exact Submodule.mem_iSup_of_mem t hZ
      refine hmax (d Z) (fun _ hx => w.nil_mem_meromorphicCoeffs hσ hμ hx (X := Z) hn)
        t.val t.property ?_
      rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hZ
      change ⁅d Q.regularLie, d Z⁆ = (t.val : ℂ) • d Z
      rw [← IsTranslationSpace.leftDerivative_lie, hZ, map_smul]
      exact (IsScalarTower.algebraMap_smul ℂ t.val (d Z)).symm
    · rw [map_zero, LinearMap.zero_apply]
      exact (S).zero_mem
    · intro x y hx hy
      rw [map_add, LinearMap.add_apply]
      exact (S).add_mem hx hy
  · intro h
    apply he
    apply w.mem_meromorphicCoeffs_of_exceptional hσ hμ hw
    rw [← h]
    exact hc H

/-- It suffices to extend the moments satisfying the highest weight conditions. -/
def continuationOfHighestMoments
    (h : ∀ (i : ℕ) (e : P.nilradicalCoeffSpace (i + 1)) (c : Q.ComplexDual),
      w.IsHighestMoment hσ hμ e c → e ∈ w.meromorphicCoeffs hσ hμ (i + 1)) :
    w.Continuation σ μ :=
  w.continuationOfMoments hσ hμ hw fun i e => by
    rw [← w.mem_meromorphicCoeffs hσ hμ]
    by_contra he
    have hne : w.meromorphicCoeffs hσ hμ (i + 1) ≠ ⊤ :=
      fun heq => he (by rw [heq]; exact Submodule.mem_top)
    obtain ⟨f, c, hf, hc⟩ := w.exists_highestMoment hσ hμ hw hne
    exact hf (h i f c hc)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
