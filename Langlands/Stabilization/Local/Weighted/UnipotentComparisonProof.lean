import Langlands.Stabilization.Local.Weighted.UnipotentComparisonStatement
import Langlands.Stabilization.Local.Weighted.EndoscopicRestrictionProof
import Langlands.Stabilization.Local.Weighted.EquisingularComparisonProof
import Langlands.Stabilization.Local.Weighted.Expansions.CoefficientLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.LocalCoefficientProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof

/-! # Separating the maximal unipotent coefficient and the constant -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace UnipotentComparison

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

private theorem lower {A : Tests.{0,0}} {p : Filter A.Index} {N : ℕ} {I K : Type}
    [Fintype I] [Fintype K] {W : Type} [Group W] [TopologicalSpace W]
    {e : WeightedTransfer A W} {Y : CoefficientTransfer p e F I K}
    {R : EndoscopicRow.{0,0,0,0,0} Y N} {O : OrbitalWeights.{0,0,0,0,0,0} R}
    {δ : stableFibre Y.p' Y.s} (D : UnipotentFormula O δ)
    {G : Submodule ℤ (I → ℤ)} (hG : G ∈ classes R.S R.n) (hall : ∀ α ∈ R.S, α ∈ G)
    (J : Submodule ℤ (I → ℤ)) (hJ : J ∈ classes R.S R.n) (h : J ≠ G) :
    D.rho J = O.rho J (Y.fibre δ) := by
  cases D with
  | identity T =>
    change rhoIdentityJ (T.recursion O δ) J T.v = _
    rw [rhoIdentityJ_eq]
    change O.rho J (forgetStable p T.s T.v) = _
    rw [T.transfer]
  | sum hs =>
    have hlt : rootsIn R.S J ⊂ R.S := by
      classical
      refine ⟨Finset.filter_subset _ _, fun he => h ?_⟩
      exact le_antisymm (le_of_mem_classes hJ hall)
        (le_of_mem_classes hG fun _ hα => (Finset.mem_filter.mp (he hα)).2)
    obtain ⟨T, B, U, hb, hw, hu⟩ := hs J hJ hlt
    exact ((endoscopicRestrictionLaws p F N I K W e Y R T J B).2 δ hb).2.2 O U hw hu

private theorem separate {I : Type} [Fintype I] {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {S : Finset (I → ℤ)} (hS : 0 ∉ S) {G : Submodule ℤ (I → ℤ)} (hG : G ∈ classes S n)
    {d : Torus F I → ℝ} (hd : IsRadius d)
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ᶠ a in 𝓝 1, d a ≤ b * coordinateRadius a)
    {u v g h : Torus F I → ℂ} (he : GenericEq S u v)
    (hu : Equivalent S d u g) (hv : Equivalent S d v h)
    (ρ σ : ∀ J, rationalU F N S n J)
    (hl : ∀ J ∈ classes S n, J ≠ G → ρ J = σ J)
    (x y : ℂ) (b : Germ (atOne F I) ℂ)
    (hg : germ F I g = germ F I (fun _ => x) + b + ∑ J ∈ classes S n, (ρ J).val)
    (hh : germ F I h = germ F I (fun _ => y) + b + ∑ J ∈ classes S n, (σ J).val) :
    ρ G = σ G ∧ y = x := by
  classical
  let k : Torus F I → ℂ := (g - h) + (fun _ => y - x)
  have hk : germ F I k = (ρ G).val - (σ G).val := by
    have hs : (∑ J ∈ classes S n, (ρ J).val) - (∑ J ∈ classes S n, (σ J).val) =
        (ρ G).val - (σ G).val := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_single_of_mem G hG
      intro J hJ hne
      rw [hl J hJ hne, sub_self]
    have hc : (fun _ : Torus F I => y - x) = (fun _ => y) - (fun _ => x) := rfl
    unfold k
    rw [map_add, map_sub, hc, map_sub, hg, hh, ← hs]
    abel
  have hmem : germ F I k ∈ rationalU F N S n G := by
    rw [hk]
    exact Submodule.sub_mem _ (ρ G).property (σ G).property
  have heq : Equivalent S d k (fun _ => y - x) := by
    obtain ⟨r, hr, hs⟩ := hu.symm.add hd hv
    refine ⟨r, hr, fun c hc => ?_⟩
    obtain ⟨B, hB, hbound⟩ := hs c hc
    refine ⟨B, hB, ?_⟩
    filter_upwards [hbound, he] with a ha ha' hdom
    have huv := ha' (by
      intro α hα heval
      have hpos := lt_of_le_of_lt (mul_nonneg hc.le (hd.1 a)) (hdom α hα)
      simp [heval] at hpos)
    have hdiff : ((g + v) - (u + h)) a = (k - fun _ : Torus F I => y - x) a := by
      simp only [k, Pi.sub_apply, Pi.add_apply, huv]
      abel
    rw [← hdiff]
    exact ha hdom
  obtain ⟨_, _, hspace⟩ := rationalSpaceLaws F I N hN
  obtain ⟨hz, hc⟩ := (hspace S n G).2.2.2.2.2 hS hn hG d hd hb k hmem (y - x) heq
  exact ⟨Subtype.ext (sub_eq_zero.mp (hk.symm.trans hz)), sub_eq_zero.mp hc⟩

variable {X M : SourceSpace F} {t : LocalTriplet X} {L : SourceLevi X M}
  {C : ComparisonInputs t L} {U : ComparisonDomain} {laws : DescentLaws.{0}}
  {i : C.E.Idx} {D : StableFibres (C.E.levi i).Y}

private theorem individual (C : ComparisonInputs t L) (i : C.E.Idx)
    (δ : stableGeom (C.E.levi i).Y) :
    C.E.integral C.stable ((C.E.levi i).transfer.dualMap δ.val) =
      (C.E.ambient i).individual (C.stable i) δ.val := by
  classical
  let E := fun j => (C.E.levi j).entry
  let A := fun j => stableGeom (C.E.levi j).Y
  let B := fun j => (C.E.ambient j).individual (C.stable j)
  have h : C.E.transfer (Pi.single i δ) = (C.E.levi i).transfer.dualMap δ.val :=
    weightedFamilySum_single E A (fun j => (C.E.levi j).transfer.dualMap) i δ
  rw [← h]
  exact (endoscopicIntegral_transfer E A B C.descends _).trans (weightedFamilySum_single E A B i δ)

set_option maxHeartbeats 1600000 in
private theorem compare (V : UnipotentDevelopment U C laws i D)
    (ih : LocalInductionHypotheses (ComparisonAssertion U) t L)
    (hs : ∀ z ∈ equisingularSupport L, C.E.integral C.stable z = C.invariant.integral z) :
    V.δ.val ∈ D.over (D.Q.value 1) ∧ (V.P.transfer.fibre V.δ).val ∈ sourceOver M {1} ∧
    (∀ J ∈ classes V.H.S V.H.n, V.formula.rho J = V.weights.rho J (V.P.transfer.fibre V.δ)) ∧
    (C.E.ambient i).individual (C.stable i) V.δ.val =
      C.invariant.integral ((C.E.levi i).transfer.dualMap V.δ.val) := by
  obtain ⟨ho, hd, _⟩ := localCoefficient (C.E.ambient i) D (D.Q.value 1) V.Z laws V.H V.P
    V.N V.pos V.R
  let v := V.P.transfer.fibre V.δ
  have hm : v.val ∈ sourceOver M {1} := ho.symm ▸ v.property
  have hl := lower V.formula V.H.member V.H.contains
  let r := orbitalTest V.Z.p (L.constant laws)
  let W := rationalU F V.N V.H.S V.H.n
  have ht (f : X.tests.Q) :
      testCoefficient (W V.H.greatest) r (V.weights.rho V.H.greatest v) f =
        testCoefficient (W V.H.greatest) r (V.formula.rho V.H.greatest) f ∧
      (C.E.ambient i).individual (C.stable i) V.δ.val f = C.invariant.integral v.val f := by
    obtain ⟨g, hu, hg⟩ := V.ordinary f
    obtain ⟨h, hv, hh⟩ := V.endoscopic f
    have he : GenericEq V.H.S (fun a => C.invariant.integral (moveInput V.H v.val a) f)
        (fun a => (C.E.ambient i).individual (C.stable i) (V.primed (torusMap V.P.mat a)).val f) := by
      filter_upwards [V.moves, V.H.generic] with a ha hb hgen
      have hmem : moveInput V.H v.val a ∈ equisingularSupport L :=
        hb hgen (CentralTranslation.source_mem (V.H.measures a) hm)
      rw [← hs _ hmem, ← ha hgen, individual]
    have hmid (m : MiddleTerm U t L V.H.I) :
        (fun a => m.rows.E.integral m.rows.stable (m.coefficient a).val f) =
          fun a => m.rows.invariant.integral (m.coefficient a).val f := by
      funext a
      have hi := ih.2 m.levi.upper m.larger m.rows m.selected
      exact DFunLike.congr_fun ((((sourceStabilityLaws m.levi.Y X).2.2 _ _).1 _).mp hi
        _ (m.coefficient a).property) f
    simp only [hmid] at hh
    refine separate V.pos V.H.positive V.H.nonzero V.H.member V.H.radius V.H.bound he hu hv
      (fun J => testCoefficient (W J) r (V.weights.rho J v) f)
      (fun J => testCoefficient (W J) r (V.formula.rho J) f) ?_ _ _ _ hg hh
    intro J hJ hj
    rw [hl J hJ hj]
  refine ⟨hd.symm ▸ V.δ.property, hm, ?_, LinearMap.ext fun f => (ht f).2⟩
  intro J hJ
  by_cases hj : J = V.H.greatest
  · subst J
    obtain ⟨_, _, hspace⟩ := rationalSpaceLaws F V.H.I V.N V.pos
    have := (hspace V.H.S V.H.n V.H.greatest).2.2.1
    apply testInjection (W V.H.greatest) _ _ r
    exact LinearMap.ext fun f => (ht f).1.symm
  · exact hl J hJ hj

end UnipotentComparison

open UnipotentComparison in
theorem unipotentComparisonLaws : UnipotentComparisonLaws := by
  intro F _ _ _ _ _ X M t L U C laws ih hex hreg
  have hs : equisingularSupport L ≤ LinearMap.ker (C.E.integral C.stable - C.invariant.integral) := by
    refine iSup_le fun O => iSup_le fun ho => ?_
    have hm := ((equisingularComparisonLaws L).2.2 t).1 C hex hreg O ho
    intro T hT
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      ((((sourceStabilityLaws M X).2.2 _ _).1 _).mp hm T hT))
  have hc (i : C.E.Idx) (D : StableFibres (C.E.levi i).Y) (V : UnipotentDevelopment U C laws i D) :=
    UnipotentComparison.compare V ih fun _ hz => sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hz))
  refine ⟨hc, ?_⟩
  intro D hspan hexists
  have hle : C.E.unipotentSpan D ≤ LinearMap.ker (C.E.integral C.stable - C.invariant.integral) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨δ, hδ, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    by_cases h : (C.E.levi i).transfer.dualMap δ = 0
    · simp [h]
    obtain ⟨V, rfl⟩ := hexists i δ hδ h
    exact (individual C i ⟨V.δ.val, hδ.1⟩).trans (hc i (D i) V).2.2.2
  apply (((sourceStabilityLaws M X).2.2 _ _).1 _).mpr
  exact fun _ hz => sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (hspan hz)))

end Langlands.Stabilization.Local.Weighted
