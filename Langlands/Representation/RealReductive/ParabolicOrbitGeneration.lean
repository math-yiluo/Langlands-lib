import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicFrobenius
import Langlands.Representation.RealReductive.ParabolicCenterProjection
import Langlands.Representation.RealReductive.ParabolicCompactLevi

/-! # Generation of an irreducible Harish-Chandra module by parabolic directions -/

open Langlands.FiniteVectors
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Every real Lie direction is a sum of a parabolic direction and a compact direction. -/
theorem ParabolicPair.exists_lie_eq_parabolic_add_compact (P : ParabolicPair R)
    (Z : R.lieAlgebra) : ∃ U V : R.lieAlgebra,
      (U : 𝔸) ∈ P.parabolicSubalgebra ∧ V ∈ R.realKAlgebra ∧ Z = U + V := by
  let N := R.iwasawaNilpotentSpace P.regularLie
  let C := (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace 0
  have hspan : N ⊔ C ⊔ N.map R.daggerLie = ⊤ :=
    R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top (R.mem_pSpace.mpr P.dagger_regular)
  have hZ : Z ∈ N ⊔ C ⊔ N.map R.daggerLie := hspan.symm ▸ Submodule.mem_top
  obtain ⟨A, hA, _, ⟨Y, hY, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hZ
  have hNp (Y : R.lieAlgebra) (hY : Y ∈ N) : (Y : 𝔸) ∈ P.parabolicSubalgebra :=
    P.nilradical_le_parabolicSubalgebra (P.iwasawaNilpotentSpace_le_nilradical ⟨Y, hY, rfl⟩)
  have hCp (Y : R.lieAlgebra) (hY : Y ∈ C) : (Y : 𝔸) ∈ P.parabolicSubalgebra := by
    have hker : Y ∈ LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie) := by
      rw [LinearMap.mem_ker, ← zero_smul ℝ Y]
      exact Module.End.mem_eigenspace_iff.mp hY
    rw [← P.leviInclusion_range] at hker
    obtain ⟨U, rfl⟩ := hker
    exact P.leviLie_le_parabolicSubalgebra U.property
  have hAp : (A : 𝔸) ∈ P.parabolicSubalgebra := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hA
    exact P.parabolicSubalgebra.add_mem (hNp a ha) (hCp b hb)
  refine ⟨A + Y, R.daggerLie Y - Y, P.parabolicSubalgebra.add_mem hAp (hNp Y hY), ?_, by abel⟩
  rw [R.mem_realKAlgebra]
  change R.dagger (R.dagger Y - (Y : 𝔸)) = -(R.dagger Y - (Y : 𝔸))
  rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]

private theorem GKModule.realK_lie_mem_orbitSpan (X : GKModule.{u, v, w} R)
    (y a : X.Space) (ha : a ∈ orbitSpan X.compactAction y)
    (Z : R.lieAlgebra) (hZ : Z ∈ R.realKAlgebra) :
    X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) a ∈ orbitSpan X.compactAction y := by
  let S := orbitSpan X.compactAction y
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  let γ := R.maximalCompactOneParameter hZ
  have hγ := R.isPairTangent_maximalCompactOneParameter hZ
  have h := X.compatible.2.2.1 γ _ hγ a (ℓ.comp S.mkQ)
  have hzero (t : ℝ) : (ℓ.comp S.mkQ) (X.compactAction (γ t) a) = 0 := by
    have hmem : X.compactAction (γ t) a ∈ S :=
      (orbitSubrepresentation X.compactAction y).apply_mem_toSubmodule (γ t) ha
    change ℓ (S.mkQ (X.compactAction (γ t) a)) = 0
    rw [show S.mkQ (X.compactAction (γ t) a) = 0 from
      (Submodule.Quotient.mk_eq_zero S).mpr hmem, map_zero]
  change (ℓ.comp S.mkQ) (X.lieAction (1 ⊗ₜ[ℝ] Z) a) = 0
  exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hzero))

/-- An irreducible Harish-Chandra module is generated under parabolic
Lie differentiation by the compact orbit of any nonzero vector. -/
def ParabolicOrbitGenerationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (X : GKModule.{u, v, w} R), X.IsIrreducible →
    ∀ y : X.Space, y ≠ 0 →
      ∀ W : Submodule ℂ X.Space, orbitSpan X.compactAction y ≤ W →
        (∀ (Z : R.lieAlgebra) (a : X.Space), (Z : 𝔸) ∈ P.parabolicSubalgebra →
          a ∈ W → X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) a ∈ W) →
        W = ⊤

set_option maxHeartbeats 800000 in
theorem parabolicOrbitGeneration : ParabolicOrbitGenerationStatement.{u, v, w} R := by
  intro P X hX y hy W hW hWp
  let S := orbitSpan X.compactAction y
  let stable (V : Submodule ℂ X.Space) := ∀ (Z : R.lieAlgebra) (a : X.Space),
    (Z : 𝔸) ∈ P.parabolicSubalgebra → a ∈ V → X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) a ∈ V
  let C : Set (Submodule ℂ X.Space) := {V | S ≤ V ∧ stable V}
  let N := sInf C
  have hSN : S ≤ N := le_sInf fun _ hV => hV.1
  have hNW : N ≤ W := sInf_le (show W ∈ C from ⟨hW, hWp⟩)
  have hNp : stable N := by
    intro Z a hZ ha
    exact Submodule.mem_sInf.mpr fun V hV => hV.2 Z a hZ (Submodule.mem_sInf.mp ha V hV)
  let M : Submodule ℂ X.Space := N ⊓ ⨅ Z : R.complexLieAlgebra, N.comap (X.lieAction Z)
  have hSM : S ≤ M := by
    refine le_inf hSN (le_iInf fun Z a ha => ?_)
    change X.lieAction Z a ∈ N
    induction Z using TensorProduct.inductionOn with
    | add U V hU hV => simpa only [map_add, LinearMap.add_apply] using N.add_mem hU hV
    | tmul c Z =>
      obtain ⟨U, V, hU, hV, rfl⟩ := P.exists_lie_eq_parabolic_add_compact Z
      have hcu : X.lieAction (c ⊗ₜ[ℝ] U) a ∈ N := by
        rw [show c ⊗ₜ[ℝ] U = c • ((1 : ℂ) ⊗ₜ[ℝ] U) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        simpa only [map_smul, LinearMap.smul_apply] using N.smul_mem c (hNp U a hU (hSN ha))
      have hcv : X.lieAction (c ⊗ₜ[ℝ] V) a ∈ N := by
        rw [show c ⊗ₜ[ℝ] V = c • ((1 : ℂ) ⊗ₜ[ℝ] V) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        simpa only [map_smul, LinearMap.smul_apply] using
          N.smul_mem c (hSN (X.realK_lie_mem_orbitSpan y a ha V hV))
      simpa only [TensorProduct.tmul_add, map_add, LinearMap.add_apply] using N.add_mem hcu hcv
  have hMp : stable M := by
    intro Z a hZ ha
    have haN : a ∈ N := ha.1
    have haD (Y : R.complexLieAlgebra) : X.lieAction Y a ∈ N := (Submodule.mem_iInf _).mp ha.2 Y
    refine ⟨hNp Z a hZ haN, (Submodule.mem_iInf _).mpr fun Y => ?_⟩
    change X.lieAction Y (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) a) ∈ N
    have he : X.lieAction Y (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) a) =
        X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) (X.lieAction Y a) +
          X.lieAction ⁅Y, (1 : ℂ) ⊗ₜ[ℝ] Z⁆ a := by
      rw [X.lieAction.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
      abel
    rw [he]
    exact N.add_mem (hNp Z _ hZ (haD Y)) (haD _)
  have hNM : N ≤ M := sInf_le (show M ∈ C from ⟨hSM, hMp⟩)
  have hLie (Z : R.complexLieAlgebra) (a : X.Space) (ha : a ∈ N) : X.lieAction Z a ∈ N :=
    (Submodule.mem_iInf _).mp (hNM ha).2 Z
  let Q : Submodule ℂ X.Space := ⨅ k : R.maximalCompact, N.comap (X.compactAction k)
  have hSQ : S ≤ Q := by
    intro a ha
    refine (Submodule.mem_iInf _).mpr fun k => hSN ?_
    exact (orbitSubrepresentation X.compactAction y).apply_mem_toSubmodule k ha
  have hQLie (Z : R.complexLieAlgebra) (a : X.Space) (ha : a ∈ Q) : X.lieAction Z a ∈ Q := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    change X.compactAction k (X.lieAction Z a) ∈ N
    rw [X.compatible.2.2.2]
    exact hLie _ _ ((Submodule.mem_iInf _).mp ha k)
  have hQK (k : R.maximalCompact) (a : X.Space) (ha : a ∈ Q) : X.compactAction k a ∈ Q := by
    refine (Submodule.mem_iInf _).mpr fun k' => ?_
    change X.compactAction k' (X.compactAction k a) ∈ N
    rw [← Module.End.mul_apply, ← map_mul]
    exact (Submodule.mem_iInf _).mp ha (k' * k)
  rcases hX.2 Q hQK hQLie with hQ | hQ
  · exact (hy ((Submodule.mem_bot ℂ).mp (hQ ▸ hSQ (self_mem_orbitSpan X.compactAction y)))).elim
  · apply top_unique
    intro a _
    have ha : a ∈ Q := hQ ▸ Submodule.mem_top
    have haN : a ∈ N := by
      simpa using ((Submodule.mem_iInf _).mp ha 1 : a ∈ N.comap (X.compactAction 1))
    exact hNW haN

end Langlands.RealReductive
