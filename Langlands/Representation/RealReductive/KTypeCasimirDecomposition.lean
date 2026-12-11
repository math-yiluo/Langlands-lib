import Langlands.Representation.RealReductive.KTypeDifferential
import Langlands.Representation.Compact.InvariantComplement
import Langlands.Representation.Archimedean.HermitianCentreDecomposition
import Langlands.Representation.RealReductive.Induction

/-!
# Eigenspace decomposition of a `K`-type under `Ω_𝔨 − Z`

Let `σ_K` be a finite-dimensional representation of `K = R.maximalCompact` on `E` with
continuous matrix coefficients and differential `σ` (`R.IsKTypeDifferential σK σ`), `Hg` a
Hermitian grading of the pair `R.harishChandraPair` and `∑ᵢ aᵢ ⊗ bᵢ` an `Ad(K)`-invariant tensor.
The element `Ω_𝔨 − Z = Hg.casimirKPart a b` of `U(𝔨_ℂ)` acts on `E` by the operator
`T = σ(Ω_𝔨 − Z)`. This module proves that `T` commutes with `σ_K`, so that its eigenspaces are
`K`-stable, and that `E` is the direct sum of these eigenspaces (`isInternal_eigenspace_lift_casimirKPart`):
`T` preserves every `K`-stable subspace, and a `K`-stable complement of the sum of the
eigenspaces would contain an eigenvector.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} {E : Type w} [AddCommGroup E] [Module ℂ E]
  {σK : Representation ℂ R.maximalCompact E}
  {σ : R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E}
  {ι : Type*} [Fintype ι] {a b : ι → R.complexLieAlgebra}

/-- `σ(Ω_𝔨 − Z)` commutes with `σ_K` when the tensor `∑ᵢ aᵢ ⊗ bᵢ` is `Ad(K)`-invariant. -/
theorem IsKTypeDifferential.map_lift_casimirKPart (hσ : R.IsKTypeDifferential σK σ)
    (Hg : HermitianGrading R.harishChandraPair)
    (hK : ∀ k : R.maximalCompact, ∑ i, R.harishChandraPair.ad k (a i) ⊗ₜ[ℂ]
      R.harishChandraPair.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i)
    (k : R.maximalCompact) (e : E) :
    σK k (UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b) e) =
      UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b) (σK k e) := by
  rw [lift_intertwine σ (σK k) (R.harishChandraPair.envelopingAdK k)
    (R.harishChandraPair.kAdLieHom k)
    (fun X => HarishChandraPair.envelopingAdK_ι R.harishChandraPair k X)
    (hσ.map_apply_conj k), Hg.envelopingAdK_casimirKPart hK k]

/-- The eigenspaces of `σ(Ω_𝔨 − Z)` are `K`-stable. -/
theorem IsKTypeDifferential.mem_eigenspace_lift_casimirKPart (hσ : R.IsKTypeDifferential σK σ)
    (Hg : HermitianGrading R.harishChandraPair)
    (hK : ∀ k : R.maximalCompact, ∑ i, R.harishChandraPair.ad k (a i) ⊗ₜ[ℂ]
      R.harishChandraPair.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i)
    (c : ℂ) (k : R.maximalCompact) {e : E}
    (he : e ∈ (UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b)).eigenspace c) :
    σK k e ∈ (UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b)).eigenspace c := by
  rw [Module.End.mem_eigenspace_iff] at he ⊢
  rw [← hσ.map_lift_casimirKPart Hg hK, he, map_smul]

/-- **`E` is the direct sum of the eigenspaces of `σ(Ω_𝔨 − Z)`.** -/
theorem IsKTypeDifferential.iSup_eigenspace_lift_casimirKPart [FiniteDimensional ℂ E]
    (hσ : R.IsKTypeDifferential σK σ) (Hg : HermitianGrading R.harishChandraPair)
    (hK : ∀ k : R.maximalCompact, ∑ i, R.harishChandraPair.ad k (a i) ⊗ₜ[ℂ]
      R.harishChandraPair.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i) :
    ⨆ c, (UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b)).eigenspace c = ⊤ := by
  set T := UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b) with hT
  set S := ⨆ c, T.eigenspace c with hS
  have : CompactSpace R.maximalCompact := R.compactSpace_maximalCompact
  have hSK : ∀ k, ∀ e ∈ S, σK k e ∈ S := by
    intro k e he
    have hle : S.map (σK k) ≤ S := by
      rw [hS, Submodule.map_iSup]
      refine iSup_mono fun c => ?_
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact hσ.mem_eigenspace_lift_casimirKPart Hg hK c k hx
    exact hle ⟨e, he, rfl⟩
  obtain ⟨C, hCK, hcompl⟩ := CompactUnitary.exists_isCompl_invariant σK hσ.1 S hSK
  have hTC : ∀ e ∈ C, T e ∈ C := fun e he =>
    lift_apply_mem σ C (fun X _ hx => hσ.apply_mem hCK X hx) _ he
  have hC : C = ⊥ := by
    by_contra hne
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hTC)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hvT : T v = c • (v : E) := by
      have h := Module.End.mem_eigenspace_iff.mp hv.1
      have h' := congrArg Subtype.val h
      rwa [LinearMap.coe_restrict_apply, Submodule.coe_smul] at h'
    have hvS : (v : E) ∈ S :=
      (le_iSup (fun c => T.eigenspace c) c) (Module.End.mem_eigenspace_iff.mpr hvT)
    have hv0 : (v : E) = 0 :=
      (Submodule.disjoint_def.mp hcompl.disjoint) _ hvS v.2
    exact hv.2 (Subtype.ext hv0)
  have h := hcompl.sup_eq_top
  rwa [hC, sup_bot_eq] at h

/-- The eigenspaces of `σ(Ω_𝔨 − Z)` form an internal direct sum decomposition of `E`. -/
theorem IsKTypeDifferential.isInternal_eigenspace_lift_casimirKPart [FiniteDimensional ℂ E]
    (hσ : R.IsKTypeDifferential σK σ) (Hg : HermitianGrading R.harishChandraPair)
    (hK : ∀ k : R.maximalCompact, ∑ i, R.harishChandraPair.ad k (a i) ⊗ₜ[ℂ]
      R.harishChandraPair.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i) :
    DirectSum.IsInternal fun c =>
      (UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b)).eigenspace c :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨Module.End.eigenspaces_iSupIndep _, hσ.iSup_eigenspace_lift_casimirKPart Hg hK⟩

/-- On the eigenspace `E_c`, the restricted differential sends `Ω_𝔨 − Z` to `c`. -/
theorem lift_restrictLieHom_casimirKPart (Hg : HermitianGrading R.harishChandraPair) (c : ℂ)
    (hU : ∀ X, ∀ e ∈ (UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b)).eigenspace c,
      σ X e ∈ (UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b)).eigenspace c) :
    UniversalEnvelopingAlgebra.lift ℂ (restrictLieHom σ _ hU) (Hg.casimirKPart a b) =
      c • (1 : Module.End ℂ _) := by
  ext e
  rw [coe_lift_restrictLieHom_apply, LinearMap.smul_apply, Module.End.one_apply,
    Submodule.coe_smul, ← Module.End.mem_eigenspace_iff]
  exact e.2

end RealReductiveGroup

end Langlands.RealReductive
