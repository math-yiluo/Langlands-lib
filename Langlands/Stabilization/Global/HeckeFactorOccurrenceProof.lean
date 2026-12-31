import Langlands.Stabilization.Global.HeckeFactorOccurrence
import Langlands.Analysis.TraceClassFactorizationProof
import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Representation.Unitary.IsotypicPolynomialIdentityPrimaryOccurrenceProof
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Extracting irreducible local subrepresentations from a compact product -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Archimedean Langlands.Analysis

namespace Langlands.Stabilization.Global

universe w i k z d a₁ b₁ c₁ y

section Local

variable {H : Type} [Group H] {V : Type z} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V] (π : H →* (V →L[ℂ] V))

local notation "ρ" => ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π

/-- Minimize the dimension seen by a finite dimensional subspace `L` on which
projections onto closed subrepresentations inside `W` act. -/
private theorem irreducible_of_projections
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (W L : Submodule ℂ V) [FiniteDimensional ℂ L]
    (hWc : IsClosed (W : Set V)) (hWi : ∀ g, ∀ x ∈ W, π g x ∈ W) (hWL : W ⊓ L ≠ ⊥)
    (hp : ∀ (Q : Submodule ℂ V) [Q.HasOrthogonalProjection], Q ≤ W →
      (∀ g, Commute Q.starProjection (π g)) → ∀ x ∈ W ⊓ L, Q.starProjection x ∈ L) :
    ∃ M : Submodule ℂ V, IsIrreducibleSubrepresentation ρ M := by
  let Good (U : Submodule ℂ V) := U ≤ W ∧ IsClosed (U : Set V) ∧
    (∀ g, ∀ x ∈ U, π g x ∈ U) ∧ U ⊓ L ≠ ⊥
  have hex : ∃ n : ℕ, ∃ U, Good U ∧ Module.finrank ℂ (U ⊓ L : Submodule ℂ V) = n :=
    ⟨_, W, ⟨le_rfl, hWc, hWi, hWL⟩, rfl⟩
  obtain ⟨U, ⟨hUW, hUc, hUi, hUL⟩, hd⟩ := Nat.find_spec hex
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUL
  let S := Submodule.span ℂ (Set.range fun g => π g x)
  let M := S.topologicalClosure
  have horbit (g : H) : π g x ∈ M := S.le_topologicalClosure (Submodule.subset_span ⟨g, rfl⟩)
  have hxM : x ∈ M := by simpa using horbit 1
  have hmin (N : Submodule ℂ V) (hc : IsClosed (N : Set V))
      (hi : ∀ g, ∀ y ∈ N, π g y ∈ N) (hy : x ∈ N) : M ≤ N := by
    refine S.topologicalClosure_minimal (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨g, rfl⟩
    exact hi g x hy
  have hMU := hmin U hUc hUi hx.1
  refine ⟨M, S.isClosed_topologicalClosure, (Submodule.ne_bot_iff M).mpr ⟨x, hxM, hx0⟩, ?_, ?_⟩
  · intro g y hy
    have hle : S ≤ M.comap (π g).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change (π g * π a) x ∈ M
      rw [← map_mul]
      exact horbit _
    exact S.topologicalClosure_minimal hle
      (S.isClosed_topologicalClosure.preimage (π g).continuous) hy
  · intro Q hQM hQc hQi
    have hQU := hQM.trans hMU
    have hQW := hQU.trans hUW
    have hn : ∀ g y, ‖ρ g y‖ = ‖y‖ := fun g =>
      (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ g)
    have hcomm (g : H) (y : V) : Q.starProjection (π g y) = π g (Q.starProjection y) :=
      starProjection_map_of_invariant ρ hn Q hQi g y
    by_cases hpx : Q.starProjection x = 0
    · left
      have hker : M ≤ Q.starProjection.ker := by
        apply hmin _ Q.starProjection.isClosed_ker _ hpx
        intro g y hy
        change Q.starProjection y = 0 at hy
        change Q.starProjection (π g y) = 0
        rw [hcomm, hy, map_zero]
      apply le_bot_iff.mp
      intro y hy
      exact (Q.starProjection_eq_self_iff.mpr hy).symm.trans (hker (hQM hy))
    · right
      have hpL := hp Q hQW (fun g => ContinuousLinearMap.ext (hcomm g)) x ⟨hUW hx.1, hx.2⟩
      have hg : Good Q := ⟨hQW, hQc, hQi, (Submodule.ne_bot_iff _).mpr
        ⟨_, ⟨Q.starProjection_apply_mem x, hpL⟩, hpx⟩⟩
      have : FiniteDimensional ℂ (U ⊓ L : Submodule ℂ V) :=
        Submodule.finiteDimensional_of_le inf_le_right
      have he : Q ⊓ L = U ⊓ L := by
        apply Submodule.eq_of_le_of_finrank_le (inf_le_inf hQU le_rfl)
        rw [hd]
        exact Nat.find_min' hex ⟨Q, hg, rfl⟩
      exact le_antisymm hQM (hmin Q hQc hQi (show x ∈ Q ⊓ L from he.symm ▸ hx).1)

omit [CompleteSpace V] in
private theorem invariant_eigenspace {C T : V →L[ℂ] V} (h : Commute C T) (t : ℂ) :
    ∀ x ∈ Module.End.eigenspace C.toLinearMap t,
      T x ∈ Module.End.eigenspace C.toLinearMap t := by
  intro x hx
  have he : C x = t • x := Module.End.mem_eigenspace_iff.mp hx
  have hc : C (T x) = T (C x) := congrArg (fun f : V →L[ℂ] V => f x) h.eq
  apply Module.End.mem_eigenspace_iff.mpr
  change C (T x) = t • T x
  rw [hc, he, map_smul]

private theorem compactProduct_irreducible
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) (h : CompactProduct π) :
    ∃ M : Submodule ℂ V, IsIrreducibleSubrepresentation ρ M := by
  obtain ⟨A, B, hA, hB, hc, hne⟩ := h
  let D := star B * B
  let F := star A * A
  let C := star (A * B) * (A * B)
  have hstar (T : V →L[ℂ] V) (hT : ∀ g, Commute T (π g)) : ∀ g, Commute (star T) (π g) :=
    Langlands.IsotypicOccurrence.star_mem_commutant hπ (c := T) hT
  have hD (g : H) : Commute D (π g) := (hstar B hB g).mul_left (hB g)
  have hF (T : V →L[ℂ] V) (hT : ∀ g, Commute T (π g)) : Commute F T := by
    refine Commute.mul_left ?_ (hA T hT)
    have he := congrArg star (hA _ (hstar T hT)).eq
    rw [star_mul, star_mul, star_star] at he
    exact he.symm
  have hC : C = F * D := by
    dsimp only [C, D, F]
    rw [star_mul, ← mul_assoc, mul_assoc (star B), ← (hF _ (hstar B hB)).eq, mul_assoc]
  have hCD : Commute C D := hC.symm ▸ (hF D hD).mul_left (Commute.refl D)
  have hCc : IsCompactOperator C := hc.clm_comp (star (A * B))
  have hCs : C.IsSymmetric := (IsSelfAdjoint.star_mul_self (A * B)).isSymmetric
  obtain ⟨t, ht, ht0⟩ : ∃ t : ℂ, Module.End.HasEigenvalue C.toLinearMap t ∧ t ≠ 0 := by
    by_contra! hzero
    have he : C = 0 := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hCc hCs).mp hzero
    exact hne (star_mul_self_eq_zero.mp he)
  let L := Module.End.eigenspace C.toLinearMap t
  let : FiniteDimensional ℂ L := ContinuousLinearMap.finite_dimensional_eigenspace hCc t ht0
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr ht
  let DL : Module.End ℂ L := D.toLinearMap.restrict (invariant_eigenspace hCD t)
  obtain ⟨s, hs⟩ := DL.exists_eigenvalue
  obtain ⟨v, hv⟩ := hs.exists_hasEigenvector
  let W := Module.End.eigenspace D.toLinearMap s
  have hvW : v.val ∈ W := Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul)
  have hWL : W ⊓ L ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨_, ⟨hvW, v.property⟩, fun he => hv.2 (Subtype.ext he)⟩
  have hWc : IsClosed (W : Set V) := by
    rw [show W = (D - s • ContinuousLinearMap.id ℂ V).ker by
      unfold W
      rw [Module.End.eigenspace_def]
      rfl]
    exact ContinuousLinearMap.isClosed_ker _
  refine irreducible_of_projections π hπ W L hWc (fun g => invariant_eigenspace (hD g) _) hWL ?_
  intro Q _ hQW hQ x hx
  have hCW (y : V) (hy : y ∈ W) : C y = s • F y := by
    have hD' : D y = s • y := Module.End.mem_eigenspace_iff.mp hy
    rw [hC]
    change F (D y) = _
    rw [hD', map_smul]
  have he : C x = t • x := Module.End.mem_eigenspace_iff.mp hx.2
  have hcomm : F (Q.starProjection x) = Q.starProjection (F x) :=
    congrArg (fun T : V →L[ℂ] V => T x) (hF _ hQ).eq
  apply Module.End.mem_eigenspace_iff.mpr
  change C (Q.starProjection x) = t • Q.starProjection x
  rw [hCW _ (hQW (Q.starProjection_apply_mem x)), hcomm, ← map_smul, ← hCW x hx.1, he, map_smul]

end Local

private theorem occurs_of_exhausts {X : LocalFamily.{d,a₁}}
    (P : LocalFamily.Expansion.{d,a₁,b₁,c₁} X) (e : X.E) (he : P.Exhausts.{z,d,a₁,b₁,c₁} e)
    {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : X.H e →* (V →L[ℂ] V)) (hc : IsContinuousRepresentation π)
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) (h : CompactProduct π) :
    ∃ (j : P.I) (hj : P.coord j = e), (P.rep j).PreservesInner ∧
      ∃ T : (P.rep j).V →L[ℂ] V, T ≠ 0 ∧ ∀ g x, T ((P.rep j).π g x) =
        π (cast (congrArg X.H hj) g) (T x) := by
  obtain ⟨M, hM⟩ := compactProduct_irreducible π hπ h
  have hMc : IsClosed (M : Set V) := hM.1
  have hi : ∀ g (x : M), π g x ∈ M := fun g x => hM.2.2.1 g x x.2
  let σ := invariantSubmoduleRepresentation π M hi
  have hir : IsTopologicallyIrreducible σ :=
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hM.2.1,
      eq_bot_or_eq_top_of_isIrreducibleSubrepresentation _ hM σ (fun _ _ => rfl)⟩
  have hσ := inner_invariantSubmoduleRepresentation π M hi hπ
  obtain ⟨j, hj, I, hI⟩ := he M σ (isContinuousRepresentation_invariantSubmodule π M hi hc) hσ hir
  refine ⟨j, hj, ?_, M.subtypeL.comp I.toContinuousLinearEquiv.toContinuousLinearMap, ?_, ?_⟩
  · intro g x y
    rw [← I.inner_map_map ((P.rep j).π g x), hI, hI, hσ, I.inner_map_map]
  · intro hzero
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM.2.1
    apply hx0
    have h' := DFunLike.congr_fun hzero (I.symm ⟨x, hx⟩)
    change (I (I.symm ⟨x, hx⟩) : V) = 0 at h'
    rwa [I.apply_symm_apply] at h'
  · exact fun g x => congrArg Subtype.val (hI g x)

open Langlands.Analysis.OperatorIdeals

set_option maxHeartbeats 800000 in
theorem heckeFactorOccurrence : HeckeFactorOccurrenceStatement.{w,i,k,z,d,a₁,b₁,c₁,y} := by
  refine ⟨fun π => compactProduct_irreducible π, ?_⟩
  intro F _ _ G _ W _ _ L a D X E K C hc hπ he hd l v
  let R := E.rep l.val
  let π := R.π.comp (K.atEmbedding C l v)
  have hcont : Continuous (K.atEmbedding C l v) :=
    (continuous_ofPlace F _ v.val).comp (hc.backward (K.fixedDatum l) v)
  have hπc : IsContinuousRepresentation π :=
    R.continuous.comp ((hcont.comp continuous_fst).prodMk continuous_snd)
  apply occurs_of_exhausts (K.P v) (K.loc v (K.fixedDatum l)) (he _ _) π hπc
    (fun g => hπ l (K.atEmbedding C l v g))
  obtain ⟨f, hf, A, B, hA, hB, hab⟩ := hd l v
  refine ⟨A, B, hA, hB, ?_, hab ▸ hf⟩
  rw [← hab]
  obtain ⟨T, U, hT, _, hTU⟩ := traceClassFactorization R.V (R.act f) (R.traceClass f)
  rw [hTU]
  exact (hilbertSchmidtCompact R.V R.V T hT).comp_clm U

end Langlands.Stabilization.Global
