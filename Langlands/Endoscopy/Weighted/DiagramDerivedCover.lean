import Langlands.Endoscopy.Weighted.DiagramLieCoverLattice
import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity

/-! # Integral and rational lattices of the pinned derived covers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard CentralProjection DiagramCentersProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A simply connected derived cover with the torus and root comparison
of the two pinnings. -/
structure DiagramDerivedCover (a m : DiagramPinned F K) where
  π : a.group ⟶ m.group
  e : a.datum.Y →ₗ[ℤ] m.datum.Y
  index : a.datum.I ≃ m.datum.I
  cover : IsDiagramLieCover a.pin m.pin π e index

namespace DiagramDerivedCover

section Rational

variable {X I : Type} [AddCommGroup X] (r : I → X)

private theorem ratSpan (h : ∀ x, ∃ n : ℕ, 0 < n ∧ n • x ∈ Submodule.span ℤ (Set.range r)) :
    Submodule.span ℚ ((ratMap X ∘ r) '' Set.univ) = ⊤ := by
  let S := Submodule.span ℚ ((ratMap X ∘ r) '' Set.univ)
  have hi : Submodule.span ℤ (Set.range r) ≤
      Submodule.comap (ratMap X) (S.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ratMap X (r i) ∈ S
    exact Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩
  apply top_unique
  intro v _
  refine mem_of_one_tmul ℚ S ?_ v
  intro x
  obtain ⟨n, hn, hx⟩ := h x
  have hm : (1 : ℚ) ⊗ₜ[ℤ] (n • x) ∈ S := hi hx
  rw [one_tmul_nsmul] at hm
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [inv_smul_smul₀ hne] using S.smul_mem (n : ℚ)⁻¹ hm

/-- Integral generation by coroots implies rational generation on both sides. -/
theorem of_corootSpan (A : BasedDatum.{0,0,0}) (h : A.datum.corootSpan ℤ = ⊤) :
    DiagramSemisimple A := by
  classical
  constructor
  · apply ratSpan A.datum.root
    intro x
    let P := A.datum
    let := Ngo.finite_weylGroup P
    let := Fintype.ofFinite P.weylGroup
    refine ⟨Nat.card P.weylGroup, Nat.card_pos, ?_⟩
    have hz : P.weylGroupRootRep.norm x = 0 := by
      apply (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
      rw [map_zero, ← LinearMap.ker_eq_top]
      apply top_unique
      rw [← h]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (weyl_fixed_iff P _).mp
        (fun w => P.weylGroupRootRep.self_norm_apply w x) i
    have hs : Nat.card P.weylGroup • x - P.weylGroupRootRep.norm x ∈ P.rootSpan ℤ := by
      rw [Representation.norm, LinearMap.sum_apply, Nat.card_eq_fintype_card, ← Finset.card_univ,
        ← Finset.sum_const, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun w _ => ?_
      change x - w • x ∈ P.rootSpan ℤ
      simpa only [neg_sub] using (P.rootSpan ℤ).neg_mem (weyl_sub_mem P w x)
    rwa [hz, sub_zero] at hs
  · apply ratSpan A.datum.coroot
    intro y
    exact ⟨1, Nat.one_pos, show (1 : ℕ) • y ∈ A.datum.corootSpan ℤ by rw [h]; exact Submodule.mem_top⟩

end Rational

variable {a m : DiagramPinned F K} (p : DiagramDerivedCover a m)

include p

theorem full : a.datum.datum.corootSpan ℤ = ⊤ := by
  obtain ⟨_, _, _, h, _⟩ := p.cover.cover
  have hs := isSimplyConnectedFieldExtension F K a.group h.isSimplyConnectedCover.isSimplyConnected
  let q := a.pin.toSplitPinning
  exact splitSimplyConnectedCorootSpan K _ hs _ q.isSplitTorus _ q.isMaximalTorus _
    q.rootDatum q.isRootDatum q.isReduced

theorem semisimple : DiagramSemisimple a.datum :=
  of_corootSpan a.datum p.full

theorem image : LinearMap.range p.e = corootLattice m.datum := by
  apply le_antisymm _ (DiagramLieCoverLattice.coroot_le_range p.e p.index p.cover.coroots)
  have hr : a.datum.datum.corootSpan ℤ ≤ Submodule.comap p.e (corootLattice m.datum) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change p.e (a.pin.rootDatum.coroot i) ∈ corootLattice m.datum
    exact (p.cover.coroots i).symm ▸
      (show m.pin.rootDatum.coroot (p.index i) ∈ corootLattice m.datum from
        Submodule.subset_span ⟨p.index i, rfl⟩)
  rw [p.full] at hr
  rintro _ ⟨y, rfl⟩
  exact hr (Submodule.mem_top (x := y))

theorem injective : Function.Injective p.e := by
  intro x y he
  have h := (DiagramLieCoverLattice.psi_bijective (K := ℚ) p.e p.index
    p.cover.roots p.cover.coroots p.semisimple.1).injective
  have hm : (ratMap a.datum.Y x, (0 : DiagramCenter ℚ m.datum)) = (ratMap a.datum.Y y, 0) := by
    apply h
    simp only [DiagramLieCoverLattice.psi, LinearMap.coprod_apply]
    change p.e.baseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] x) + _ = p.e.baseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] y) + _
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, he]
  exact Module.Flat.tensorProduct_mk_injective ℤ a.datum.Y ℚ (congrArg Prod.fst hm)

end DiagramDerivedCover

end Langlands.Endoscopy.Weighted
