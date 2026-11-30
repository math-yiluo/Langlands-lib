import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetTensorScalars
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetEdgeData
import Langlands.AllFieldBZ.Representation.CuspidalSupport.AssociatedProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.InducedJacquetCount
import Langlands.AllFieldBZ.Representation.CuspidalSupport.InducedJacquetEvaluation
import Langlands.AllFieldBZ.Representation.Parabolic.NormalizedJacquetExactnessProof

/-! The full equal-block Jacquet module of an embedded ordered segment. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

namespace Langlands.AllFieldBZ.Classification.SegmentFullJacquet

open Langlands.GeneralLinear Langlands.Geometric Langlands.CuspidalSupport CategoryTheory
open Langlands.SegmentFullJacquet (adjacentSwap exists_descent_of_ne_one)
open Langlands.AllFieldBZ.Classification.SegmentEdge (EdgeQuotientData)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

section Jacquet

variable {n : ℕ} (B : BlockShape n) {V W X : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- The normalized Jacquet map of an injective intertwiner out of a smooth
target is injective. -/
private theorem normalizedJacquetMap_injective
    {ρ : Representation ℂ (GeneralLinear n F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear n F.Carrier) W}
    (i : ρ.IntertwiningMap σ)
    (hσ : letI := T.topology
      IsSmooth σ) (hi : Function.Injective i) :
    Function.Injective (T.normalizedJacquetMap B i) := by
  let Q := LinearMap.range i.toLinearMap
  have hQ : ∀ g, Q ≤ Q.comap (σ g) := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨ρ g x, LinearMap.congr_fun (i.isIntertwining' g) x⟩
  let q : σ.IntertwiningMap (σ.quotient Q hQ) :=
    ⟨Q.mkQ, fun g => (Submodule.mapQ_mkQ Q Q (σ g) (h := hQ g)).symm⟩
  exact (T.normalizedJacquetMap_exact B i q hσ hi (Submodule.mkQ_surjective Q)
    (Submodule.ker_mkQ Q).symm).1

/-- The normalized Jacquet map of a surjective intertwiner out of a smooth
source is surjective. -/
private theorem normalizedJacquetMap_surjective
    {σ : Representation ℂ (GeneralLinear n F.Carrier) W}
    {τ : Representation ℂ (GeneralLinear n F.Carrier) X}
    (q : σ.IntertwiningMap τ)
    (hσ : letI := T.topology
      IsSmooth σ) (hq : Function.Surjective q) :
    Function.Surjective (T.normalizedJacquetMap B q) := by
  let i := CentralEigenspaceSplitting.subrepInclusion q.ker
  exact (T.normalizedJacquetMap_exact B i q hσ Subtype.val_injective hq
    (Submodule.range_subtype _)).2.2

/-- The normalized Jacquet map of the zero intertwiner is zero. -/
private theorem normalizedJacquetMap_zero
    {σ : Representation ℂ (GeneralLinear n F.Carrier) W}
    {τ : Representation ℂ (GeneralLinear n F.Carrier) X} :
    T.normalizedJacquetMap B (0 : σ.IntertwiningMap τ) = 0 := by
  apply Representation.IntertwiningMap.ext
  rw [T.normalizedJacquetMap_toLinearMap_eq_coinvariantsMap]
  apply Representation.Coinvariants.hom_ext
  ext x
  rfl

end Jacquet

set_option maxHeartbeats 6500000 in
theorem subrepresentation_jacquet_equiv
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : letI := T.topology
      SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r))
    (p : Equiv.Perm (Fin m))
    (hedge : EdgeQuotientData T hr (twistedFactors T A p))
    (π : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m * r) F.Carrier))
    (hπ : letI := T.topology
      Langlands.Classification.IsIrreducibleSubrepresentation
        ((T.normalizedProductInductionFunctor (BlockShape.uniform m r hr)).obj (twistedFactors T A p)).representation π.representation) :
    letI := T.topology
    Nonempty (((T.normalizedJacquetFunctor (BlockShape.uniform m r hr)).obj π).representation.Equiv
      (FiniteTensor.externalSmoothObject (twistedFactors T A p)).representation) := by
  let := T.topology
  let B := BlockShape.uniform m r hr
  let σ := FiniteTensor.externalSmoothObject (twistedFactors T A p)
  let P := (T.normalizedProductInductionFunctor B).obj (twistedFactors T A p)
  obtain ⟨ω, hω⟩ := exists_hasScalarCharacter T A
  have hσ := tensor_irreducible_cuspidal T hm hr A p
  obtain ⟨-, N, eJ, s, hsEq⟩ := (AllFieldBZ.CuspidalSupport.associatedJacquetFiltration.{uF,uV}
    F T (m * r)) B B σ hσ.2.2 (LevisAssociated.refl B)
  let bpe := blockPermEquiv F m r hr
  let c : Fin N → ℂ := fun i =>
    segmentScalar T ω r m (blockPerm F (eJ i) * p.symm : Equiv.Perm (Fin m))
  have hc : Function.Injective c := fun i j h =>
    eJ.injective (blockPerm_injective F (mul_right_cancel (segmentScalar_injective T ω hr m h)))
  have hs : s.HasSimpleFactors := fun i =>
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv (hsEq i).some).mpr
      (AllFieldBZ.CuspidalSupport.JacquetLength.isIrreducible_transport _ _ hσ.1)
  have hgr i v : (s.gradedRepresentation i).ρ (separatingScalar F T m r hr) v = c i • v :=
    CentralEigenspaceSplitting.apply_eq_smul_of_equiv (hsEq i).some _ _
      (transported_tensor_scalar T hr A ω hω p (eJ i)) v
  obtain ⟨hπirr, j, hj⟩ := hπ
  have hj0 : j ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := CentralEigenspaceSplitting.exists_ne_zero_of_isIrreducible hπirr
    apply hv
    apply hj
    rw [map_zero, h0]
    rfl
  obtain ⟨f, hf⟩ := AllFieldBZ.CuspidalSupport.exists_ne_zero_normalizedJacquet_hom.{uF,max uF uV,uV}
    T B (X := π.representation) (σ := σ.representation) j hj0
  let ι := T.normalizedJacquetMap (BlockShape.uniform m r hr) j
  have hι : Function.Injective ι :=
    normalizedJacquetMap_injective T _ j P.isSmooth hj
  let i0 : Fin N := eJ.symm (bpe.symm 1)
  have hci0 : c i0 = segmentScalar T ω r m p.symm := by
    simp only [c, i0, Equiv.apply_symm_apply, bpe, blockPerm_blockPermEquiv_symm, one_mul]
  have hσ₀ : ∀ u, σ.representation (separatingScalar F T m r hr) u = c i0 • u := by
    rw [hci0]
    exact tensor_scalar T hr A ω hω p
  refine Nonempty.elim (CentralEigenspaceSplitting.nonempty_equiv_graded_of_sub s
    (separatingScalar F T m r hr) (separatingScalar_comm F T m r hr) c hc hgr hs ι hι f hf i0 hσ₀ ?_)
    (fun φ => ?_)
  swap
  · obtain ⟨ψ⟩ := hsEq i0
    obtain ⟨χ⟩ := nonempty_transport_equiv_permuted F T hr (twistedFactors T A p) (eJ i0)
    have h1 : blockPerm F (eJ i0) = 1 := by
      simp only [i0, Equiv.apply_symm_apply, bpe, blockPerm_blockPermEquiv_symm]
    have hfam :
        (fun i => twistedFactors T A p ((blockPerm F (eJ i0)).symm i)) = twistedFactors T A p := by
      funext i
      rw [h1]
      rfl
    let E := SmoothRep.equivOfIso (eqToIso (congrArg FiniteTensor.externalSmoothObject hfam))
    exact ⟨((φ.trans ψ).trans χ).trans E⟩
  intro i hi
  have hg1 : blockPerm F (eJ i) ≠ 1 := by
    intro h1
    apply hi
    change i = eJ.symm (bpe.symm 1)
    rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply]
    exact h1
  obtain ⟨k, hk, hdesc⟩ := exists_descent_of_ne_one hg1
  obtain ⟨Y, N', e', t, ht, q, hq⟩ := hedge k hk
  let sw : Equiv.Perm (Fin m) := adjacentSwap k hk
  have hsw : sw * sw = 1 := Equiv.swap_mul_self _ _
  let e'' : Fin N' → Fin N := fun jj => eJ.symm (bpe.symm (blockPerm F (e' jj).val * sw))
  refine ⟨_, N', t, e'', fun jj => ?_, ?_, fun jj v => ?_, ?_, ?_, ?_⟩
  · exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv (ht jj).some).mpr
      (AllFieldBZ.CuspidalSupport.JacquetLength.isIrreducible_transport _ _
        (tensor_irreducible_cuspidal T hm hr A (p * sw)).1)
  · intro a b hab
    apply e'.injective
    apply Subtype.ext
    exact blockPerm_injective F (mul_right_cancel (bpe.symm.injective (eJ.symm.injective hab)))
  · have hcj : c (e'' jj) =
        segmentScalar T ω r m (blockPerm F (e' jj).val * (p * sw).symm : Equiv.Perm (Fin m)) := by
      simp only [c, e'', Equiv.apply_symm_apply, bpe, blockPerm_blockPermEquiv_symm]
      congr 1
    rw [hcj]
    exact CentralEigenspaceSplitting.apply_eq_smul_of_equiv (ht jj).some _ _
      (transported_tensor_scalar T hr A ω hω (p * sw) (e' jj).val) v
  · have hv : IsMinimalRepresentative ((BlockShape.uniform m r hr).adjacentMerge k hk)
        (BlockShape.uniform m r hr) (bpe.symm (blockPerm F (eJ i) * sw)).val.val := by
      rw [isMinimalRepresentative_adjacentMerge_iff F k hk]
      simp only [bpe, blockPerm_blockPermEquiv_symm, Equiv.Perm.mul_apply, sw, adjacentSwap,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hdesc
    refine ⟨e'.symm ⟨bpe.symm (blockPerm F (eJ i) * sw), hv⟩, ?_⟩
    simp only [e'', Equiv.apply_symm_apply, bpe, blockPerm_blockPermEquiv_symm]
    rw [mul_assoc, hsw, mul_one, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    rfl
  · rintro ⟨jj, hjj⟩
    have h1 : blockPerm F (e' jj).val * sw = 1 := bpe.symm.injective (eJ.symm.injective hjj)
    have h2 : blockPerm F (e' jj).val = sw := by
      have := congrArg (· * sw) h1
      simpa [mul_assoc, hsw] using this
    have hmin := (isMinimalRepresentative_adjacentMerge_iff F k hk (e' jj).val).mp (e' jj).property
    rw [h2] at hmin
    simp only [sw, adjacentSwap, Equiv.swap_apply_left, Equiv.swap_apply_right] at hmin
    exact absurd hmin (by simp [Fin.lt_def])
  · refine ⟨T.normalizedJacquetMap _ q,
      normalizedJacquetMap_surjective T _ q P.isSmooth hq, ?_⟩
    have hcomp : (T.normalizedJacquetMap _ q).comp ι = T.normalizedJacquetMap _ (q.comp j) :=
      (BlockShape.normalizedJacquetOfMap_comp _ _ j q).symm
    have := hπirr
    rcases Representation.IsIrreducible.injective_or_eq_zero (q.comp j) with hinj | hzero
    · left
      have hJ := normalizedJacquetMap_injective T (BlockShape.uniform m r hr) _
        ((T.normalizedProductInductionFunctor _).obj Y).isSmooth hinj
      exact fun a b hab => hJ ((DFunLike.congr_fun hcomp a).symm.trans
        (hab.trans (DFunLike.congr_fun hcomp b)))
    · right
      exact hcomp.trans ((congrArg (T.normalizedJacquetMap _) hzero).trans
        (normalizedJacquetMap_zero T _))

end Langlands.AllFieldBZ.Classification.SegmentFullJacquet
