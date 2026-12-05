import Langlands.Covering.KazhdanPatterson.KPAdjacentCoinvariantScalar
import Langlands.Covering.KazhdanPatterson.KPLeviBlockScalarConjugation
import Langlands.Covering.KazhdanPatterson.KPShapeLeviTransport
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Covering.KazhdanPatterson.KPFullLeviShape

/-!
# A coinvariant scalar for a reducible induction from a two-block covered Levi

The covered Levi `M̃_{I₂}` of a cover of `GL_s(F)` whose standard shape has two blocks of the
same size `d` (so `s = 2d`) is the uniform covered Levi with two blocks. Its relative induction to
the whole cover `M̃_{J₂}` (with `J₂` the set of all simple roots) is the adjacent relative
induction of the uniform case with `m = 2` and `k = 0`. This module states the conclusion of
`kpAdjacentInduction_exists_coinvariant_scalar` in this form, at a rank `s` that is only
propositionally equal to `2 * d`, for a representation of `M̃_{I₂}` read through
`kpShapeLeviEquiv` from a representation of the covered Levi of a block shape. The condition that
the representation is not isomorphic to its transposed word is replaced by distinct scalars of the
lifted block scalar powers in its two blocks.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- The set of all simple roots of `GL_{2d}` is the root set of the merge of the two blocks of
the uniform shape. -/
theorem univ_eq_leviRootSubsetEquiv_adjacentMerge_two {d : ℕ} (hd : 0 < d)
    (hk : 0 + 1 < 2) :
    (Finset.univ : Finset (Fin (2 * d - 1))) = BlockShape.leviRootSubsetEquiv (2 * d)
      (BlockShape.adjacentMerge (BlockShape.uniform 2 d hd) 0 hk) := by
  apply (BlockShape.leviRootSubsetEquiv (2 * d)).symm.injective
  change kpRootShape (2 * d) Finset.univ = kpRootShape (2 * d) _
  rw [kpRootShape_leviRootSubsetEquiv]
  exact CuspidalSupport.eq_of_length_eq_one (kpRootShape_univ_length (by omega)) rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

set_option maxHeartbeats 16000000 in
/-- Let `I₂ ⊆ J₂` be root sets of `GL_s`, where `J₂` is the set of all simple roots and the
standard shape `B₂` of `I₂` has two blocks of size `d` with `2 d = s`. Let `Y` be an irreducible
representation of the covered Levi of `B₂` whose pullback to `M̃_{I₂}` is cuspidal and has
reducible relative induction to `M̃_{J₂}`. If the lifted block scalar powers of the two blocks
act on `Y` by distinct scalars, then for one of them, read as an element `z'` of `M̃_{J₂}`, some
nonzero invariant subspace of the relative induction has `Ũ_{I₂} ∩ M̃_{J₂}`-coinvariants on which
`z'` acts by a single scalar. -/
theorem kpPairInduction_exists_coinvariant_scalar
    {s d : ℕ} (hd : 0 < d) (hs : 2 * d = s)
    (σ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    {I₂ J₂ : Finset (Fin (s - 1))} (hI₂J₂ : I₂ ⊆ J₂) (hJ₂ : J₂ = Finset.univ)
    (B₂ : BlockShape s) (hB₂ : kpRootShape s I₂ = B₂)
    (hlen : B₂.length = 2) (hsize : ∀ i, B₂.size i = d)
    (κ : ∀ i : Fin B₂.length, CentralTwoCocycle (GeneralLinear (B₂.size i) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B₂ κ H c) σ
      (MonoidHom.id _) (B₂.leviEmbedding F))
    (Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B₂ σ))
    (hY : letI := D.topology; Y.IsIrreducible)
    (hCus : IsKPStandardCuspidal σ D hn I₂
      (letI := D.topology; SmoothRep.pullback (kpShapeLeviEquiv σ D I₂ hB₂) Y))
    (hred : letI := D.topology;
      ¬ ((kpLeviInduction σ D hn hI₂J₂).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I₂ hB₂) Y)).IsIrreducible)
    (e : ℕ) (hexp : ∀ a : rootsOfUnity n F, a ^ e = 1) (a : Fˣ)
    (zs : Fin B₂.length → ℂ) (hzs : Function.Injective zs)
    (hzY : letI := D.topology; ∀ i (v : Y),
      Y.representation (coveredLeviBlockScalarPower B₂ σ κ H c m e i a) v = zs i • v)
    (i₀ : Fin B₂.length) (z' : kpStandardLevi σ J₂)
    (hz' : (z' : σ.Extension) = coveredLeviBlockScalarPower B₂ σ κ H c m e i₀ a) :
    letI := D.topology
    ∃ V : Subrepresentation ((kpLeviInduction σ D hn hI₂J₂).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I₂ hB₂) Y)).representation, V ≠ ⊥ ∧
      ∃ c' : ℂ, ∀ w : V.toSubmodule,
        V.toRepresentation z' w - c' • w ∈
          Jacquet.Localization.relations V.toRepresentation
            ((kpStandardUnipotent σ D hn I₂).subgroupOf (kpStandardLevi σ J₂)) 1 := by
  subst hs
  have hBu : B₂ = BlockShape.uniform 2 d hd :=
    BlockShape.ext_of_size hlen fun i => (hsize i).trans rfl
  subst hBu
  have hIu : I₂ = BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd) := by
    rw [← hB₂]
    exact ((BlockShape.leviRootSubsetEquiv (2 * d)).apply_symm_apply I₂).symm
  subst hIu
  have hk : 0 + 1 < 2 := by norm_num
  have hJu : J₂ = BlockShape.leviRootSubsetEquiv (2 * d)
      (BlockShape.adjacentMerge (BlockShape.uniform 2 d hd) 0 hk) :=
    hJ₂.trans (univ_eq_leviRootSubsetEquiv_adjacentMerge_two hd hk)
  subst hJu
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let eₛ := kpShapeLeviEquiv σ D _ hB₂
  let Yr := SmoothRep.pullback eₛ Y
  have hYr : Yr.IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff Y.representation (eₛ).toMulEquiv).mpr hY
  -- the scalars separate `Y` from its transposed word
  have hne : IsEmpty (Representation.Equiv Yr.representation
      (kpAdjacentSwappedWord hd σ D 0 hk Yr).representation) := by
    constructor
    intro E
    let sw := BlockShape.adjacentSwap (BlockShape.uniform 2 d hd) 0 hk
    let g := kpUniformPermutationLift hd σ sw
    have hg : ∀ x : σ.Extension, x ∈ leviPreimage (BlockShape.uniform 2 d hd) σ ↔
        g⁻¹ * x * g ∈ leviPreimage (BlockShape.uniform 2 d hd) σ :=
      kpUniformPermutationLift_normalizes hd σ sw
    have hiso : Nonempty (Y ≅ (conjugationFunctor g hg).obj Y) := by
      refine ⟨SmoothRep.mkIso (Representation.Equiv.mk E.toLinearEquiv fun y => ?_)⟩
      apply LinearMap.ext
      intro v
      have hE := Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap
        ((eₛ).symm y) v
      have h1 : Yr.representation ((eₛ).symm y) v = Y.representation y v := by
        change Y.representation (eₛ ((eₛ).symm y)) v = _
        rw [ContinuousMulEquiv.apply_symm_apply]
      have h2 : (kpAdjacentSwappedWord hd σ D 0 hk Yr).representation ((eₛ).symm y) (E v) =
          ((conjugationFunctor g hg).obj Y).representation y (E v) := by
        have h3 := conjugation_pullback_kpShapeLeviEquiv_apply σ D _ hB₂ Y g
          (kpUniformAdjacentSwap_normalizes hd σ 0 hk) hg ((eₛ).symm y) (E v)
        rw [ContinuousMulEquiv.apply_symm_apply] at h3
        exact h3
      change E.toIntertwiningMap (Yr.representation ((eₛ).symm y) v) =
        (kpAdjacentSwappedWord hd σ D 0 hk Yr).representation ((eₛ).symm y)
          (E.toIntertwiningMap v) at hE
      change E (Y.representation y v) = ((conjugationFunctor g hg).obj Y).representation y (E v)
      rw [← h1, ← h2]
      exact hE
    have hmem := mem_leviPreimage_of_blockScalarPower_eigenvalues (BlockShape.uniform 2 d hd) σ κ
      H c m e hexp a Y hY zs hzs hzY g (projection_kpUniformPermutationLift hd σ sw) hg hiso
    have hsw : sw = 1 := (kpUniformPermutationLift_mem_iff hd σ sw).mp hmem
    have h01 : sw ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      rw [hsw]
      rfl
    have h10 : sw ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
    exact Nat.one_ne_zero (congrArg Fin.val (h10.symm.trans h01))
  -- the block scalar power acts on the pulled-back representation by its scalar
  let z : kpStandardLevi σ (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)) :=
    (eₛ).symm (coveredLeviBlockScalarPower (BlockShape.uniform 2 d hd) σ κ H c m e i₀ a)
  have hz : ∀ v, Yr.representation z v = zs i₀ • v := by
    intro v
    change Y.representation (eₛ ((eₛ).symm _)) v = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hzY i₀ v
  have hzz : (z' : σ.Extension) = z := by
    rw [hz', kpShapeLeviEquiv_symm_coe]
  exact kpAdjacentInduction_exists_coinvariant_scalar hd σ D hn hk Yr hYr hCus hne hred z
    (zs i₀) hz z' hzz

end Langlands.KazhdanPatterson
