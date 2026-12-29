import Langlands.Endoscopy.LieTrace.OrdinaryDualPoint
import Langlands.Endoscopy.Cover.PinnedDualGroupTransport

/-! # The Weyl correction between ordinary star actions -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open LocalDuality Data Parameter Generic TransferFactor TransferFactor.Weil.RootCorrespondence
open Langlands.LinearAlgebra.RootDatumTranspose
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

omit [LocallyOfFiniteType S.X.hom] in
private theorem normalizer_action (p : GaloisPinningData F K S)
    {L : MatrixLGroup (K ≃ₐ[F] K)}
    (D : Cover.PinnedDualGroup p.toSplitPinning.rootDatum p.toSplitPinning.base L)
    {n : ComplexGL L.n} (hn : n ∈ L.dual) (f : MulAut (PinnedDualTorus p))
    (hf : ∀ t, n⁻¹ * D.torusEmbedding t * n = D.torusEmbedding (f t)) :
    ∃ w : (pinningDatum p).datum.weylGroup, dualAction (pinningDatum p) w.val = f := by
  have := D.affine
  rw [D.dual_eq] at hn
  obtain ⟨m, hm⟩ := hn
  have hm' : D.matrix m = n := hm
  have hmem : m ∈ normalizerPoints D.pinning.inclusion := by
    refine mem_normalizerPoints_of_matrix D m (fun t => ⟨f.symm t, ?_⟩)
      (fun t => ⟨f t, hm' ▸ hf t⟩)
    have he := hf (f.symm t)
    rw [MulEquiv.apply_symm_apply] at he
    rw [hm', ← he]
    group
  obtain ⟨σ, hσ⟩ := (mem_normalizerPoints _).mp hmem
  obtain ⟨v, hv, hvχ⟩ := AlgebraicFundamentalGroup.IsNormalizingPoint.exists_weylGroup
    D.pinning.isConnectedReductive D.pinning.isSplitTorus D.pinning.isMaximalTorus
    D.pinning.isRootDatum hσ
  obtain ⟨w, hw, hwy⟩ := Cover.exists_mem_weylGroup_coweightEquiv D.datum hv
  have he (χ) : D.datum.weightEquiv (characterAut σ χ) =
      w.coweightMap.toAddMonoidHom (D.datum.weightEquiv χ) := by
    change _ = w.coweightEquiv _
    rw [hwy, LinearEquiv.symm_apply_apply, hvχ, characterAut_apply]
  refine ⟨⟨w, hw⟩, MulEquiv.ext fun t => D.torusEmbedding_injective ?_⟩
  have h := inv_conj_torusEmbedding D hσ _ he t
  rw [hm', hf] at h
  exact h.symm

private theorem star_dual (p : GaloisPinningData F K S) (hp : IsRationalSplitting p)
    (σ : K ≃ₐ[F] K) (t : PinnedDualTorus p) :
    dualAct (MonoidHom.id _) (cocharacterLattice.galoisRepresentation F K p.torus) σ t =
      dualAction (pinningDatum p) (pinningStar p σ).val t := by
  change _ = dualAction (pinningDatum p) (p.starAction σ).val t
  rw [p.starAction_eq_galoisAction σ (hp.1 σ)]
  rfl

variable {C : OrdinaryContext K G S H}

local notation "A" => pinningDatum C.pinS
local notation "B" => pinningDatum C.pinH
local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum
local notation "T" => transpose PH PS C.ell

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The actions of the two splittings on the common dual torus differ by
an element of the ambient Weyl group. -/
theorem HasPinnedDualGroups.exists_weyl_action (h : C.HasPinnedDualGroups) (σ : K ≃ₐ[F] K) :
    ∃ w : (A).datum.weylGroup, ∀ t : PinnedDualTorus C.pinS,
      (dualCongr C.ell).symm (dualAction A (w.val * (pinningStar C.pinS σ).val) t) =
        dualAction B (pinningStar C.pinH σ).val ((dualCongr C.ell).symm t) := by
  obtain ⟨D, s, hs, hj⟩ := h.ambient
  obtain ⟨_, u, hu⟩ := C.dualH
  let a := dualAction A (pinningStar C.pinS σ).val
  let b := dualAction B (pinningStar C.pinH σ).val
  let e := dualCongr C.ell
  let v : ComplexGL C.L.n := u σ
  let n := s σ * v⁻¹
  have hn : n ∈ C.L.dual := by
    have hm := C.L.group.mul_mem (hs.2.1.section_mem σ)
      (C.L.group.inv_mem (C.datum.le (hu.2.1.section_mem σ)))
    change (n, σ * σ⁻¹) ∈ C.L.group at hm
    rw [mul_inv_cancel] at hm
    exact hm
  let f : MulAut (PinnedDualTorus C.pinS) := a.symm.trans (e.symm.trans (b.trans e))
  have hf (t) : n⁻¹ * D.torusEmbedding t * n = D.torusEmbedding (f t) := by
    obtain ⟨t, rfl⟩ := a.surjective t
    have hs' := hs.2.2 σ t
    rw [star_dual C.pinS C.split.1] at hs'
    have hu' := hu.2.2 σ (e.symm t)
    rw [star_dual C.pinH C.split.2.1] at hu'
    have hj' (z) : C.jH (e.symm z) = D.torusEmbedding z := hj.torus z
    change s σ * D.torusEmbedding t * (s σ)⁻¹ = D.torusEmbedding (a t) at hs'
    change v * C.jH (e.symm t) * v⁻¹ = C.jH (b (e.symm t)) at hu'
    change _ = D.torusEmbedding (e (b (e.symm (a.symm (a t)))))
    rw [MulEquiv.symm_apply_apply, ← hj' (e _), MulEquiv.symm_apply_apply, ← hu', hj', ← hs']
    unfold n
    group
  obtain ⟨w, hw⟩ := normalizer_action C.pinS D hn f hf
  refine ⟨w, fun t => ?_⟩
  rw [map_mul, MulAut.mul_apply, hw]
  change e.symm (e (b (e.symm (a.symm (a t))))) = b (e.symm t)
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

/-- Compatibility of two root automorphisms on the full cocharacter lattices. -/
def LiftsStar (C : OrdinaryContext K G S H) (a : (pinningDatum C.pinS).datum.Aut)
    (b : (pinningDatum C.pinH).datum.Aut) : Prop :=
  ∀ y, a.coweightEquiv (C.ell y) = C.ell (b.coweightEquiv y)

namespace LiftsStar

variable {a a' : (pinningDatum C.pinS).datum.Aut} {b b' : (pinningDatum C.pinH).datum.Aut}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem weight (h : C.LiftsStar a b) (χ : (A).X) :
    b.weightEquiv ((T) χ) = (T) (a.weightEquiv χ) := by
  symm
  apply transpose_eq
  intro y
  change (B).datum.toLinearMap (b.weightEquiv ((T) χ)) y =
    (A).datum.toLinearMap (a.weightEquiv χ) (C.ell y)
  rw [RootPairing.Equiv.toLinearMap_weightEquiv, RootPairing.Equiv.toLinearMap_weightEquiv, h y]
  exact pairing_transpose PH PS C.ell χ (b.coweightEquiv y)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem unique (h : C.LiftsStar a b) (h' : C.LiftsStar a' b) : a = a' := by
  refine RootPairing.Equiv.weightHom_injective (PS) (LinearEquiv.ext fun χ => ?_)
  exact (T).injective ((h.weight χ).symm.trans (h'.weight χ))

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem mul (h : C.LiftsStar a b) (h' : C.LiftsStar a' b') : C.LiftsStar (a * a') (b * b') := by
  intro y
  change a'.coweightEquiv (a.coweightEquiv (C.ell y)) = C.ell (b'.coweightEquiv (b.coweightEquiv y))
  rw [h y, h' _]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem fixes {kpt : PinnedDualTorus C.pinS} (hk : C.IsAdjustedPoint kpt)
    (σ : K ≃ₐ[F] K) (h : C.LiftsStar a (pinningStar C.pinH σ).val) :
    dualAction A a kpt = kpt := by
  have he := hk.2 σ
  rw [star_dual C.pinH C.split.2.1] at he
  apply (dualCongr C.ell).symm.injective
  refine MonoidHom.ext fun z => ?_
  change kpt (ofAdd (a.coweightEquiv (C.ell z.toAdd))) = kpt (ofAdd (C.ell z.toAdd))
  rw [h z.toAdd]
  exact DFunLike.congr_fun he z

end LiftsStar

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Every endoscopic star action lifts to a Weyl translate of the ambient one. -/
theorem HasPinnedDualGroups.exists_lift (h : C.HasPinnedDualGroups) (σ : K ≃ₐ[F] K) :
    ∃ w : (A).datum.weylGroup, C.LiftsStar (w.val * (pinningStar C.pinS σ).val)
      (pinningStar C.pinH σ).val := by
  obtain ⟨w, hw⟩ := h.exists_weyl_action σ
  refine ⟨w, fun y => eq_of_forall_units (PS).toLinearMap fun t => ?_⟩
  exact DFunLike.congr_fun (hw t) (ofAdd y)

end Langlands.Endoscopy.LieTrace.OrdinaryContext
