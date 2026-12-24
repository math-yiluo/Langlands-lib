import Langlands.Endoscopy.Weighted.FacetSplitWordData
import Langlands.GroupScheme.Reductive.SplitExistence
import Langlands.GroupScheme.Rational.NormalizedRootExistenceProof

/-! # The split word model

The pinned root datum of a split pinning over any field, with Levi coordinates for
a set `W` of roots, is realized by a split pinning of a connected reductive group
over any field `k`. Over `k`, normalized simple-root parametrizations give simple
lifts; their words applied to the simple root vectors are root vectors for the
roots of `W`, and these vectors with the torus tangent space give a split chart
over `k` that is rational. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj Langlands.Endoscopy.Weighted.GeometricLie

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

namespace SplitWordModel

universe i x y r v

variable {D : BasedDatum.{i,x,y}} {W : Set D.I}

/-! ### A split group over `k` with the given root datum -/

/-- The pinned root datum of a split pinning over any field, with Levi
coordinates and simple roots matched with the base of a system of words, is
realized by a split pinning of a connected reductive group over any field `k`. -/
theorem exists_splitPinning (k : Type r) [Field k] {K₀ : Type v} [Field K₀]
    {H : GroupScheme (Spec (CommRingCat.of K₀))} [IsAffineHom H.X.hom] {pM : SplitPinning H}
    (L : LeviCoordinates pM D W) (w : Facet.Words W) (b₀ : w.base ≃ pM.base.support)
    (hidx₀ : ∀ j, L.index (b₀ j).val = j.val) :
    ∃ (G : GroupScheme (Spec (CommRingCat.of k))) (_ : IsAffineHom G.X.hom)
      (q : SplitPinning G) (L' : LeviCoordinates q D W) (b : w.base ≃ q.base.support),
      ∀ j, L'.index (b j).val = j.val := by
  classical
  have := pM.isReduced
  let eJ : pM.rootIndex ≃ ULift.{r} (Fin (Nat.card pM.rootIndex)) :=
    (Finite.equivFin _).trans Equiv.ulift.symm
  let fX : characterLattice pM.torus ≃ₗ[ℤ] LocalModel.CopyX.{r} D :=
    L.weight.symm.trans (LocalModel.weightCopy D)
  let gY : cocharacterLattice pM.torus ≃ₗ[ℤ] Module.Dual ℤ (LocalModel.CopyX.{r} D) :=
    pM.rootDatum.flip.toPerfPair.trans fX.symm.dualMap
  have hred := LocalModel.isReduced_map pM.rootDatum eJ fX gY
  obtain ⟨G, hG, T, i, hT, hi, Q, hQ, ⟨E⟩⟩ :=
    splitReductiveExistence k _ _ _ (pM.rootDatum.map eJ fX gY) hred
  let := hG.isAffineHom
  let E₀ := E.comp (LocalModel.mapEquiv pM.rootDatum eJ fX gY)
  have : Q.IsReduced := isReduced_of_equiv E₀
  let q : SplitPinning G :=
    { isConnectedReductive := hG
      torus := T
      inclusion := i
      isSplitTorus := hT
      isMaximalTorus := hi
      rootIndex := ULift.{r} (Fin (Nat.card pM.rootIndex))
      rootDatum := Q
      isRootDatum := hQ
      isReduced := inferInstance
      base := pM.base.map E₀
      pinning := RootPinning.ofSplitMaximalTorus hG hT i hi Q hQ (pM.base.map E₀) }
  refine ⟨G, inferInstance, q, transportLevi (p₂ := q) L E₀,
    b₀.trans (pM.base.supportMapEquiv E₀), fun j => ?_⟩
  change L.index (E₀.indexEquiv.symm (E₀.indexEquiv (b₀ j).val)) = j.val
  rw [Equiv.symm_apply_apply]
  exact hidx₀ j

/-! ### The split chart of a split pinning -/

section Model

variable {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k

attribute [local instance] Facet.splitAffineBaseChange Facet.splitRootsFinite

/-- A split pinning over `k` with Levi coordinates for the roots `W`, whose simple
roots are matched with the base of a system of words producing the roots of `W`
as reflection words, gives a rational split chart over `k` whose root vectors are
the word vectors. -/
theorem exists_splitChart {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (q : SplitPinning G) (L : LeviCoordinates q D W) (w : Facet.Words W)
    (b₀ : w.base ≃ q.base.support) (hidx₀ : ∀ j, L.index (b₀ j).val = j.val)
    (hw : ∀ a : W, D.datum.root a.val = Facet.InitialExpansion.reflectionWord
      ((w.word a).map fun j => j.val.val) (D.datum.root (w.start a).val.val)) :
    ∃ M : Facet.SplitChart W k, M.FromWords w ∧ M.Rational := by
  classical
  have hG := q.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let p := galoisPinning q kbar
  let ps := p.toSplitPinning
  let := ps.isSplitTorus.isAffineHom
  let L' : LeviCoordinates ps D W := transportLevi L (q.baseChangeRootDatumEquiv (F := kbar))
  let b : w.base ≃ ps.base.support := b₀.trans (q.baseChangeSimpleEquiv (F := kbar))
  have hidx (j : w.base) : L'.index (b j).val = j.val := hidx₀ j
  let r₀ := KostantRootMaps.ofNormalized
    fun a => Classical.choice (q.nonempty_normalizedRootParametrization a)
  let m : KostantRootMaps ps (fun _ => 1) := r₀.fieldBaseChange (F := kbar)
  let raw : W → Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj G)
      kbar) := fun a => adjoint _ kbar ((w.word a).map fun j => m.simpleLift (b j)).prod
    (ps.pinning.rootVector (b (w.start a)))
  have hweight (a : W) : L'.weight (D.datum.root a) =
      ((w.word a).map fun j => ps.rootDatum.reflection (b j).val).prod
        (ps.rootDatum.root (b (w.start a)).val) := by
    have hl : ((w.word a).map fun j => ((b j).val : ps.rootIndex)).map
        (fun j => (L'.index j : D.I)) = (w.word a).map fun j => j.val.val := by
      rw [List.map_map]
      exact List.map_congr_left fun j _ => congrArg Subtype.val (hidx j)
    have hs : L'.weight (D.datum.root (w.start a).val.val) =
        ps.rootDatum.root (b (w.start a)).val := by
      rw [← L'.root, hidx]
    rw [hw a, ← hl, Facet.InitialExpansion.weight_reflectionWord, hs, List.map_map]
    rfl
  have hmem (a : W) : raw a ∈ weightSpace ps.inclusion (L'.weight (D.datum.root a)) := by
    rw [hweight a]
    exact KostantRootMaps.simpleWord_mem_weightSpace m b (w.word a)
      (ps.pinning.rootVector_mem (b (w.start a)))
  have hne (a : W) : raw a ≠ 0 := by
    intro h
    dsimp only [raw] at h
    apply ps.pinning.rootVector_ne_zero (b (w.start a))
    have h' := congrArg (adjoint _ kbar
      (((w.word a).map fun j => m.simpleLift (b j)).prod)⁻¹) h
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at h'
  let E := ((Facet.InitialExpansion.toralEquiv L').symm.prodCongr
    (LinearEquiv.refl kbar (W → kbar))).trans
      (Facet.InitialExpansion.decomposition ps L' raw hne hmem)
  have hE (X : ToralPoint D kbar) (z : W → kbar) :
      E (X, z) = Lie.targetMapLinear ps.inclusion _
        ((Facet.InitialExpansion.toralEquiv L').symm X) + ∑ a, z a • raw a := by
    change Facet.InitialExpansion.decomposition ps L' raw hne hmem
      ((Facet.InitialExpansion.toralEquiv L').symm X, z) = _
    rw [Facet.InitialExpansion.decomposition_apply, Facet.InitialExpansion.combination_apply]
  let M : Facet.SplitChart W k :=
    { G := G
      redG := hG
      p := p
      split := galoisPinning_galoisAction q kbar
      L := L'
      raw := raw
      nonzero := hne
      mem := hmem
      expand := E.trans (Lie.kernelBaseChangeLinearEquiv k kbar G kbar)
      toral := fun X => ⟨((Facet.InitialExpansion.toralEquiv L').symm X).toMul,
        Facet.InitialExpansion.isToralTangent_toralEquiv_symm L' X, by
          change Lie.kernelBaseChangeLinearEquiv k kbar G kbar (E (X, 0)) = _
          rw [hE]
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
          rfl⟩
      roots := fun z => by
        change Lie.kernelBaseChangeLinearEquiv k kbar G kbar (E (0, z)) = _
        rw [hE, map_zero, map_zero, zero_add, map_sum]
        simp only [map_smul] }
  refine ⟨M, ⟨b, m, hidx, fun a => rfl⟩, ⟨fun σ X => ?_, fun σ a => ?_⟩⟩
  · let Xσ : ToralPoint D kbar := σ.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp X
    have hξ := Facet.InitialExpansion.isToralTangent_toralEquiv_symm L' X
    let ξ' : lieKernel ps.torus.toGrp kbar :=
      torusTangent q.torus σ ((Facet.InitialExpansion.toralEquiv L').symm X).toMul
    have hc (χ : D.X) : (Lie.characterValue (L'.weight χ) ξ'.val : DualNumber kbar).snd =
        σ (X χ) := by
      have h1 := torusTangent_character q.torus σ (L'.weight χ)
        ((Facet.InitialExpansion.toralEquiv L').symm X).toMul
      rw [TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus q.torus q.isSplitTorus σ]
        at h1
      exact h1.trans (congrArg σ ((hξ (L'.weight χ)).symm.trans
        (LeviCoordinates.coordinates_apply L' X χ)))
    have ht : IsToralTangent ξ' (L'.coordinates Xσ) := by
      intro ψ
      obtain ⟨χ, rfl⟩ := L'.weight.surjective ψ
      exact (LeviCoordinates.coordinates_apply L' Xσ χ).trans (hc χ).symm
    have hσ := IsToralTangent.eq_of_isSplitTorus ps.isSplitTorus ht
      (Facet.InitialExpansion.isToralTangent_toralEquiv_symm L' Xσ)
    have hg (v : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj G)
        kbar)) : lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k kbar G kbar v) =
        Lie.kernelBaseChangeLinearEquiv k kbar G kbar (Lie.baseChangeGaloisEquiv k kbar G σ v) := by
      rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
    change lieKernelMapLinear G σ.toAlgHom
        (Lie.kernelBaseChangeLinearEquiv k kbar G kbar (E (X, 0))) =
      Lie.kernelBaseChangeLinearEquiv k kbar G kbar (E (Xσ, 0))
    rw [hE, hE]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rw [hg]
    congr 1
    refine (galois_toral q.torus q.inclusion σ
      ((Facet.InitialExpansion.toralEquiv L').symm X).toMul).trans ?_
    change Additive.ofMul (Lie.targetMap ps.inclusion kbar ξ') = Additive.ofMul
      (Lie.targetMap ps.inclusion kbar ((Facet.InitialExpansion.toralEquiv L').symm Xσ).toMul)
    rw [hσ]
  · have hword : Lie.affineBaseChangeEquiv k kbar G kbar
          (((w.word a).map fun j => m.simpleLift (b j)).prod) =
        Lie.affineMap G (Algebra.ofId k kbar)
          (((w.word a).map fun j => r₀.simpleLift (b₀ j)).prod) := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun j _ =>
        KostantRootMaps.affineBaseChangeEquiv_simpleLift r₀ (b₀ j)
    have hvec : Lie.kernelBaseChangeLinearEquiv k kbar G kbar
          (ps.pinning.rootVector (b (w.start a))) =
        lieKernelMapLinear G (Algebra.ofId k kbar) (q.pinning.rootVector (b₀ (w.start a))) := by
      exact kernelBaseChange_rootVector q kbar (b₀ (w.start a))
    exact splitChart_root_fixed M a (((w.word a).map fun j => m.simpleLift (b j)).prod) _
      (ps.pinning.rootVector (b (w.start a))) _ rfl hword hvec σ

end Model

end SplitWordModel

end Langlands.Endoscopy.Weighted
