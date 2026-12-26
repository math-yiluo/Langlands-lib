import Langlands.Endoscopy.Weighted.FacetSplitBracket
import Langlands.Endoscopy.Weighted.FacetSplitCharacter
import Langlands.Endoscopy.Weighted.FacetTransportProof

/-! # One integral structure constant for the word vectors of two pinned groups

Word vectors `X_a = Ad(n_{w(a)}) e_{s(a)}` built from the same words in two pinned groups with
Levi coordinates satisfy the same integral bracket relations: for a root triple
`α_d = α_a + α_c` there is one integer `N` with `⁅X_a, X_c⁆ = N • X_d` in both groups, and for
opposite roots there is one integer `N`, invertible in both fields, with
`⁅X_a, X_c⁆ = N • H_a` where `H_a` is the toral vector with coordinates `χ ↦ ⟨χ, a^∨⟩`.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.Endoscopy.Weighted.PinnedWordSign
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe i x y u v

section Pinned

variable {D : BasedDatum.{i,x,y}} {W : Set D.I}

/-- The coroot of `a` as a toral point with values in `E`: `χ ↦ ⟨χ, a^∨⟩`. -/
def toralCoroot (E : Type*) [Field E] (a : W) : ToralPoint D E :=
  (Algebra.linearMap ℤ E).comp (D.datum.toLinearMap.flip (D.datum.coroot a))

theorem toralCoroot_apply (E : Type*) [Field E] (a : W) (ψ : D.X) :
    toralCoroot E a ψ = ((D.datum.toLinearMap ψ (D.datum.coroot a) : ℤ) : E) := by
  simp [toralCoroot]

/-- Automorphisms of a root pairing preserve the pairing of weights with the coroots they
permute. -/
theorem toLinearMap_smul_coroot {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing J ℤ M N) (g : P.Aut) (χ : M) (j : J) :
    P.toLinearMap (g • χ) (P.coroot (g.indexEquiv j)) = P.toLinearMap χ (P.coroot j) :=
  RootPairing.Equiv.coroot'_weightEquiv g j χ

/-- The word image of the simple coroot tangent `H_i` is the toral vector with coordinates
`χ ↦ ⟨χ, a^∨⟩` when the word carries `α_i` to the root `a`. -/
theorem word_corootH {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))}
    [IsAffineHom H.X.hom] {p : SplitPinning H} (r : KostantRootMaps p (fun _ => 1))
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : E)) (L : LeviCoordinates p D W)
    (l : List p.base.support) (i : p.base.support) (a : W)
    (h : simpleWord p l • p.rootDatum.root i.val = L.weight (D.datum.root a)) :
    ∃ ξ : lieKernel p.torus.toGrp E,
      adjoint H E (l.map r.simpleLift).prod (PinnedOrbit.corootH p i) = toralVector p ξ ∧
      IsToralTangent ξ (L.coordinates (toralCoroot E a)) := by
  obtain ⟨ξ, hξ, hc⟩ := PinnedWord.word_toral r hw l
    (Lie.cocharacterTangent (p.rootDatum.coroot i.val))
  refine ⟨ξ, by rw [PinnedOrbit.corootH_eq]; exact hξ, fun χ => ?_⟩
  have hj : (simpleWord p l : p.rootDatum.Aut).indexEquiv i.val = L.index.symm a := by
    apply p.rootDatum.root.injective
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul, ← Subgroup.smul_def, h, ← L.root,
      Equiv.apply_symm_apply]
  obtain ⟨ψ, hψ⟩ := L.weight.surjective χ
  have hχ : χ = simpleWord p l • ((simpleWord p l)⁻¹ • χ) := (smul_inv_smul _ χ).symm
  rw [hχ, hc, Lie.characterValue_cocharacterTangent_snd, ← hχ, ← hψ,
    LeviCoordinates.coordinates_apply, toralCoroot_apply]
  congr 1
  rw [← p.isRootDatum.1]
  have e1 := L.pairing (L.index.symm a) ψ
  rw [Equiv.apply_symm_apply] at e1
  rw [← e1, ← hj, ← toLinearMap_smul_coroot p.rootDatum (simpleWord p l : p.rootDatum.Aut)
    ((simpleWord p l)⁻¹ • L.weight ψ) i.val, ← Subgroup.smul_def, smul_inv_smul]

/-- The weight of a nonzero word vector is the word image of its simple root. -/
theorem word_weight {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] {p : SplitPinning H}
    (r : KostantRootMaps p (fun _ => 1)) (hw : IsUnit (Nat.card p.rootDatum.weylGroup : E))
    (l : List p.base.support) (i : p.base.support) {χ : characterLattice p.torus}
    (hX : adjoint H E (l.map r.simpleLift).prod (p.pinning.rootVector i) ≠ 0)
    (hmem : adjoint H E (l.map r.simpleLift).prod (p.pinning.rootVector i) ∈
      weightSpace p.inclusion χ) :
    simpleWord p l • p.rootDatum.root i.val = χ :=
  PinnedWord.eq_of_mem_weightSpace hX (PinnedWord.word_mem r hw l (p.pinning.rootVector_mem i))
    hmem

/-- The weights of the vectors produced by words. -/
theorem words_weight {K : Type u} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom] {p : SplitPinning M}
    (L : LeviCoordinates p D W) (m : KostantRootMaps p (fun _ => 1))
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : K)) (w : Words W)
    (b : w.base ≃ p.base.support) (X : W → Additive (lieKernel M K))
    (hX : ∀ a : W, X a = adjoint M K ((w.word a).map (fun j => m.simpleLift (b j))).prod
      (p.pinning.rootVector (b (w.start a))))
    (hne : ∀ a : W, X a ≠ 0)
    (hmem : ∀ a : W, X a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    (a : W) :
    simpleWord p ((w.word a).map b) • p.rootDatum.root (b (w.start a)).val =
      L.weight (D.datum.root a) := by
  have hv : X a = adjoint M K (((w.word a).map b).map m.simpleLift).prod
      (p.pinning.rootVector (b (w.start a))) := by
    rw [hX, List.map_map]
    rfl
  exact word_weight m hw _ _ (hv ▸ hne a) (hv ▸ hmem a)

variable {K : Type u} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom]
  [LocallyOfFiniteType M.X.hom] {p : SplitPinning M}
  {K' : Type v} [Field K'] {M' : GroupScheme (Spec (CommRingCat.of K'))} [IsAffineHom M'.X.hom]
  [LocallyOfFiniteType M'.X.hom] {p' : SplitPinning M'}

omit [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType M'.X.hom] in
/-- Matching simple indices of two coordinate systems give matching Cartan integers. -/
theorem words_pairing (L : LeviCoordinates p D W) (L' : LeviCoordinates p' D W) {w : Words W}
    (b : w.base ≃ p.base.support) (b' : w.base ≃ p'.base.support)
    (hb : ∀ e, L.index (b e).val = e.val) (hb' : ∀ e, L'.index (b' e).val = e.val)
    (s t : p.base.support) :
    p.rootDatum.pairing s.val t.val =
      p'.rootDatum.pairing ((b.symm.trans b') s).val ((b.symm.trans b') t).val := by
  refine pairing_transport L L' (b.symm.trans b') (fun s => ?_) s t
  rw [Equiv.trans_apply, hb', ← hb (b.symm s), Equiv.apply_symm_apply]

omit [LocallyOfFiniteType M'.X.hom] in
/-- **Word vectors of a root triple have one integral structure constant.** -/
theorem exists_bracket_words (L : LeviCoordinates p D W) (m : KostantRootMaps p (fun _ => 1))
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : K)) (hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0)
    (L' : LeviCoordinates p' D W) (m' : KostantRootMaps p' (fun _ => 1))
    (hK' : ∃ y : K', y ≠ 0 ∧ 1 + y ≠ 0)
    (w : Words W) (b : w.base ≃ p.base.support) (b' : w.base ≃ p'.base.support)
    (hb : ∀ e, L.index (b e).val = e.val) (hb' : ∀ e, L'.index (b' e).val = e.val)
    (X : W → Additive (lieKernel M K)) (X' : W → Additive (lieKernel M' K'))
    (hX : ∀ a : W, X a = adjoint M K ((w.word a).map (fun j => m.simpleLift (b j))).prod
      (p.pinning.rootVector (b (w.start a))))
    (hX' : ∀ a : W, X' a = adjoint M' K' ((w.word a).map (fun j => m'.simpleLift (b' j))).prod
      (p'.pinning.rootVector (b' (w.start a))))
    (hne : ∀ a : W, X a ≠ 0) (hmem : ∀ a : W, X a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    {a c d : W} (h : D.datum.root d = D.datum.root a + D.datum.root c) :
    ∃ N : ℤ, ⁅X a, X c⁆ = N • X d ∧ ⁅X' a, X' c⁆ = N • X' d := by
  have hwt := words_weight L m hw w b X hX hne hmem
  obtain ⟨N, h1, h2⟩ := exists_bracket_adjoint m m' (b.symm.trans b') hK hK'
    (words_pairing L L' b b' hb hb') ((w.word a).map b) ((w.word c).map b) ((w.word d).map b)
    (b (w.start a)) (b (w.start c)) (b (w.start d)) (by rw [hwt, hwt, hwt, h, map_add])
  refine ⟨N, ?_, ?_⟩
  · rw [hX, hX, hX]
    simpa only [List.map_map, Function.comp_def] using h1
  · rw [hX', hX', hX']
    simpa only [List.map_map, Function.comp_def, Equiv.trans_apply, Equiv.symm_apply_apply]
      using h2

/-- **Word vectors of opposite roots have one integral toral bracket.** The integer is
invertible in both fields. -/
theorem exists_bracket_words_opposite (L : LeviCoordinates p D W)
    (m : KostantRootMaps p (fun _ => 1))
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : K)) (hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0)
    (L' : LeviCoordinates p' D W) (m' : KostantRootMaps p' (fun _ => 1))
    (hw' : IsUnit (Nat.card p'.rootDatum.weylGroup : K')) (hK' : ∃ y : K', y ≠ 0 ∧ 1 + y ≠ 0)
    (w : Words W) (b : w.base ≃ p.base.support) (b' : w.base ≃ p'.base.support)
    (hb : ∀ e, L.index (b e).val = e.val) (hb' : ∀ e, L'.index (b' e).val = e.val)
    (X : W → Additive (lieKernel M K)) (X' : W → Additive (lieKernel M' K'))
    (hX : ∀ a : W, X a = adjoint M K ((w.word a).map (fun j => m.simpleLift (b j))).prod
      (p.pinning.rootVector (b (w.start a))))
    (hX' : ∀ a : W, X' a = adjoint M' K' ((w.word a).map (fun j => m'.simpleLift (b' j))).prod
      (p'.pinning.rootVector (b' (w.start a))))
    (hne : ∀ a : W, X a ≠ 0) (hmem : ∀ a : W, X a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    (hne' : ∀ a : W, X' a ≠ 0)
    (hmem' : ∀ a : W, X' a ∈ weightSpace p'.inclusion (L'.weight (D.datum.root a)))
    {a c : W} (h : D.datum.root c = -D.datum.root a) :
    ∃ N : ℤ, (N : K) ≠ 0 ∧ (N : K') ≠ 0 ∧
      (∀ ξ : lieKernel p.torus.toGrp K, IsToralTangent ξ (L.coordinates (toralCoroot K a)) →
        ⁅X a, X c⁆ = N • toralVector p ξ) ∧
      (∀ ξ : lieKernel p'.torus.toGrp K', IsToralTangent ξ (L'.coordinates (toralCoroot K' a)) →
        ⁅X' a, X' c⁆ = N • toralVector p' ξ) := by
  have hwt := words_weight L m hw w b X hX hne hmem
  have hwt' := words_weight L' m' hw' w b' X' hX' hne' hmem'
  obtain ⟨N, h1, h2, hN, hN'⟩ := exists_bracket_opposite_adjoint m m' (b.symm.trans b') hK hK'
    (words_pairing L L' b b' hb hb') ((w.word a).map b) ((w.word c).map b)
    (b (w.start a)) (b (w.start c)) (by rw [hwt, hwt, h, map_neg, add_neg_cancel])
  obtain ⟨ξ₀, hξ₀, hT⟩ := word_corootH m hw L ((w.word a).map b) (b (w.start a)) a (hwt a)
  obtain ⟨ξ₀', hξ₀', hT'⟩ := word_corootH m' hw' L' ((w.word a).map b') (b' (w.start a)) a
    (hwt' a)
  refine ⟨N, hN, hN', fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · rw [IsToralTangent.eq_of_isSplitTorus p.isSplitTorus hξ hT, ← hξ₀, hX, hX]
    simpa only [List.map_map, Function.comp_def] using h1
  · rw [IsToralTangent.eq_of_isSplitTorus p'.isSplitTorus hξ hT', ← hξ₀', hX', hX']
    simpa only [List.map_map, Function.comp_def, Equiv.trans_apply, Equiv.symm_apply_apply]
      using h2

end Pinned

end Langlands.Endoscopy.Weighted.Facet
