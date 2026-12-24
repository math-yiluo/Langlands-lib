import Langlands.GroupScheme.Reductive.TitsIndexIndependenceProof
import Langlands.GroupScheme.Reductive.BasedRootDatumProjection
import Langlands.GroupScheme.Reductive.RootDatumGaloisSimpleRoots

/-! # Weyl correction of root-datum equivalences between pinnings -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Elliptic.DualRealization

open Langlands.GroupScheme

set_option autoImplicit false

section Support

variable {J J' : Type u} [Finite J] [Finite J'] {M N M' N' : Type u} [AddCommGroup M]
  [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']

/-- An equivalence of root data matching the positive roots of two bases matches their simple
roots. -/
theorem mem_support_iff_of_isPos {P : RootDatum J M N} {P' : RootDatum J' M' N'}
    (b : P.Base) (b' : P'.Base) (f : RootPairing.Equiv P P')
    (hpos : ∀ j, b'.IsPos (f.indexEquiv j) ↔ b.IsPos j) (i : J) :
    f.indexEquiv i ∈ b'.support ↔ i ∈ b.support := by
  rw [RootPairing.Base.mem_support_iff_positive_indecomposable P' b',
    RootPairing.Base.mem_support_iff_positive_indecomposable P b, hpos]
  have hf (j : J) : f.weightEquiv (P.root j) = P'.root (f.indexEquiv j) :=
    f.toHom.root_weightMap_apply P P' j
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    intro j l hj hl heq
    apply h (f.indexEquiv j) (f.indexEquiv l) ((hpos j).mpr hj) ((hpos l).mpr hl)
    rw [← hf, ← hf, ← hf, heq, map_add]
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    intro j l hj hl heq
    apply h (f.indexEquiv.symm j) (f.indexEquiv.symm l)
      ((hpos (f.indexEquiv.symm j)).mp (by simpa using hj))
      ((hpos (f.indexEquiv.symm l)).mp (by simpa using hl))
    apply f.weightEquiv.injective
    rw [map_add, hf, hf, hf]
    simpa using heq

end Support

section Pinnings

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Every equivalence between the root data of two split pinnings becomes based after
composition with a suitable element of the Weyl group of the target. -/
theorem exists_weyl_comp_based (p : SplitPinning G) (q : SplitPinning H)
    (f : RootPairing.Equiv p.rootDatum q.rootDatum) :
    ∃ w ∈ q.rootDatum.weylGroup, ∀ a,
      a ∈ p.base.support ↔ (RootPairing.Equiv.comp w f).indexEquiv a ∈ q.base.support := by
  obtain ⟨w, hw, hpos⟩ := TitsIndexIndependence.exists_reflection_comp_isPos p q f Set.univ
    (fun _ _ _ h => absurd (Set.mem_univ _) h)
  refine ⟨w, Langlands.LinearAlgebra.RootDatumWeylChambers.reflectionSubgroup_le
    q.rootDatum _ hw, fun a => ?_⟩
  exact (mem_support_iff_of_isPos p.base q.base (RootPairing.Equiv.comp w f) hpos a).symm

/-- Let `f` be a based equivalence between the root data of two split pinnings, and let `θ`
and `θ'` be based automorphisms. If `f θ f⁻¹` and `θ'` differ by an element of the Weyl group,
then `f` intertwines `θ` and `θ'`. -/
theorem comp_eq_comp_of_weyl (p : SplitPinning G) (q : SplitPinning H)
    (f : RootPairing.Equiv p.rootDatum q.rootDatum)
    (hf : ∀ a, a ∈ p.base.support ↔ f.indexEquiv a ∈ q.base.support)
    {θ : p.rootDatum.Aut} (hθ : θ ∈ p.basedRootDatumAut)
    {θ' : q.rootDatum.Aut} (hθ' : θ' ∈ q.basedRootDatumAut)
    {w : q.rootDatum.Aut} (hw : w ∈ q.rootDatum.weylGroup)
    (h : RootPairing.Equiv.comp f θ = RootPairing.Equiv.comp (w * θ') f) :
    RootPairing.Equiv.comp f θ = RootPairing.Equiv.comp θ' f := by
  have hidx : ∀ a, f.indexEquiv (θ.indexEquiv a) = w.indexEquiv (θ'.indexEquiv (f.indexEquiv a)) :=
    fun a => congrArg (fun e : RootPairing.Equiv p.rootDatum q.rootDatum => e.indexEquiv a) h
  have hwb : w ∈ q.basedRootDatumAut := by
    intro b
    set a := f.indexEquiv.symm (θ'.indexEquiv.symm b)
    have hb : b = θ'.indexEquiv (f.indexEquiv a) := by simp [a]
    have h1 := hθ' (θ'.indexEquiv.symm b)
    rw [Equiv.apply_symm_apply] at h1
    have h2 := hf a
    rw [show f.indexEquiv a = θ'.indexEquiv.symm b by simp [a]] at h2
    rw [hb, ← hidx, ← hf, ← hθ, ← hb]
    exact h1.symm.trans h2.symm
  have h1 : w = 1 := q.eq_one_of_weyl_of_based w hw hwb
  rw [h, h1, one_mul]

end Pinnings

end Langlands.Stabilization.Elliptic.DualRealization
