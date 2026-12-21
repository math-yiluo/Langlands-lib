import Langlands.Endoscopy.CoTempered.MixedTransition
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Representation.Classification.TwoSupercuspidalBinaryProductBridge

/-! # Two-block models of the mixed extension -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory GeneralLinear NormalizedIntertwining Langlands.Classification
universe g u v w a b c
set_option maxHeartbeats 1000000

namespace MixedTransition.Extension

variable {G : Type g} [Group G]
    {U : Type u} [AddCommGroup U] [Module ℂ U] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {U' : Type a} [AddCommGroup U'] [Module ℂ U'] {V' : Type b} [AddCommGroup V'] [Module ℂ V']
    {W' : Type c} [AddCommGroup W'] [Module ℂ W']
    {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}
    {δ' : Representation ℂ G U'} {I' : Representation ℂ G V'} {π' : Representation ℂ G W'}

/-- Change all three ordinary models of a nonsplit exact sequence. The
equivalences run from the new models to the old ones. -/
def changeModels (e : Extension δ I π) (f : δ'.Equiv δ) (t : I'.Equiv I) (h : π'.Equiv π) :
    Extension δ' I' π' where
  j := t.symm.toIntertwiningMap.comp (e.j.comp f.toIntertwiningMap)
  q := h.symm.toIntertwiningMap.comp (e.q.comp t.toIntertwiningMap)
  inj := t.symm.injective.comp (e.inj.comp f.injective)
  surj := h.symm.surjective.comp (e.surj.comp t.surjective)
  exactness := by
    ext x
    change (∃ y, t.symm (e.j (f y)) = x) ↔ h.symm (e.q (t x)) = 0
    constructor
    · rintro ⟨y,rfl⟩
      rw [t.apply_symm_apply]
      have hz : e.j (f y) ∈ e.q.toLinearMap.ker := by
        rw [← e.exactness]
        exact ⟨f y,rfl⟩
      rw [show e.q (e.j (f y)) = 0 from hz, map_zero]
    · intro hx
      have hx' : t x ∈ e.j.toLinearMap.range := by
        rw [e.exactness]
        exact h.symm.injective (hx.trans (map_zero h.symm).symm)
      obtain ⟨y,hy⟩ := hx'
      change e.j y = t x at hy
      exact ⟨f.symm y, by rw [f.apply_symm_apply,hy,t.symm_apply_apply]⟩
  nonsplit := by
    rintro ⟨p,hp⟩
    apply e.nonsplit
    refine ⟨f.toIntertwiningMap.comp (p.comp t.symm.toIntertwiningMap), fun x => ?_⟩
    have hp' : p (t.symm (e.j (f (f.symm x)))) = f.symm x := hp _
    rw [f.apply_symm_apply] at hp'
    change f (p (t.symm (e.j x))) = x
    rw [hp',f.apply_symm_apply]

end MixedTransition.Extension

namespace MixedOperators

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : letI := D.topology; SmoothRep.{0,u,v} ℂ (GeneralLinear m E.Carrier))
    (Q : letI := D.topology; SmoothRep.{0,u,v} ℂ (GeneralLinear n E.Carrier))

/-- Realize a two-block intertwining family as a binary product when its
twisted inducing factors have been identified individually. -/
def binaryEquiv (π : Blocks.{u,v} D (Shahidi.twoBlocks m n hm hn)) (s : Fin 2 → ℂ)
    (f : letI := D.topology
      (twistedBlocks D (Shahidi.twoBlocks m n hm hn) π s 0).representation.Equiv P.representation)
    (g : letI := D.topology
      (twistedBlocks D (Shahidi.twoBlocks m n hm hn) π s 1).representation.Equiv Q.representation) :
    letI := D.topology
    (induced D (Shahidi.twoBlocks m n hm hn) π s).representation.Equiv
      ((D.binaryNormalizedProductFunctor m n).obj (P,Q)).representation := by
  let := D.topology
  let B := Shahidi.twoBlocks m n hm hn
  let e : ∀ i : Fin 2, twistedBlocks D B π s i ≅ twoBlockFactors hm hn P Q i :=
    Fin.cases (SmoothRep.mkIso f) (Fin.cases (SmoothRep.mkIso g) finZeroElim)
  exact SmoothRep.equivOfIso ((D.normalizedProductInductionFunctor B).mapIso
    (Pi.isoMk e) ≪≫ eqToIso
      (BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks E D hm hn P Q).symm)

/-- The induction model at zero with the ordered factors `P, Q`. -/
def binaryZeroEquiv :
    letI := D.topology
    (induced D (Shahidi.twoBlocks m n hm hn) (twoBlockFactors hm hn P Q) 0).representation.Equiv
      ((D.binaryNormalizedProductFunctor m n).obj (P,Q)).representation :=
  letI := D.topology
  let π : Blocks.{u,v} D (Shahidi.twoBlocks m n hm hn) := twoBlockFactors hm hn P Q
  binaryEquiv D hm hn P Q π 0 (zeroTwistEquiv D π 0) (zeroTwistEquiv D π 1)

end MixedOperators
end Langlands.Endoscopy.CoTempered
