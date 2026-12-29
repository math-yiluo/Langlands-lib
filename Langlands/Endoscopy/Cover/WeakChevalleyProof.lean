import Langlands.Endoscopy.Cover.WeakChevalley
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits
import Langlands.GroupScheme.Rational.SplitChevalleySystem

/-! # Signed matrix points from a refining Chevalley system -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic Parameter LocalDuality TransferFactor Langlands.Group.RootBase

universe u v w

namespace IsWeakChevalley

variable {W I X Y : Type*} [Group W] [AddCommGroup X] [AddCommGroup Y]
  {n : ℕ} {A : Subgroup (ComplexGL n × W)} {P : RootPairing I ℤ X Y} {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n}
  {h : DualTits.SimpleLifts A b j x} {Z Z' : I → ComplexGL n}

private lemma conj_word (hZ : IsWeakChevalley h Z) (l : List b.support) (i : I) :
    EqOrInv (MulAut.conj (l.map (DualTits.simpleTits h)).prod (Z i))
      (Z (P.weylGroupToPerm (l.map (simple b)).prod i)) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, map_one, MulAut.one_apply, Equiv.Perm.one_apply]
           exact EqOrInv.refl _
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply]
    exact (ih.map (MulAut.conj (DualTits.simpleTits h a))).trans (hZ.2 _ _)

variable [Finite I] [P.IsReduced]

theorem conj_tits (hZ : IsWeakChevalley h Z) (ω : P.weylGroup) (i : I) :
    EqOrInv (MulAut.conj (DualTits.tits h ω) (Z i)) (Z (P.weylGroupToPerm ω i)) := by
  obtain ⟨l, hl, -, hm⟩ := (DualTits.isDualTitsElement_iff h ω _).mp (DualTits.tits_spec h ω)
  rw [hm, ← hl]
  exact conj_word hZ l i

open SplitExistence in
theorem exists_simple (b : P.Base) (i : I) :
    ∃ (ω : P.weylGroup) (a : b.support), P.weylGroupToPerm ω a = i := by
  obtain ⟨l, a, ha⟩ := exists_weylWord_root (b := b) i
  refine ⟨(l.map (simple b)).prod, a, P.root.injective ?_⟩
  rw [ha]
  clear ha
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, simple,
      weylGroupToPerm_ofIdx, P.root_reflectionPerm, ih, weylWord_cons]

theorem unique_sign (hZ : IsWeakChevalley h Z) (hZ' : IsWeakChevalley h Z') (i : I) :
    EqOrInv (Z i) (Z' i) := by
  obtain ⟨ω, a, rfl⟩ := exists_simple b i
  have hs := (hZ.1 a a.2).trans (hZ'.1 a a.2).symm
  exact (hZ.conj_tits ω a).symm.trans
    ((hs.map (MulAut.conj (DualTits.tits h ω))).trans (hZ'.conj_tits ω a))

end IsWeakChevalley

private lemma reflect_index {I J X Y M N : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup M] [AddCommGroup N] {P : RootPairing I ℤ X Y} {Q : RootPairing J ℤ M N}
    (d : RootPairing.Equiv P Q) (a i : J) :
    P.reflectionPerm (d.indexEquiv.symm a) (d.indexEquiv.symm i) =
      d.indexEquiv.symm (Q.reflectionPerm a i) := by
  apply d.indexEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Q.root.injective
  have hr (k) : Q.root (d.indexEquiv k) = d.weightEquiv (P.root k) :=
    (congrFun d.root_weightMap k).symm
  rw [hr, P.root_reflectionPerm, d.weightEquiv_reflection, ← hr,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Q.root_reflectionPerm]

theorem weakChevalley : WeakChevalleyStatement.{u,v,w} := by
  intro F K _ _ _ T I _ P _ b W _ L D h
  obtain ⟨x, hx, ha⟩ := D.pinning.exists_chevalleySystem D.pinning.normalizedSimpleRootParametrizations
  let Z := fun i => D.matrix (x (D.datum.indexEquiv.symm i)).unitPoint
  have hZ : IsWeakChevalley h Z := by
    constructor
    · intro i hi
      rw [D.rootEmbedding_one hi, ← ha]
      exact EqOrInv.refl _
    · intro a i
      have he : D.matrix (D.titsPoint a.property) = DualTits.simpleTits h a :=
        DualTits.eq_simpleTits h (D.isDualSimpleTitsElement_titsPoint a.property)
      have hs := hx.conj_titsNormalizerPoint D.pinning.normalizedSimpleRootParametrizations
        (fun k => Or.inl (ha k)) (D.simpleIndex a.property) (D.datum.indexEquiv.symm i)
      have hr : D.pinning.rootDatum.reflectionPerm (D.simpleIndex a.property)
          (D.datum.indexEquiv.symm i) = D.datum.indexEquiv.symm (P.reflectionPerm a i) :=
        reflect_index D.datum a i
      rw [hr] at hs
      have hm := hs.map D.matrix
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv] at hm
      rw [← he, MulAut.conj_apply]
      exact hm
  exact ⟨x, hx, ha, hZ, fun _ hZ' => hZ'.unique_sign hZ⟩

end Langlands.Endoscopy.Cover
