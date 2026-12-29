import Langlands.Endoscopy.TwistedTransferFactor.TitsAction
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.Rational.RelativeRoots

/-! # Simple representatives and fixed normalizer cosets -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace TitsAction

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

private theorem word_action (l : List p.base.support) :
    weylAction p.inclusion (l.map p.titsNormalizerPoint).prod =
      (l.map (simpleReflection p)).prod.val.weightEquiv := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one, List.map_nil, List.prod_nil]
    exact (map_one (RootPairing.Equiv.weightHom p.rootDatum)).symm
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, p.weylAction_titsNormalizerPoint]
    rw [List.map_cons, List.prod_cons, ← RootPairing.Equiv.reflection_weightEquiv]
    exact (map_mul (RootPairing.Equiv.weightHom p.rootDatum) (simpleReflection p a).val
      (l.map (simpleReflection p)).prod.val).symm

private theorem word_value (l : List p.base.support) :
    (l.map p.titsNormalizerPoint).prod.val = (l.map fun a => (p.titsNormalizerPoint a).val).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Subgroup.coe_mul, ih]

private theorem torus_kernel (t : rationalPoints p.torus.toGrp) :
    ∃ x : normalizerPoints p.inclusion, x.val = rationalPoints.map p.inclusion t ∧
      weylAction p.inclusion x = 1 := by
  have ht : rationalPoints.map p.inclusion t ∈ centralizerPoints p.inclusion := by
    rw [mem_centralizerPoints, rationalPoints.map_apply, ← innerIso_hom_comp,
      SplitExistence.innerIso_hom_eq_id_of_comm, Category.id_comp]
  exact ⟨⟨_, centralizerPoints_le_normalizerPoints _ ht⟩, rfl,
    weylAction_eq_one_of_mem_centralizerPoints _ ht⟩

private theorem unique_label (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion)
    (hw : ∀ w, weylAction p.inclusion (n w) = w.val.weightEquiv) (u v) (t t')
    (heq : (n u).val * rationalPoints.map p.inclusion t =
      (n v).val * rationalPoints.map p.inclusion t') : u = v := by
  obtain ⟨x, hx, h1⟩ := torus_kernel p t
  obtain ⟨y, hy, h2⟩ := torus_kernel p t'
  rw [← hx, ← hy] at heq
  have h : n u * x = n v * y := Subtype.ext heq
  have eq := congrArg (weylAction p.inclusion) h
  rw [map_mul, map_mul, h1, h2, mul_one, mul_one, hw, hw] at eq
  exact Subtype.ext (RootPairing.Equiv.weightHom_injective p.rootDatum eq)

private theorem transport (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion)
    (hn : IsCanonicalTitsSection p n) {f : rationalPoints G →* rationalPoints G}
    (b : TitsAction p f) (w) : f (n w).val = (n (b.weyl w)).val := by
  obtain ⟨l, rfl, hmin⟩ := hn.1 w
  have he (m : List p.base.support) :
      b.weyl (m.map (simpleReflection p)).prod = ((m.map b.simple).map (simpleReflection p)).prod := by
    induction m with
    | nil => exact map_one b.weyl
    | cons a m ih => simp only [List.map_cons, List.prod_cons, map_mul, b.reflection, ih]
  have hmin' (m : List p.base.support) (hm : (m.map (simpleReflection p)).prod =
      ((l.map b.simple).map (simpleReflection p)).prod) : (l.map b.simple).length ≤ m.length := by
    have eq : ((m.map b.simple.symm).map (simpleReflection p)).prod =
        (l.map (simpleReflection p)).prod := by
      apply b.weyl.injective
      rw [he, he, ← hm]
      simp
    simpa using hmin _ eq
  rw [he, hn.2.1 l hmin, hn.2.1 _ hmin', word_value, word_value]
  clear hmin' hmin
  induction l with
  | nil => exact map_one f
  | cons a l ih => simp only [List.map_cons, List.prod_cons, map_mul, b.lift, ih]

end TitsAction

open TitsAction

theorem titsAction : TitsActionStatement.{u} := by
  intro K _ G _ p n hn
  let : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  have hw (w) : weylAction p.inclusion (n w) = w.val.weightEquiv := by
    obtain ⟨l, rfl, hm⟩ := hn.1 w
    rw [hn.2.1 l hm, word_action]
  have hu := unique_label p n hw
  refine ⟨hw, hu, ?_, ?_⟩
  · intro hs w
    obtain ⟨l, rfl, hm⟩ := hn.1 w
    refine ⟨l, l.map fun a => (p.titsNormalizerPoint a).val, rfl, hm, ?_, ?_⟩
    · clear hm
      induction l with
      | nil => exact .nil
      | cons a l ih => exact .cons (hs a) ih
    · rw [hn.2.1 l hm, word_value]
  intro f b w
  have h := transport p n hn b w
  refine ⟨h, fun t ht => ?_⟩
  obtain ⟨t', ht'⟩ := b.torus t
  rw [map_mul, h, ht'] at ht
  have eq := hu _ _ _ _ ht
  exact ⟨eq, by rw [h, eq]⟩

end Langlands.Endoscopy.TwistedTransferFactor
