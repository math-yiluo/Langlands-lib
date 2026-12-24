import Langlands.Endoscopy.TransferFactor.TitsWordComparison
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof

/-! # Comparing Tits words with the canonical section -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

private local instance {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

namespace TitsWords

section Split

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem wordAction (l : List p.base.support) :
    weylAction p.inclusion (l.map p.titsNormalizerPoint).prod =
      (l.map (simpleReflection p)).prod.val.weightEquiv := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one]
    apply LinearEquiv.toLinearMap_inj.mp
    rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, p.weylAction_titsNormalizerPoint, ih,
      List.map_cons, List.prod_cons]
    apply LinearEquiv.toLinearMap_inj.mp
    rfl

private theorem singletonMinimal (a : p.base.support) (l : List p.base.support)
    (h : (l.map (simpleReflection p)).prod = ([a].map (simpleReflection p)).prod) :
    [a].length ≤ l.length := by
  cases l with
  | cons b l => simp
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one] at h
    have he := congrArg (fun w : p.rootDatum.weylGroup =>
      w.val.weightEquiv (p.rootDatum.root a)) h
    change p.rootDatum.root a = p.rootDatum.reflection a (p.rootDatum.root a) at he
    rw [RootPairing.reflection_apply_self] at he
    have ht := congrArg (p.rootDatum.toLinearMap.flip (p.rootDatum.coroot a)) he
    rw [map_neg, RootPairing.coroot_root_two] at ht
    norm_num at ht

variable (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion)
  (hn : IsCanonicalTitsSection p n)

include hn in
private theorem multiplicative (h2 : (2 : K) = 0) (u v : p.rootDatum.weylGroup) :
    (n u).val * (n v).val = (n (u * v)).val := by
  have hneg : (-1 : Kˣ) = 1 := by
    apply Units.ext
    change (-1 : K) = 1
    exact neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])
  simpa [hneg] using hn.2.2 u v

include hn in
private theorem wordImage
    (hs : ∀ (a : p.base.support) (t : rationalPoints G), IsSimpleTitsElement p a t →
      t = (p.titsNormalizerPoint a).val ∨ ((2 : K) = 0 ∧ t = 1))
    (w : p.rootDatum.weylGroup) (t : rationalPoints G) (ht : IsTitsElement p w t) :
    ∃ v : p.rootDatum.weylGroup, t = (n v).val := by
  obtain ⟨l, ts, rfl, hmin, hts, rfl⟩ := ht
  by_cases h2 : (2 : K) = 0
  · clear hmin
    induction hts with
    | nil =>
      refine ⟨1, ?_⟩
      have he := hn.2.1 [] (by simp)
      simp only [List.map_nil, List.prod_nil] at he
      rw [he]
      rfl
    | @cons a t l ts hat _ ih =>
      obtain ⟨v, hv⟩ := ih
      rw [List.prod_cons, hv]
      rcases hs a t hat with he | ⟨_, he⟩
      · refine ⟨simpleReflection p a * v, ?_⟩
        have ha := hn.2.1 [a] (singletonMinimal p a)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ha
        rw [he, ← ha, multiplicative p n hn h2]
      · exact ⟨v, by rw [he, one_mul]⟩
  · refine ⟨(l.map (simpleReflection p)).prod, ?_⟩
    rw [hn.2.1 l hmin]
    clear hmin
    induction hts with
    | nil => rfl
    | @cons a t l ts hat _ ih =>
      have he := (hs a t hat).resolve_right (fun h => h2 h.1)
      rw [List.prod_cons, List.map_cons, List.prod_cons, he, ih]
      rfl

private theorem wordConjugation (A : p.rootDatum.Aut) (f : p.base.support → p.base.support)
    (hf : ∀ a : p.base.support, A.indexEquiv a = f a) (l : List p.base.support) :
    ((l.map f).map (simpleReflection p)).prod.val =
      A * (l.map (simpleReflection p)).prod.val * A⁻¹ := by
  rw [mul_assoc]
  change _ = StarActionIndependence.conjAut A (l.map (simpleReflection p)).prod.val
  induction l with
  | nil => exact (map_one _).symm
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      Subgroup.coe_mul, Subgroup.coe_mul, map_mul, ih]
    change RootPairing.Equiv.reflection p.rootDatum (f a) * _ =
      StarActionIndependence.conjAut A (RootPairing.Equiv.reflection p.rootDatum a) * _
    rw [StarActionIndependence.conjAut_reflection, hf]

private theorem mapMinimal (A : p.rootDatum.Aut) (hA : A ∈ p.basedRootDatumAut)
    (f : p.base.support → p.base.support) (hf : ∀ a : p.base.support, A.indexEquiv a = f a)
    (l : List p.base.support) (hmin : ∀ l' : List p.base.support,
      (l'.map (simpleReflection p)).prod = (l.map (simpleReflection p)).prod →
        l.length ≤ l'.length)
    (m : List p.base.support) (hm : (m.map (simpleReflection p)).prod =
      ((l.map f).map (simpleReflection p)).prod) : (l.map f).length ≤ m.length := by
  have hi := p.basedRootDatumAut.inv_mem hA
  let g : p.base.support → p.base.support :=
    fun a => ⟨(A⁻¹).indexEquiv a, (hi a).mp a.property⟩
  have hg : ∀ a : p.base.support, (A⁻¹).indexEquiv a = g a := fun _ => rfl
  have he : ((m.map g).map (simpleReflection p)).prod =
      (l.map (simpleReflection p)).prod := by
    apply Subtype.ext
    rw [wordConjugation p A⁻¹ g hg, hm, wordConjugation p A f hf, inv_inv,
      ← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]
  simpa only [List.length_map] using hmin _ he

end Split

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

section Rational

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (d : GaloisPinningData F K G)

private theorem wordTransport (σ : K ≃ₐ[F] K)
    (f : d.toSplitPinning.base.support → d.toSplitPinning.base.support)
    (hf : ∀ a, σ • basePoints F K G (d.toSplitPinning.titsNormalizerPoint a).val =
      basePoints F K G (d.toSplitPinning.titsNormalizerPoint (f a)).val)
    (l : List d.toSplitPinning.base.support) :
    σ • basePoints F K G (l.map d.toSplitPinning.titsNormalizerPoint).prod.val =
      basePoints F K G ((l.map f).map d.toSplitPinning.titsNormalizerPoint).prod.val := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons,
      Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, smul_mul', hf, ih]

end Rational
end TitsWords

open TitsWords in
/-- The pinned representatives act by their Weyl elements, contain all Tits
words in their image and transform by the action on the based root datum. -/
theorem titsWordComparison : TitsWordComparisonStatement.{u} := by
  constructor
  · intro K _ G _ p n hn w
    obtain ⟨l, rfl, hmin⟩ := hn.1 w
    rw [hn.2.1 l hmin]
    exact wordAction p l
  · intro hs F K _ _ _ _ G _ _ d hd n hn
    obtain ⟨hletters, hσ⟩ := hs F K G d hd
    refine ⟨wordImage d.toSplitPinning n hn hletters, ?_⟩
    intro σ w
    obtain ⟨l, rfl, hmin⟩ := hn.1 w
    let f : d.toSplitPinning.base.support → d.toSplitPinning.base.support :=
      fun a => ⟨(d.galoisAction σ).indexEquiv a, (hd.1 σ a).mp a.property⟩
    have hf : ∀ a : d.toSplitPinning.base.support, (d.galoisAction σ).indexEquiv a = f a := fun _ => rfl
    refine ⟨((l.map f).map (simpleReflection d.toSplitPinning)).prod,
      wordConjugation d.toSplitPinning _ f hf l, ?_⟩
    rw [hn.2.1 l hmin, hn.2.1 (l.map f) (mapMinimal d.toSplitPinning _ (hd.1 σ) f hf l hmin)]
    exact wordTransport d σ f (fun a => hσ σ a (f a) (hf a)) l

end Langlands.Endoscopy.TransferFactor
