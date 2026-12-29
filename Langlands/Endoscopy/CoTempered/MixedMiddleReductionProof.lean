import Langlands.Endoscopy.CoTempered.MixedMiddleReduction
import Langlands.Endoscopy.CoTempered.MixedAssemblyProof
import Langlands.Endoscopy.CoTempered.MixedPairModels
import Langlands.Endoscopy.CoTempered.MixedArtinLabel
import Langlands.Representation.Classification.IrreducibleLanglandsHeadProductProof
import Langlands.Representation.Classification.MultisegmentHeadClassificationProof
import Langlands.Representation.Classification.MultisegmentHeadExhaustionProof
import Langlands.Representation.Classification.SegmentHeadJacquetReduction
import Langlands.Representation.Classification.SegmentHeadSupportLeftExact
import Langlands.Representation.Derivative.LevelCalculus
import Langlands.Representation.Derivative.ProductVanishing
import Langlands.Representation.Filtration.ExactFunctorIrreducibility
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Descent of the mixed middle extension by normalized induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Classification Langlands.Classification.SegmentHeadSupport
open Langlands.LocalFactor CommonClosure GeneralLinear NormalizedIntertwining

universe u t l v
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency.types false

namespace MixedOperators.Middle
section Descent
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {S M : SmoothRep.{0,u,v} ℂ G} {U T : SmoothRep.{0,u,v} ℂ H}

/-- An inclusion whose image gives the left map of a nonsplit extension
with simple quotient has a nonsplit cokernel sequence. The quotient upstairs
is the image of the cokernel, which is itself simple. -/
theorem descend (J : SmoothRep.{0,u,v} ℂ G ⥤ SmoothRep.{0,u,v} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    (hne : ∀ D : SmoothRep.{0,u,v} ℂ G, D.IsIrreducible → Nontrivial (J.obj D))
    (hM : M.HasFiniteLength) (hS : S.IsIrreducible) (hT : T.IsIrreducible)
    (i : S ⟶ M) (ι : U.representation.Equiv (J.obj S).representation)
    (e : MixedTransition.Extension U.representation (J.obj M).representation T.representation)
    (he : ∀ x, e.j x = SmoothRep.hom (J.map i) (ι x)) :
    ∃ (D : SmoothRep.{0,u,v} ℂ G)
      (d : MixedTransition.Extension S.representation M.representation D.representation),
      (∀ x, d.j x = SmoothRep.hom i x) ∧ D.IsIrreducible ∧
      Nonempty ((J.obj D).representation.Equiv T.representation) := by
  have hi : Function.Injective (SmoothRep.hom i) := by
    let : S.representation.IsIrreducible := hS
    apply (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right
    intro hz
    have hi0 : i = 0 := by
      apply ObjectProperty.hom_ext
      ext x
      exact DFunLike.congr_fun hz x
    let := ExactFunctorIrreducibility.preservesZero_of_exact J hJ
    apply (not_nontrivial_iff_subsingleton.mpr _ (hne S hS))
    constructor
    intro x y
    apply ι.symm.injective
    apply e.inj
    rw [he, he, hi0, J.map_zero]
    rfl
  have hn : ¬ ∃ p : M.representation.IntertwiningMap S.representation,
      ∀ x, p (SmoothRep.hom i x) = x := by
    rintro ⟨p,hp⟩
    let r : M ⟶ S := SmoothRep.ofHom p
    have hr : i ≫ r = 𝟙 S := by
      apply ObjectProperty.hom_ext
      ext x
      exact hp x
    have ht : J.map i ≫ J.map r = 𝟙 (J.obj S) := by rw [← J.map_comp,hr,J.map_id]
    apply e.nonsplit
    refine ⟨ι.symm.toIntertwiningMap.comp (SmoothRep.hom (J.map r)), fun x => ?_⟩
    change ι.symm (SmoothRep.hom (J.map r) (e.j x)) = x
    rw [he]
    exact (congrArg ι.symm (congrArg (fun f => SmoothRep.hom f (ι x)) ht)).trans
      (ι.symm_apply_apply x)
  let D := M.quotient (SmoothRep.hom i).range
  let q : M ⟶ D := M.mkQ (SmoothRep.hom i).range
  have hq := Derivative.LevelCalculus.isShortExact_mkQ i hi
  have hj := hJ S M D i q hi hq.surjective hq.exact
  have hk : (SmoothRep.hom (J.map q)).toLinearMap.ker = e.q.toLinearMap.ker := by
    rw [← hj.2.1, ← e.exactness]
    ext y
    change (∃ x, SmoothRep.hom (J.map i) x = y) ↔ ∃ x, e.j x = y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨ι.symm x, by rw [he,ι.apply_symm_apply]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨ι x,(he x).symm⟩
  obtain ⟨f⟩ := SegmentHeadJacquetReduction.nonempty_equiv_of_ker_eq
    (SmoothRep.hom (J.map q)) hj.2.2 e.q e.surj hk
  refine ⟨D,⟨SmoothRep.hom i,SmoothRep.hom q,hi,hq.surjective,hq.exact,hn⟩,
    fun _ => rfl, ?_, ⟨f⟩⟩
  have hd : D.HasFiniteLength := SmoothRep.hasFiniteLength_of_isSubquotient hM
    (M.quotient_isQuotient (SmoothRep.hom i).range).isSubquotient
  exact ExactFunctorIrreducibility.isIrreducible_of_obj J hJ D hd (fun V hV _ => hne V hV)
    ((CentralEigenspaceSplitting.isIrreducible_iff_of_equiv f).mpr hT)

end Descent

section Induction
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
  (P : MixedSign.Space.{u,max u l} F E a)

private abbrev factors (Q : MixedSign.Space.{u,max u l} F E b) :
    NormalizedIntertwining.Blocks.{u,max u l} (fieldData F E) (BlockShape.ofPair a b ha hb h) :=
  Fin.cases P (Fin.cases Q finZeroElim)

/-- The two twisting factors at zero, functorial in the second argument. -/
private def blocksFunctor : letI := (fieldData F E).topology
    MixedSign.Space.{u,max u l} F E b ⥤
      (∀ i, SmoothRep.{0,u,max u l} ℂ (GeneralLinear ((BlockShape.ofPair a b ha hb h).size i) E.field)) :=
  letI := (fieldData F E).topology
  { obj := fun Q => NormalizedIntertwining.twistedBlocks (fieldData F E)
      (BlockShape.ofPair a b ha hb h) (factors ha hb h P Q) ![0,0]
    map := fun {Q Q'} f =>
      let π := factors ha hb h P Q
      let π' := factors ha hb h P Q'
      let g := Fin.cases
        (motive := fun i => (π i).representation.IntertwiningMap (π' i).representation)
        (Representation.IntertwiningMap.id P.representation)
        (Fin.cases
          (motive := fun i => (π i.succ).representation.IntertwiningMap (π' i.succ).representation)
          (SmoothRep.hom f) finZeroElim)
      fun i => SmoothRep.ofHom (twistIntertwining ((fieldData F E).determinantComplexPower
        ((BlockShape.ofPair a b ha hb h).size i) (![0,0] i)) (g i))
    map_id := by
      intro Q
      funext i
      change Fin 2 at i
      fin_cases i <;> rfl
    map_comp := by
      intro Q Q' Q'' f g
      funext i
      change Fin 2 at i
      fin_cases i <;> rfl }

private abbrev productFunctor : letI := (fieldData F E).topology
    MixedSign.Space.{u,max u l} F E b ⥤ MixedSign.Space.{u,max u l} F E N :=
  letI := (fieldData F E).topology
  blocksFunctor ha hb h P ⋙
    (fieldData F E).normalizedProductInductionFunctor (BlockShape.ofPair a b ha hb h)

/-- Exactness on the prescribed maps of the two-block model. -/
private theorem exactProduct : letI := (fieldData F E).topology
    Derivative.Mirabolic.MapsShortExactIntertwiners (productFunctor ha hb h P) := by
  let := (fieldData F E).topology
  intro S M Q i q hi hq hex
  let fam := blocksFunctor ha hb h P
  let ti := FiniteTensor.externalMap (fun k => SmoothRep.hom (fam.map i k))
  let tq := FiniteTensor.externalMap (fun k => SmoothRep.hom (fam.map q k))
  have ht := shortExact_of_lTensor
    (Shahidi.pairSplit (R := ℂ) (fun k => (fam.obj S k : Type (max u l))))
    (Shahidi.pairSplit (R := ℂ) (fun k => (fam.obj M k : Type (max u l))))
    (Shahidi.pairSplit (R := ℂ) (fun k => (fam.obj Q k : Type (max u l))))
    ti.toLinearMap tq.toLinearMap (SmoothRep.hom i).toLinearMap (SmoothRep.hom q).toLinearMap
    (fun v => pairSplit_externalMap _ v) (fun v => pairSplit_externalMap _ v) hi hq hex
  exact Parabolic.normalizedInductionExactness _ (fieldData F E)
    (BlockShape.ofPair a b ha hb h) _ _ _ _ _ _ ti tq
    (SmoothRep.isSmooth (FiniteTensor.externalSmoothObject (fam.obj S)))
    (SmoothRep.isSmooth (FiniteTensor.externalSmoothObject (fam.obj M)))
    (SmoothRep.isSmooth (FiniteTensor.externalSmoothObject (fam.obj Q)))
    ht.1 ht.2.2 ht.2.1

private theorem survives (hP : letI := (fieldData F E).topology; P.IsIrreducible)
    (Q : MixedSign.Space.{u,max u l} F E b) (hQ : letI := (fieldData F E).topology; Q.IsIrreducible) :
    letI := (fieldData F E).topology; Nontrivial ((productFunctor ha hb h P).obj Q) := by
  let := (fieldData F E).topology
  refine Derivative.ProductVanishing.nontrivial_normalizedProduct (fieldData F E)
    (BlockShape.ofPair a b ha hb h) ((blocksFunctor ha hb h P).obj Q) ?_ (0 : Fin 2)
  intro i
  change Fin 2 at i
  fin_cases i
  · change Nontrivial P
    exact nontrivial_of_isIrreducible (A := P) hP
  · change Nontrivial Q
    exact nontrivial_of_isIrreducible (A := Q) hQ

private theorem halfFinite {e : ℕ} (he : 0 < e) (h₀ : e+e = b)
    (V : MixedSign.Space.{u,max u l} F E e) (hV : letI := (fieldData F E).topology; V.IsIrreducible) :
    letI := (fieldData F E).topology; (halfPair he h₀ V).HasFiniteLength := by
  subst b
  let := (fieldData F E).topology
  rw [halfPair_eq]
  have hf (s : ℝ) : ((fieldData F E).segmentFactor V s).HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_isIrreducible ((SmoothRep.isIrreducible_twist_iff _ _ V).mpr hV)
  exact Aubert.binaryProduct_preservesFiniteLength.{u,l} _ (fieldData F E) e e _ _ (hf _) (hf _)

/-- Identify the second factor of an irreducible product by removing the
first multisegment from the multisegment of the whole. -/
private theorem cancel {Q V : MixedSign.Space.{u,max u l} F E b}
    {T : MixedSign.Space.{u,max u l} F E N}
    {A C : (fieldData F E).Multisegment.{max u l,u}}
    (hP : A.IsLanglandsHead P) (hV : C.IsLanglandsHead V)
    (hT : (A+C).IsLanglandsHead T) (hQ : letI := (fieldData F E).topology; Q.IsIrreducible)
    (ht : letI := (fieldData F E).topology; T.IsIrreducible)
    (e : letI := (fieldData F E).topology
      (pairModel ha hb h P Q 0 0).representation.Equiv T.representation) :
    letI := (fieldData F E).topology; Nonempty (Q.representation.Equiv V.representation) := by
  subst N
  let := (fieldData F E).topology
  let D := fieldData F E
  obtain ⟨M,_,hM⟩ := multisegmentHeadExhaustion.{u,l} _ D b Q hQ
  have he : Nonempty (((D.binaryNormalizedProductFunctor a b).obj (P,Q)).representation.Equiv
      T.representation) := ⟨(pairModelZeroEquiv ha hb rfl P Q).symm.trans e⟩
  rw [D.binaryNormalizedProductFunctor_of_pos ha hb] at he
  obtain ⟨f⟩ := he
  let B := BlockShape.binary a b ha hb
  let π := (D.binaryPairFamilyFunctor ha hb).obj (P,Q)
  let c : Fin B.length → D.Multisegment.{max u l,u} := ![A,M]
  have heads : ∀ i, (c i).IsLanglandsHead (π i) := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact hP
    · exact hM
  have hp := irreducibleLanglandsHeadProduct.{u,l} _ D (a+b) B c π heads
    ((CentralEigenspaceSplitting.isIrreducible_iff_of_equiv f).mpr ht)
  have hs : (∑ i, c i) = A + M := by
    change (∑ i : Fin 2, ![A,M] i) = A + M
    rw [Fin.sum_univ_two]
    rfl
  rw [hs] at hp
  have heq := (multisegmentHeadClassification.{u,l} _ D _ _ _ _ _ hp hT).mpr
    ⟨SmoothRep.mkIso f⟩
  obtain ⟨g⟩ := (multisegmentHeadClassification.{u,l} _ D _ _ _ _ _ hM hV).mp
    (add_left_cancel heq)
  exact ⟨SmoothRep.equivOfIso g⟩

/-- Descend the extension along the two-block product and identify its quotient
when the prescribed heads have additive labels. -/
private theorem descendPair (S M V : MixedSign.Space.{u,max u l} F E b)
    (U T : MixedSign.Space.{u,max u l} F E N)
    {A C : (fieldData F E).Multisegment.{max u l,u}}
    (hP : A.IsLanglandsHead P) (hV : C.IsLanglandsHead V)
    (hT : (A+C).IsLanglandsHead T)
    (hp : letI := (fieldData F E).topology; P.IsIrreducible)
    (hs : letI := (fieldData F E).topology; S.IsIrreducible)
    (hm : letI := (fieldData F E).topology; M.HasFiniteLength)
    (ht : letI := (fieldData F E).topology; T.IsIrreducible) :
    letI := (fieldData F E).topology
    ∀ (i : S.representation.IntertwiningMap M.representation)
      (ι : U.representation.Equiv (pairModel.{u,l} ha hb h P S 0 0).representation)
      (e : MixedTransition.Extension U.representation
        (pairModel.{u,l} ha hb h P M 0 0).representation T.representation),
      (∀ x, e.j x = pairMap.{u,l} ha hb h P i (ι x)) →
      ∃ d : MixedTransition.Extension S.representation M.representation V.representation,
        ∀ x, d.j x = i x := by
  let := (fieldData F E).topology
  intro i ι e hi
  obtain ⟨Q,d,hd,hQ,⟨f⟩⟩ := descend (S := S) (M := M) (U := U) (T := T)
    (productFunctor.{u,l} ha hb h P) (exactProduct.{u,l} ha hb h P)
    (survives.{u,l} ha hb h P hp) hm hs ht (SmoothRep.ofHom i) ι e hi
  obtain ⟨g⟩ := cancel.{u,l} ha hb h P (Q := Q) (V := V) (T := T) hP hV hT hQ ht f
  exact ⟨d.changeModels (Representation.Equiv.refl _) (Representation.Equiv.refl _) g.symm,
    fun x => hd x⟩

end Induction

private theorem splitSum {D : Type v} [AddCommMonoid D] {m : ℕ}
    (a : Fin (m+1) → D) (k : Fin (m+1)) :
    ∑ j, a j = (∑ j, a (k.succAbove j)) + ∑ _ : Fin 1, a k := by
  rw [Fin.sum_univ_succAbove a k, Fin.sum_univ_one, add_comm]

end MixedOperators.Middle

open MixedOperators MixedOperators.Middle
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind

set_option maxHeartbeats 6000000 in
/-- Recover the isolated extension from the given induced one, using row
existence only for the swapped distinguished block. -/
theorem mixedMiddleStructureReduction : MixedMiddleStructureReductionStatement.{u,t,l} := by
  intro rows p hp F E lift hbase ψ μ hμ m d X k ε hpar ht s hd σ hσ hc htriv ψW hinv c hfull
    tgt sub hat low base ha hb h he h₀ j₀ ι ext hj
  let := (fieldData F E).topology
  obtain ⟨tgt₀⟩ := rows lift hbase (fun _ : Fin 1 => swapRep (X k))
    (fun _ => ⟨ε,swap_parity lift (X k) (hpar k)⟩) hb σ hσ hc htriv ψW hinv c hfull
  obtain ⟨c₀,_,hc₀⟩ := assemblyOfFull.{u,t,l} hfull
  have a := hat.parameter.rowLabelHead c₀ hc₀ (fun j => hd (k.succAbove j))
  have b := tgt₀.parameter.rowLabelHead c₀ hc₀ (fun _ => hd k)
  have ab := tgt.parameter.rowLabelHead c₀ hc₀ hd
  rw [splitSum (fun i => rowLabel.{u,t,l} c₀ (swapRep (X i))) k] at ab
  refine ⟨tgt₀, ?_⟩
  exact descendPair.{u,l} ha hb h hat.rep low.rep (halfPair.{u,l} he h₀ base.rep)
    tgt₀.rep sub.rep tgt.rep a b ab hat.irreducible low.irreducible
    (halfFinite.{u,l} he h₀ base.rep base.irreducible) tgt.irreducible j₀ ι ext hj

end Langlands.Endoscopy.CoTempered
