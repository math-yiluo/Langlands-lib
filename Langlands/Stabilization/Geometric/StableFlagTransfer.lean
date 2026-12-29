import Langlands.Stabilization.Geometric.StableFlagSupport
import Langlands.Stabilization.Geometric.UnipotentInsertedVisibility

/-! # Detection of an added transfer row by a stable flag -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open CoefficientCase UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}
    {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {x : H.FlagIndex R K}

namespace ArithmeticRow

variable (J : ArithmeticRow A B q U a m) (l : J.model.Y.endoClasses J.places)
    (e : U.Ext a m)

/-- The stable entries which can contribute to the extension sum are
matched to the chosen extension. Coefficients on this set have positive
real part. -/
structure MatchedExtensions (P : U.Matching) : Prop where
  match_entry : ∀ i, U.OrdinarySupport (J.targetEntry i l) →
    P.rel (J.targetEntry i l) (J.targetEntry e l)
  positive : ∀ i, U.OrdinarySupport (J.targetEntry i l) → 0 < (U.coeff a m i).re

theorem transferred_of_matched {P : U.Matching} (h : J.MatchedExtensions l e P)
    (hn : U.stableFunction (J.targetEntry e l).1 (J.targetEntry e l).2 ≠ 0) :
    J.model.Y.transferred J.model.top J.places l ≠ 0 := by
  let t := Finset.univ.filter fun i => U.OrdinarySupport (J.targetEntry i l)
  have ht : e ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ordinarySupport_of_ne _ hn⟩
  have hc : (∑ i ∈ t, U.coeff a m i) ≠ 0 := by
    have hp : 0 < (∑ i ∈ t, U.coeff a m i).re := by
      rw [Complex.re_sum]
      exact Finset.sum_pos (fun i hi => h.positive i (Finset.mem_filter.mp hi).2) ⟨e,ht⟩
    intro hz
    rw [hz, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  rw [J.model.transferred, U.transferred_eq_endoscopic a m
    (J.model.singletonModel J.outside J.fundamental), endoscopicExpression]
  refine ne_of_eq_of_ne ?_ (mul_ne_zero hc hn)
  rw [Finset.sum_mul]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ t) ?_).symm ?_
  · intro i _ hi
    apply mul_eq_zero_of_right
    exact not_ne_iff.mp fun hne => hi (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ordinarySupport_of_ne (J.targetEntry i l) hne⟩)
  · apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (U.coeff a m i * ·) (P.stable _ _ (h.match_entry i (Finset.mem_filter.mp hi).2))

/-- Detection from the weighted identity (8.2) when the contributing
extensions give a common value. -/
theorem vector_ne_of_matched {P T : U.Matching} (h : J.MatchedExtensions l e P)
    (hf : H.FlagRow R K q T (J.targetEntry e l) x) (hn : H.indexStable R K x ≠ 0) :
    J.model.Y.transferVector l ≠ 0 := by
  have ht := J.transferred_of_matched l e h (by rwa [H.stable_at_flag R K q T _ x hf])
  intro hz
  apply ht
  rw [J.model.Y.transferred_eq_value]
  by_contra hv
  obtain ⟨k,_,hk,_⟩ := BoundedRow.hasTerm_of_ne _ hv
  exact hk (DFunLike.congr_fun hz k)

/-- A bounded image in the ambient Levi basis, compared to the model on
spanning finite Hecke tests. -/
structure MeasuredImage (Y : B.Enlargement S) where
  index : Y.I.Stable
  classes : J.model.Y.classes J.places ≃ B.Z.unramifiedClasses B.V S
  comparison : Y.MeasuredTransfer index l classes

/-- No condition on cancellation in (8.2) is needed if unramifiedness
puts the label in the measured ambient basis. -/
theorem vector_ne_of_image {Y : B.Enlargement S} (D : X.RawFamilies) (hb : B ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{0}) (ho : Y.Coverage) (d : B.D.ΔE)
    (hm : J.M.IsUnramifiedAt J.D q → Nonempty (J.MeasuredImage l Y))
    {T : U.Matching} (hf : H.FlagRow R K q T (J.targetEntry e l) x)
    (hn : H.indexStable R K x ≠ 0) : J.model.Y.transferVector l ≠ 0 := by
  obtain ⟨M⟩ := hm (H.unramified_of_flag R K J T e l x hf hn)
  obtain ⟨g,hg⟩ := ho.products.stable_ne_zero ho.independent d M.index
  intro hz
  have he : Y.I.transferRow M.index = 0 := by
    ext k
    obtain ⟨j,rfl⟩ := M.classes.surjective k
    rw [← M.comparison.factor D hb hc j]
    exact DFunLike.congr_fun hz j
  apply hg
  rw [Y.I.transfer_law,he]
  simp

end ArithmeticRow

namespace RealizedTransfer.Level

open GeometricRange

variable {V W : Finset (Place F)} {G : Setting F} {Z : GlobalCentralTorus G.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {N : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W N} {c : ProperClass G V} {L : RealizedTransfer D c} {B' : L.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E}
    {Q : GlobalCentralTorus.UnramifiedProduct L.basis B'.basis}
    {I : Q.Indexed} {d : I.Stable}
    {M : UnramifiedLeviSplitting.{0,0,0}} {s : Finset M.Place} {l : M.endoClasses s}

/-- A comparison on generators of the matching space, with the classes
of the splitting model placed in the source Levi. -/
structure InsertedComparison (P : GlobalCentralTorus.UnramifiedProduct D E)
    (I : Q.Indexed) (d : I.Stable) (l : M.endoClasses s) where
  classes : M.classes s ↪ Z.unramifiedClasses V W
  tests : Set (P.tests × Q.tests)
  span : Submodule.span ℂ tests = insertedPairs P Q
  agrees : ∀ t ∈ tests, I.stableOrbital d t.2 =
    Finsupp.linearCombination ℂ (fun j => P.orbital (classes j)) (M.transferVector l) t.1

namespace InsertedComparison

variable (J : InsertedComparison P I d l)

def row : Z.unramifiedClasses V W →₀ ℂ := (M.transferVector l).embDomain J.classes

theorem row_ne (h : M.transferVector l ≠ 0) : J.row ≠ 0 := by
  intro hz
  apply h
  ext k
  exact (Finsupp.embDomain_apply_self J.classes (M.transferVector l) k).symm.trans
    (DFunLike.congr_fun hz (J.classes k))

theorem inserted (t : P.tests × Q.tests) (ht : t ∈ insertedPairs P Q) :
    I.stableOrbital d t.2 = J.row.sum fun k c => c * P.orbital k t.1 := by
  have he : I.stableOrbital d t.2 = Finsupp.linearCombination ℂ P.orbital J.row t.1 := by
    rw [← J.span] at ht
    induction ht using Submodule.span_induction with
    | mem b hb =>
      rw [row,Finsupp.linearCombination_embDomain]
      exact J.agrees b hb
    | zero => simp
    | add a b _ _ ha hb => simp only [Prod.snd_add,Prod.fst_add,map_add,ha,hb]
    | smul a b _ hb => simp only [Prod.smul_snd,Prod.smul_fst,map_smul,hb]
  rw [he,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,Finsupp.sum]
  rfl

include J in
theorem exists_row (h : M.transferVector l ≠ 0) :
    ∃ w : Z.unramifiedClasses V W →₀ ℂ, w ≠ 0 ∧
      ∀ t ∈ insertedPairs P Q, I.stableOrbital d t.2 = w.sum fun k c => c * P.orbital k t.1 :=
  ⟨J.row,J.row_ne h,J.inserted⟩

end InsertedComparison
end RealizedTransfer.Level
end Langlands.Stabilization.Geometric
