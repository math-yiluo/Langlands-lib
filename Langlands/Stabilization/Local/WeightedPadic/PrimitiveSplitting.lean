import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.SemisimpleIntertwining
import Langlands.Representation.Filtration.RepresentationLength

/-! # Realizing equality of exact classes in the semisimple case -/

noncomputable section
open CategoryTheory
open scoped MonoidAlgebra

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open _root_.Representation.IntertwiningMap

universe u v w
variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D : SmoothRep.{u,v,w} k G}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- A specified direct summand, retaining a choice of projection. -/
structure Summand (D A : SmoothRep.{u,v,w} k G) where
  i : D ⟶ A
  r : A ⟶ D
  ir : i ≫ r = 𝟙 D

theorem semisimple_sub (h : Representation.IsSemisimpleRepresentation A.representation)
    (i : B ⟶ A) (hi : Function.Injective (hom i)) :
    Representation.IsSemisimpleRepresentation B.representation :=
  Representation.isSemisimpleRepresentation_of_injective h (hom i).toLinearMap
    (hom i).isIntertwining hi

theorem split_injection (h : Representation.IsSemisimpleRepresentation A.representation)
    (i : B ⟶ A) (hi : Function.Injective (hom i)) : ∃ r : A ⟶ B, i ≫ r = 𝟙 B := by
  let : IsSemisimpleModule k[G] A.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp h
  obtain ⟨r,hr⟩ := IsSemisimpleModule.extension_property (equivLinearMapAsModule _ _ (hom i)) hi
    (LinearMap.id : B.representation.asModule →ₗ[k[G]] B.representation.asModule)
  refine ⟨ofHom ((equivLinearMapAsModule _ _).symm r),hom_ext' ?_⟩
  exact Representation.IntertwiningMap.ext (LinearMap.ext (fun x => LinearMap.congr_fun hr x))

theorem summand_of_subquotient (h : Representation.IsSemisimpleRepresentation A.representation)
    (hs : IsSubquotient D A) : Nonempty (Summand D A) := by
  obtain ⟨C,i,q,hi,hq⟩ := isSubquotient_iff_exists.mp hs
  let : IsSemisimpleModule k[G] C.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (semisimple_sub h i hi)
  obtain ⟨s,hs⟩ := IsSemisimpleModule.lifting_property (equivLinearMapAsModule _ _ (hom q)) hq
    (LinearMap.id : D.representation.asModule →ₗ[k[G]] D.representation.asModule)
  let j : D ⟶ C := ofHom ((equivLinearMapAsModule _ _).symm s)
  have hj : Function.LeftInverse (hom q) (hom j) := fun x => LinearMap.congr_fun hs x
  obtain ⟨r,hr⟩ := split_injection h (j ≫ i) (hi.comp hj.injective)
  exact ⟨j ≫ i,r,hr⟩

namespace Summand
variable (S : Summand D A)

theorem leftInv : Function.LeftInverse (hom S.r) (hom S.i) :=
  fun x => congrArg (fun f : D ⟶ D => hom f x) S.ir

theorem exact_kernel : IsShortExact (hom (kernelι S.r)) (hom S.r) :=
  ⟨subtype_injective _ _, S.leftInv.surjective, Submodule.range_subtype _⟩

private def proj : A ⟶ kernel S.r :=
  let f := 𝟙 A - S.r ≫ S.i
  have hf : f ≫ S.r = 0 := by simp [f,Preadditive.sub_comp,S.ir]
  ofHom {
    toLinearMap := (hom f).toLinearMap.codRestrict (hom S.r).ker.toSubmodule
      (fun x => congrArg (fun g : A ⟶ D => hom g x) hf)
    isIntertwining' g := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ (hom f) g x) }

private theorem pj : S.proj ≫ kernelι S.r = 𝟙 A - S.r ≫ S.i := rfl

private theorem jr : kernelι S.r ≫ S.r = 0 := by
  apply hom_ext'
  exact Representation.IntertwiningMap.ext (LinearMap.ext (fun x => x.property))

private theorem ip : S.i ≫ S.proj = 0 := by
  have : Mono (kernelι S.r) := (SmoothRep.mono_iff_injective (kernelι S.r)).mpr S.exact_kernel.1
  apply (cancel_mono (kernelι S.r)).mp
  rw [Category.assoc, S.pj, Preadditive.comp_sub, ← Category.assoc, S.ir]
  simp

private theorem jp : kernelι S.r ≫ S.proj = 𝟙 _ := by
  have : Mono (kernelι S.r) := (SmoothRep.mono_iff_injective (kernelι S.r)).mpr S.exact_kernel.1
  apply (cancel_mono (kernelι S.r)).mp
  rw [Category.assoc, S.pj, Preadditive.comp_sub, ← Category.assoc, S.jr]
  simp

private theorem composite (T : Summand D B) (e : kernel S.r ≅ kernel T.r) :
    (S.r ≫ T.i + S.proj ≫ e.hom ≫ kernelι T.r) ≫
      (T.r ≫ S.i + T.proj ≫ e.inv ≫ kernelι S.r) = 𝟙 A := by
  have ir' := T.ir
  have ip' := T.ip
  have jr' := T.jr
  have jp' := T.jp
  simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,reassoc_of% ir',
    reassoc_of% ip',reassoc_of% jr',reassoc_of% jp',Limits.zero_comp,
    Limits.comp_zero,add_zero,zero_add,Iso.hom_inv_id_assoc,S.pj]
  abel

/-- Combine the identity on the common summand with an isomorphism of the kernels. -/
def glue (T : Summand D B) (e : kernel S.r ≅ kernel T.r) : A ≅ B where
  hom := S.r ≫ T.i + S.proj ≫ e.hom ≫ kernelι T.r
  inv := T.r ≫ S.i + T.proj ≫ e.inv ≫ kernelι S.r
  hom_inv_id := S.composite T e
  inv_hom_id := T.composite S e.symm

end Summand

theorem transfer_constituent (ha : A.HasFiniteLength) (hb : B.HasFiniteLength)
    (e : ofRepresentation A ha = ofRepresentation B hb) (hd : D.IsIrreducible)
    (hs : IsSubquotient D A) : IsSubquotient D B :=
  hasConstituentSupportIn_of_class_natural_multiple ⟨A,ha⟩ ⟨B,hb⟩ 1
    (by rw [one_smul]; exact e) D hd hs

/-- Equality of exact finite-length classes of semisimple objects lifts to an isomorphism. -/
theorem iso_of_class (ha : A.HasFiniteLength) (hb : B.HasFiniteLength)
    (sa : Representation.IsSemisimpleRepresentation A.representation)
    (sb : Representation.IsSemisimpleRepresentation B.representation)
    (e : ofRepresentation A ha = ofRepresentation B hb) : Nonempty (A ≅ B) := by
  induction hn : repLength A.representation using WellFoundedLT.induction generalizing A B with
  | ind n ih =>
    cases subsingleton_or_nontrivial A with
    | inl h =>
      have hB : Subsingleton B := by
        by_contra! hB
        obtain ⟨D,hd,hdb⟩ := exists_irreducible_subquotient B hb
        obtain ⟨S⟩ := summand_of_subquotient sa (transfer_constituent hb ha e.symm hd hdb)
        have hD : Subsingleton D := S.leftInv.injective.subsingleton
        have hz : repLength D.representation = 0 := repLength_eq_zero_iff.mpr hD
        rw [repLength_eq_one_iff.mpr hd] at hz
        exact one_ne_zero hz
      exact ⟨mkIso ((0 : A.representation.IntertwiningMap B.representation).ofBijective
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩)⟩
    | inr h =>
      obtain ⟨D,hd,hda⟩ := exists_irreducible_subquotient A ha
      obtain ⟨S⟩ := summand_of_subquotient sa hda
      obtain ⟨T⟩ := summand_of_subquotient sb (transfer_constituent ha hb e hd hda)
      have hS : (kernel S.r).HasFiniteLength := IrreducibleGrothendieckProof.subrepresentation_hasFiniteLength ha _
      have hT : (kernel T.r).HasFiniteLength := IrreducibleGrothendieckProof.subrepresentation_hasFiniteLength hb _
      have hlt : repLength (kernel S.r).representation < n := by
        have hE := S.exact_kernel
        rw [← hn, repLength_eq_add_of_exact _ _ hE.1 hE.2.1 hE.2.2, repLength_eq_one_iff.mpr hd]
        have hf : repLength (kernel S.r).representation ≠ ⊤ := Module.length_ne_top_iff.mpr hS
        simpa only [add_zero] using (ENat.add_lt_add_iff_left hf).mpr zero_lt_one
      have hf := hasFiniteLength_of_isIrreducible hd
      rw [ofRepresentation_shortExact hS ha hf S.exact_kernel,
        ofRepresentation_shortExact hT hb hf T.exact_kernel] at e
      obtain ⟨u⟩ := ih _ hlt hS hT (semisimple_sub sa (kernelι S.r) S.exact_kernel.1)
        (semisimple_sub sb (kernelι T.r) T.exact_kernel.1) (add_right_cancel e) rfl
      exact ⟨S.glue T u⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
