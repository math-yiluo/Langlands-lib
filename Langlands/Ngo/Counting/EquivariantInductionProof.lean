import Langlands.Ngo.Counting.EquivariantInduction
import Langlands.GroupScheme.SeparatedCutProof
import Langlands.AlgebraicGeometry.StableSeparatedOpenProof
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Equivariant Noetherian induction with Frobenius twists -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.AlgebraicGeometry PointTopology Langlands.GroupScheme GaloisPoint

universe u

namespace EquivariantInduction

variable {k : Type u} [Field k] [Finite k] {G : CommGroupScheme (Spec (.of k))}
    {X U Z : Over (Spec (.of k))}

private lemma frobenius_comp (j : U ⟶ X) (x : RingPoint k U (AlgebraicClosure k)) (n : ℕ) :
    ((pointFrobenius k X : Equiv.Perm _) ^ n) (x ≫ j) =
      ((pointFrobenius k U : Equiv.Perm _) ^ n) x ≫ j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    erw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    exact (Category.assoc (ringTestMap k
      (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom) _ j).symm

/-- An equivariant monomorphism preserves and reflects the twist equation. -/
private lemma twist_comp_iff (a : SchemeAction G.toGrp X) (b : SchemeAction G.toGrp U)
    (j : U ⟶ X) [Mono j]
    (hj : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (x : T ⟶ U),
      b.act g x ≫ j = a.act g (x ≫ j))
    (p : geometricPoints k G) (n : ℕ) (x : RingPoint k U (AlgebraicClosure k)) :
    a.act p (((pointFrobenius k X : Equiv.Perm _) ^ n) (x ≫ j)) = x ≫ j ↔
      b.act p (((pointFrobenius k U : Equiv.Perm _) ^ n) x) = x := by
  erw [frobenius_comp, ← hj, cancel_mono]

omit [Finite k] in
private lemma factor_point (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j.left] [IsClosedImmersion i.left]
    (hr : Set.range i.left = (Set.range j.left)ᶜ)
    (x : RingPoint k X (AlgebraicClosure k)) :
    (∃ y : RingPoint k U (AlgebraicClosure k), y ≫ j = x) ∨
      (∃ z : RingPoint k Z (AlgebraicClosure k), z ≫ i = x) := by
  let T := ringTest k (AlgebraicClosure k)
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure k))))
  have : IsReduced T.left := inferInstanceAs (IsReduced (Spec (.of (AlgebraicClosure k))))
  by_cases h : Set.range x.left ⊆ Set.range j.left
  · left
    let f := IsOpenImmersion.lift j.left x.left h
    have hf : f ≫ j.left = x.left := IsOpenImmersion.lift_fac _ _ _
    refine ⟨Over.homMk f ?_, Over.OverMorphism.ext hf⟩
    rw [← Over.w j, ← Category.assoc, hf]
    exact Over.w x
  · right
    have hi : Set.range x.left ⊆ Set.range i.left := by
      rw [hr]
      rintro _ ⟨t, rfl⟩ ht
      apply h
      rintro _ ⟨s, rfl⟩
      rwa [Subsingleton.elim s t]
    obtain ⟨f, hf⟩ := FiniteIndexTransfer.exists_lift_of_range_subset i.left x.left hi
    refine ⟨Over.homMk f ?_, Over.OverMorphism.ext hf⟩
    rw [← Over.w i, ← Category.assoc, hf]
    exact Over.w x

omit [Finite k] in
private lemma distinct (j : U ⟶ X) (i : Z ⟶ X)
    (hr : Set.range i.left = (Set.range j.left)ᶜ)
    (y : RingPoint k U (AlgebraicClosure k)) (z : RingPoint k Z (AlgebraicClosure k)) :
    y ≫ j ≠ z ≫ i := by
  intro h
  let t := IsLocalRing.closedPoint (AlgebraicClosure k)
  have hz : i.left (z.left t) ∈ Set.range i.left := ⟨_, rfl⟩
  rw [hr] at hz
  exact hz ⟨y.left t, congrArg (fun f => f.left t) h⟩

/-- Postcomposition partitions the geometric solutions in every degree. -/
private lemma twist_partition (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j.left] [IsClosedImmersion i.left]
    (a : SchemeAction G.toGrp X) (b : SchemeAction G.toGrp U) (c : SchemeAction G.toGrp Z)
    (hr : Set.range i.left = (Set.range j.left)ᶜ)
    (hj : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (x : T ⟶ U),
      b.act g x ≫ j = a.act g (x ≫ j))
    (hi : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (z : T ⟶ Z),
      c.act g z ≫ i = a.act g (z ≫ i))
    (p : geometricPoints k G) (n : ℕ) :
    ∃ e : DegreeFixedTwist k G b p n ⊕ DegreeFixedTwist k G c p n ≃
        DegreeFixedTwist k G a p n,
      (∀ x, (e (.inl x)).val = x.val ≫ j) ∧ (∀ z, (e (.inr z)).val = z.val ≫ i) := by
  have : Mono j := Over.mono_of_mono_left _
  have : Mono i := Over.mono_of_mono_left _
  let f : DegreeFixedTwist k G b p n → DegreeFixedTwist k G a p n :=
    fun x => ⟨x.val ≫ j, (twist_comp_iff a b j hj p n x.val).mpr x.property⟩
  let g : DegreeFixedTwist k G c p n → DegreeFixedTwist k G a p n :=
    fun z => ⟨z.val ≫ i, (twist_comp_iff a c i hi p n z.val).mpr z.property⟩
  refine ⟨Equiv.ofBijective (Sum.elim f g) ⟨?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rintro (x | z) (y | w) h
    · exact congrArg Sum.inl (Subtype.ext ((cancel_mono j).mp (congrArg Subtype.val h)))
    · exact (distinct j i hr x.val w.val (congrArg Subtype.val h)).elim
    · exact (distinct j i hr y.val z.val (congrArg Subtype.val h.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    rcases factor_point j i hr x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨.inl ⟨y, (twist_comp_iff a b j hj p n y).mp hx⟩, rfl⟩
    · exact ⟨.inr ⟨z, (twist_comp_iff a c i hi p n z).mp hx⟩, rfl⟩

/-- A nonempty open in the source of a closed immersion witnesses strict
shrinkage of the closed image when passing to its complement. -/
private lemma smaller {A B C : Scheme.{u}} (e : B ⟶ A) [IsClosedImmersion e]
    (i : C ⟶ B) (V : B.Opens) (hV : (V : Set B).Nonempty)
    (hi : Set.range i = (V : Set B)ᶜ) : Set.range (i ≫ e) ⊂ Set.range e := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨i z, rfl⟩
  · intro h
    obtain ⟨y, hy⟩ := hV
    obtain ⟨z, hz⟩ := h ⟨y, rfl⟩
    have hm : y ∈ Set.range i := ⟨z, e.injective hz⟩
    rw [hi] at hm
    exact hm hy

end EquivariantInduction

open SchemeAction EquivariantInduction

/-- Induction on closed images with the decomposition of all twisted fixed points. -/
theorem equivariantInduction : EquivariantInductionStatement.{u} := by
  intro k _ _ G hG P hsep hstep X _ _ a
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  -- The action is arbitrary on each source, independently of the immersion.
  suffices H : ∀ D : Closeds X.left, ∀ (Y : Over (Spec (.of k)))
      [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      (e : Y.left ⟶ X.left) [IsClosedImmersion e], Set.range e = D →
      ∀ b : SchemeAction G.toGrp Y, P Y b by
    exact H ⊤ X (𝟙 X.left) (by ext x; exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩) a
  intro D
  apply wellFounded_lt.induction D
  clear D
  intro D ih Y _ _ e _ he b
  rcases isEmpty_or_nonempty Y.left with hempty | hne
  · have : IsOpenImmersion Y.hom := inferInstance
    exact hsep Y b
  -- The canonical open is separated and nonempty.
  let V := stableSeparatedOpen Y.hom
  let U := openSubscheme (X := Y) V
  let j : U ⟶ Y := openSubschemeι V
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : LocallyOfFiniteType U.hom := inferInstanceAs (LocallyOfFiniteType (V.ι ≫ Y.hom))
  have : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (V.ι ≫ Y.hom))
  obtain ⟨hsepU, hdense, -⟩ := stableSeparatedOpen_spec _ _ Y.hom
  have : IsSeparated U.hom := hsepU
  have hV : (V : Set Y.left).Nonempty :=
    (hdense (QuasiCompact.compactSpace_of_compactSpace Y.hom)).nonempty
  -- Give the complement its reduced induced scheme structure.
  let F : Closeds Y.left := ⟨(V : Set Y.left)ᶜ, V.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal F
  let Z : Over (Spec (.of k)) := Over.mk (I.subschemeι ≫ Y.hom)
  let i : Z ⟶ Y := Over.homMk I.subschemeι rfl
  have : IsReduced Z.left := ReducedSubscheme.isReduced_vanishingIdeal_subscheme F
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : LocallyOfFiniteType Z.hom :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Y.hom))
  have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (I.subschemeι ≫ Y.hom))
  have hi : Set.range i.left = (V : Set Y.left)ᶜ :=
    ReducedSubscheme.range_subschemeι_vanishingIdeal F
  have hr : Set.range i.left = (Set.range j.left)ᶜ := by
    change Set.range i.left = (Set.range V.ι)ᶜ
    rw [Scheme.Opens.range_ι, hi]
  -- Restrict the action to both pieces.
  obtain ⟨hinv, hclosed⟩ := separatedCut k G.toGrp Y b
  let d : SchemeAction G.toGrp U := b.onInvariantOpen hinv
  have hj : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (x : T ⟶ U),
      d.act g x ≫ j = b.act g (x ≫ j) := fun _ g x => b.onInvariantOpen_act_comp hinv g x
  obtain ⟨c, hc⟩ := hclosed hG Z i hi
  let E : Closeds X.left := ⟨Set.range (i.left ≫ e), (i.left ≫ e).isClosedMap.isClosed_range⟩
  have hlt : E < D := by
    change Set.range (i.left ≫ e) ⊂ (D : Set X.left)
    rw [← he]
    exact smaller e i.left V hV hi
  exact hstep Y U Z j i b d c hr hj hc (twist_partition j i b d c hr hj hc)
    (hsep U d) (ih E hlt Z (i.left ≫ e) rfl c)

end Langlands.Ngo.Counting
