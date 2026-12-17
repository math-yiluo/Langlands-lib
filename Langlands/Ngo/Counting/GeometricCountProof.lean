import Langlands.Ngo.Counting.CompactCopies
import Langlands.Ngo.Counting.TranslationCopies
import Langlands.Ngo.Counting.TranslationCover
import Langlands.Ngo.Counting.TranslationPoints
import Langlands.Ngo.Counting.CompactModelCountProof
import WeilConjectures.TraceFormula.FrobeniusFixedPointsFinite

/-! # Counting points fixed by twisted geometric Frobenius -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

universe u

namespace TranslationModel

section Copies

variable {L : Type u} [Field L] {X Y : Over (Spec (.of L))}
  {I : Type u} (j : I → (X ⟶ Y))
  (hj : Function.Bijective fun tx : I × RationalPoint X ↦ tx.2 ≫ j tx.1)
  (f : X ⟶ X) (g : Y ⟶ Y) (he : ∀ t, j t ≫ g = f ≫ j t)

private abbrev Fix {V : Over (Spec (.of L))} (h : V ⟶ V) :=
  {x : RationalPoint V // x ≫ h = x}

include hj he in
private def fixedEquiv : I × Fix f ≃ Fix g := by
  let F : I × Fix f → Fix g := fun ⟨t,x⟩ ↦ ⟨x.val ≫ j t, by
    rw [Category.assoc, he, ← Category.assoc, x.property]⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro ⟨s,x⟩ ⟨t,y⟩ h
    have hh : (s,x.val) = (t,y.val) := hj.1 (congrArg Subtype.val h)
    have hs := congrArg Prod.fst hh
    have hxy := congrArg Prod.snd hh
    exact Prod.ext hs (Subtype.ext hxy)
  · rintro ⟨y,hy⟩
    obtain ⟨⟨t,x⟩,rfl⟩ := hj.2 y
    change (x ≫ j t) ≫ g = x ≫ j t at hy
    rw [Category.assoc, he, ← Category.assoc] at hy
    have hh : (t,x ≫ f) = (t,x) := hj.1 hy
    exact ⟨(t,⟨x,congrArg Prod.snd hh⟩), rfl⟩

variable [IsAlgClosed L] [Fintype I] [Nonempty I]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [∀ t, IsOpenImmersion (j t).left] [∀ t, IsClosedImmersion (j t).left]
  [IsProper f.left] [IsProper g.left]

include hj he in
private lemma count_copies (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar L).Prime]
    [Fact (ringChar L ≠ ℓ)] [Finite (Fix g)]
    (h : compactTrace ℓ g = (Nat.card (Fix g) : PadicAlgCl ℓ)) :
    Finite (Fix f) ∧ compactTrace ℓ f = (Nat.card (Fix f) : PadicAlgCl ℓ) := by
  let e := fixedEquiv j hj f g he
  obtain ⟨t⟩ := ‹Nonempty I›
  refine ⟨Finite.of_injective (fun x ↦ e (t,x)) (fun x y hxy ↦
    congrArg Prod.snd (e.injective hxy)), ?_⟩
  obtain ⟨hd,hc⟩ := disjoint_cover_of_bijective j hj
  rw [compactTrace_copies ℓ j hd hc f g he, ← Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := I), Nat.cast_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h

end Copies

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

local notation "K" => AlgebraicClosure k
local notation "B" => geometricBaseChange k (AlgebraicClosure k)

private lemma count_model (e : Y ≅ Y) (hp : ∃ m > 0, e.pow m = Iso.refl Y)
    {I : Type u} [Fintype I] [Nonempty I] (j : I → ((B).obj X ⟶ (B).obj Y))
    [∀ t, IsOpenImmersion (j t).left] [∀ t, IsClosedImmersion (j t).left]
    (hj : Function.Bijective fun tx : I × RationalPoint ((B).obj X) ↦ tx.2 ≫ j tx.1)
    (f : (B).obj X ⟶ (B).obj X) [IsProper f.left]
    (he : ∀ t, j t ≫ baseChangeModelFrobenius K Y 1 e.hom = f ≫ j t) :
    Finite (Fix f) ∧ compactTrace ℓ f = (Nat.card (Fix f) : PadicAlgCl ℓ) := by
  have eqv : frobeniusFixedPoints e 1 ≃ Fix (baseChangeModelFrobenius K Y 1 e.hom) := by
    simpa only [zero_add, Iso.pow_one] using frobeniusFixedPointsEquiv e 0
  have hf : Finite (frobeniusFixedPoints e 1) := by
    obtain ⟨m,hm,heq⟩ := hp
    exact finite_frobeniusFixedPoints_of_pow_eq_refl e ⟨m-1, by
      rwa [Nat.sub_add_cancel hm]⟩ 0
  have := Finite.of_equiv _ eqv
  exact count_copies j hj f _ he ℓ ((compactModelCount ℓ k Y e hp).trans
    (congrArg Nat.cast (Nat.card_congr eqv)))

variable (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
  [QuasiCompact G.X.hom] (a : SchemeAction G.toGrp X)

local instance proper_comp {L : Type u} [Field L] {V : Over (Spec (.of L))}
    (f g : V ⟶ V) [IsProper f.left] [IsProper g.left] : IsProper (f ≫ g).left := by
  rw [Over.comp_left]
  infer_instance

private lemma count_translation {E : Type u} [Field E] [Algebra k E] [Finite E]
    (b : ringTest k K ⟶ ringTest k E) (q : ringTest k E ⟶ G.X) :
    let f := (geometricTranslation k G a (b ≫ q)).hom ≫ baseChangeModelFrobenius K X 1 (Iso.refl X).hom
    letI : IsProper f.left := proper_comp (geometricTranslation k G a (b ≫ q)).hom
      (baseChangeModelFrobenius K X 1 (Iso.refl X).hom)
    Finite (Fix f) ∧ compactTrace ℓ f = (Nat.card (Fix f) : PadicAlgCl ℓ) := by
  let P := ringTest k E
  let d := Spec.algebraMap k K
  have : IsFinite P.hom := finite_parameter
  have : Etale P.hom := etale_parameter
  have : IsIso (overFrobenius P) := parameter_iso
  have : IsFinite (prod.fst : X ⨯ P ⟶ X).left := finite_fst
  have hy := Over.w (prod.fst : X ⨯ P ⟶ X)
  have : LocallyOfFiniteType (X ⨯ P).hom := by rw [← hy]; infer_instance
  have : QuasiCompact (X ⨯ P).hom := by rw [← hy]; infer_instance
  have : IsSeparated (X ⨯ P).hom := by rw [← hy]; infer_instance
  have : Finite (P ⟶ G.X) := finite_points
  have : Finite (P ⟶ P) := finite_points
  have : Finite (Over.mk d ⟶ P) := Finite.of_equiv (E →ₐ[k] K) (affineRingPointEquiv k E K).symm
  let := Fintype.ofFinite (Over.mk d ⟶ P)
  have : Nonempty (Over.mk d ⟶ P) := ⟨b⟩
  have : IsIso (SchemeAction.parameter d (point K)) := by
    have : IsIso ((Over.forget _).map (SchemeAction.parameter d (point K))) :=
      inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
    exact isIso_of_reflects_iso _ (Over.forget _)
  choose n hn using (fun t : Over.mk d ⟶ P ↦ transitive b t)
  let j := fun t ↦ copy d b a q (n t)
  have ho (t) : IsOpenImmersion (j t).left := (copy_clopen d b a q (n t)).1
  have hc (t) : IsClosedImmersion (j t).left := (copy_clopen d b a q (n t)).2
  refine count_model ℓ (shift a q) (shift_periodic a q) j
    (copies_bijective d b a q (Z := point K) n hn) _ ?_
  intro t
  rw [baseChangeModelFrobenius, baseChangeModelFrobenius, frobeniusIterate_one,
    frobeniusIterate_one, Iso.refl_hom, Category.id_comp]
  exact copy_comm d b a q (n t)

end TranslationModel

open TranslationModel

/-- The geometric translation count, with geometric Frobenius on points. -/
theorem geometricCount : GeometricCountStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ G _ _ X _ _ _ a p
  let := geometricAction k G a
  obtain ⟨m,q,hq⟩ := rationalize (X := G.X) p⁻¹
  have : Finite (FiniteField.galoisExtension k (m+1)) := Module.finite_of_finite k
  have h := count_translation ℓ G a
    (ringTestMap k (FiniteField.galoisExtension.liftAlgebraicClosure k (m+1))) q
  erw [hq] at h
  let e := twistEquiv k G X a p
  refine ⟨?_, ?_⟩
  · have : Finite {x : RationalPoint ((geometricBaseChange k (AlgebraicClosure k)).obj X) //
        x ≫ ((geometricTranslation k G a p⁻¹).hom ≫
          baseChangeModelFrobenius (AlgebraicClosure k) X 1 (𝟙 X)) = x} := h.1
    exact Finite.of_equiv _ e.symm
  refine (congrArg Nat.cast (Nat.card_congr e)).trans (h.2.symm.trans ?_)
  unfold compactTrace compactTranslation compactFrobenius
  apply finsum_congr
  intro i
  erw [(geometricCompact ℓ (AlgebraicClosure k) _).2.2.2 _
    (baseChangeModelFrobenius (AlgebraicClosure k) X 1 (Iso.refl X).hom) |>.2 _
      (geometricTranslation k G a p⁻¹).hom i]
  rfl

end Langlands.Ngo.Counting
