import Langlands.Ngo.Counting.DegreeGeometric
import Langlands.Ngo.Counting.DegreeTwistsProof
import Langlands.Ngo.Counting.CompactConjugacyProof
import Langlands.Ngo.Counting.GeometricCountProof
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof

/-! # Geometric translation counts by extension of the ground field -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

universe u

namespace DegreeGeometric

section Geometry

variable {S T K L : Scheme.{u}} (b : T ⟶ S) (c : K ⟶ T) (d : L ⟶ S) (j : L ⟶ K)
    {G : GroupScheme S} {X : Over S}

private abbrev proj {A B : Scheme.{u}} (f : A ⟶ B) (U : Over B) :
    ((Over.pullback f).obj U).left ⟶ U.left :=
  pullback.fst U.hom f

private lemma doublePullback (X : Over S) :
    IsPullback (proj c ((Over.pullback b).obj X) ≫ proj b X)
      ((Over.pullback c).obj ((Over.pullback b).obj X)).hom X.hom (c ≫ b) :=
  (IsPullback.of_hasPullback ((Over.pullback b).obj X).hom c).paste_horiz
    (IsPullback.of_hasPullback X.hom b)

/-- Both geometric schemes are pullbacks of `X` along `c ≫ b`, using the
isomorphism `j` to identify the two geometric bases. -/
private lemma comparison (X : Over S) [IsIso j] (hj : d = j ≫ c ≫ b) :
    ∃ e : ((Over.pullback d).obj X).left ≅
        ((Over.pullback c).obj ((Over.pullback b).obj X)).left,
      e.hom ≫ ((Over.pullback c).obj ((Over.pullback b).obj X)).hom =
        ((Over.pullback d).obj X).hom ≫ j ∧
      e.hom ≫ proj c ((Over.pullback b).obj X) ≫ proj b X = proj d X := by
  have h : IsPullback d j (𝟙 S) (c ≫ b) := .of_vert_isIso ⟨by rw [Category.comp_id, hj]⟩
  have h' : IsPullback (proj d X) (((Over.pullback d).obj X).hom ≫ j) X.hom (c ≫ b) := by
    simpa only [Category.comp_id] using! (IsPullback.of_hasPullback X.hom d).paste_vert h
  have h'' := doublePullback b c X
  exact ⟨h'.isoIsPullback _ _ h'', h'.isoIsPullback_hom_snd _ _ h'',
    h'.isoIsPullback_hom_fst _ _ h''⟩

/-- The adjoint point, obtained by composing with the projection. -/
private abbrev down {A B : Scheme.{u}} (f : A ⟶ B) {Z : Over A} {U : Over B}
    (y : Z ⟶ (Over.pullback f).obj U) : (Over.map f).obj Z ⟶ U :=
  ((Over.mapPullbackAdj f).homEquiv Z U).symm y

private lemma down_left {A B : Scheme.{u}} (f : A ⟶ B) {Z : Over A} {U : Over B}
    (y : Z ⟶ (Over.pullback f).obj U) : (down f y).left = y.left ≫ proj f U := rfl

private lemma down_translation (a : SchemeAction G X) (p : Over.mk b ⟶ G.X) :
    down b (a.relativeTranslation b p) =
      a.act (SchemeAction.parameter b _ ≫ p) (down b (𝟙 ((Over.pullback b).obj X))) := by
  rw [← Category.id_comp (a.relativeTranslation b p)]
  exact a.relativeTranslation_apply b p _

private lemma down_act (a : SchemeAction G X)
    (a' : SchemeAction ((GroupScheme.baseChange b).obj G) ((Over.pullback b).obj X))
    (ha : a'.hom = Functor.LaxMonoidal.μ (Over.pullback b) G.X X ≫ (Over.pullback b).map a.hom)
    {Z : Over T} (g : Z ⟶ (Over.pullback b).obj G.X) (x : Z ⟶ (Over.pullback b).obj X) :
    down b (a'.act g x) = a.act (down b g) (down b x) := by
  unfold SchemeAction.act
  rw [ha]
  exact Lie.pullAction_apply b a g x

/-- The comparison intertwines translations by corresponding points, as
a scheme identity on the geometric fibres. -/
private lemma translation (hj : d = j ≫ c ≫ b) (a : SchemeAction G X)
    (a' : SchemeAction ((GroupScheme.baseChange b).obj G) ((Over.pullback b).obj X))
    (ha : a'.hom = Functor.LaxMonoidal.μ (Over.pullback b) G.X X ≫ (Over.pullback b).map a.hom)
    (e : ((Over.pullback d).obj X).left ≅
        ((Over.pullback c).obj ((Over.pullback b).obj X)).left)
    (he : e.hom ≫ ((Over.pullback c).obj ((Over.pullback b).obj X)).hom =
        ((Over.pullback d).obj X).hom ≫ j)
    (hx : e.hom ≫ proj c ((Over.pullback b).obj X) ≫ proj b X = proj d X)
    (p : Over.mk d ⟶ G.X) (q : Over.mk c ⟶ (Over.pullback b).obj G.X)
    (hp : p.left = j ≫ q.left ≫ proj b G.X) :
    (a.relativeTranslation d p).left ≫ e.hom = e.hom ≫ (a'.relativeTranslation c q).left := by
  let Y := (Over.pullback d).obj X
  let Z := (Over.pullback c).obj ((Over.pullback b).obj X)
  let D : (Over.map d).obj Y ⟶ (Over.map b).obj ((Over.map c).obj Z) :=
    Over.homMk e.hom (by
      change e.hom ≫ (Z.hom ≫ c) ≫ b = Y.hom ≫ d
      rw [Category.assoc Z.hom, ← Category.assoc e.hom, he, Category.assoc, ← hj])
  -- Compare the two arguments of the action on the universal point.
  have hg : SchemeAction.parameter d Y ≫ p =
      D ≫ down b (SchemeAction.parameter c Z ≫ q) := by
    apply Over.OverMorphism.ext
    change Y.hom ≫ p.left = e.hom ≫ (Z.hom ≫ q.left) ≫ proj b G.X
    rw [hp, Category.assoc, ← Category.assoc e.hom, he, Category.assoc]
  have hy : down d (𝟙 Y) = D ≫ down b (down c (𝟙 Z)) := by
    apply Over.OverMorphism.ext
    simp only [down_left, Over.comp_left, Over.id_left, Category.id_comp]
    exact hx.symm
  have ht : down d (a.relativeTranslation d p) =
      D ≫ down b (down c (a'.relativeTranslation c q)) := by
    erw [down_translation, down_translation c a' q, down_act b a a' ha, a.naturality, ← hg, ← hy]
  apply (doublePullback b c X).hom_ext
  · rw [Category.assoc, hx, Category.assoc]
    have hh := congrArg (fun v ↦ v.left) ht
    simp only [down_left, Over.comp_left, Category.assoc] at hh
    exact hh
  · rw [Category.assoc, he, ← Category.assoc, Over.w, Category.assoc, Over.w, he]

end Geometry

section Fields

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

local notation "B" => Spec.algebraMap k E
local notation "C" => Spec.algebraMap E (AlgebraicClosure E)
local notation "D" => Spec.algebraMap k (AlgebraicClosure k)
local notation "XE" => Functor.obj (Over.pullback B)
local notation "Y" => Functor.obj (Over.pullback D)
local notation "Z" => Functor.obj (Over.pullback C)

private lemma overBase (s : AlgebraicClosure E ≃+* AlgebraicClosure k)
    (hs : ∀ t : k, s (algebraMap E (AlgebraicClosure E) (algebraMap k E t)) =
      algebraMap k (AlgebraicClosure k) t) :
    D = Spec.map (CommRingCat.ofHom s.toRingHom) ≫ C ≫ B := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun t ↦ (hs t).symm))

variable [Finite k] [Finite E]

private lemma frobenius (X : Over (Spec (.of k)))
    (j : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of (AlgebraicClosure E)))
    (e : (Y X).left ≅ (Z (XE X)).left)
    (he : e.hom ≫ (Z (XE X)).hom = (Y X).hom ≫ j)
    (hx : e.hom ≫ proj C (XE X) ≫ proj B X = proj D X) :
    (frobeniusIterate (baseChangeModelFrobenius (AlgebraicClosure k) X 1 (Iso.refl X).hom)
      (Module.finrank k E)).left ≫ e.hom =
      e.hom ≫ (baseChangeModelFrobenius (AlgebraicClosure E) (XE X) 1 (Iso.refl _).hom).left := by
  let n := Module.finrank k E
  have hf : (frobeniusIterate (overFrobenius X) n).left.IsFrobenius (Nat.card E) := by
    rw [Module.natCard_eq_pow_finrank (K := k)]
    exact isFrobenius_frobeniusIterate_overFrobenius_left X n
  -- Naturality of the same absolute power map on the two models.
  have hp := (isFrobenius_overFrobenius_left (XE X)).comp_eq_comp (XE X).hom hf (proj B X)
  rw [Iso.refl_hom, ← modelFrobenius_id, Iso.refl_hom]
  apply (doublePullback B C X).hom_ext
  · rw [Category.assoc, hx, Category.assoc, ← Category.assoc _ (proj C (XE X)),
      show proj D X = geometricBaseChangeProj (Ω := AlgebraicClosure k) X from rfl,
      show proj C (XE X) = geometricBaseChangeProj (Ω := AlgebraicClosure E) (XE X) from rfl,
      modelFrobenius_left_comp_proj, modelFrobenius_left_comp_proj,
      Category.id_comp, Category.id_comp, frobeniusIterate_one, Category.assoc, ← hp,
      ← Category.assoc _ (proj B X), ← Category.assoc]
    exact (hx =≫ _).symm
  · rw [Category.assoc, he, ← Category.assoc, Over.w, Category.assoc, Over.w, he]

end Fields

private lemma compact_iterate (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {X : Over (Spec (.of K))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (f : X ⟶ X) [IsProper f.left] (i : ℤ) (n : ℕ) :
    compactMap ℓ i (frobeniusIterate f n) = compactMap ℓ i f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (geometricCompact ℓ K X).2.2.1 i
  | succ n ih =>
    rw [pow_succ', ← ih]
    have h := ((geometricCompact ℓ K X).2.2.2 X (frobeniusIterate f n)).2 X f i
    simpa only [frobeniusIterate_succ] using! h

private lemma trace_product {R M N : Type*} [Field R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (t : M ≃ₗ[R] N) {A F : Module.End R M} {A' F' : Module.End R N}
    (ha : ∀ v, t (A v) = A' (t v)) (hf : ∀ v, t (F v) = F' (t v)) :
    LinearMap.trace R M (A * F) = LinearMap.trace R N (A' * F') := by
  rw [← LinearMap.trace_conj' (A * F) t]
  congr 1
  ext v
  rw [LinearEquiv.conj_apply_apply, Module.End.mul_apply, ha, hf,
    LinearEquiv.apply_symm_apply, Module.End.mul_apply]

private lemma char_eq (k E : Type u) [Field k] [Field E] [Algebra k E] :
    ringChar k = ringChar E := by
  rw [ringChar.eq_iff, (algebraMap k E).charP_iff_charP]
  exact ringChar.charP E

private lemma count_extension (htw : DegreeTwistsStatement.{u}) (hco : CompactConjugacyStatement.{u})
    (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : SchemeAction G.toGrp X) (p : geometricPoints k G)
    (E : Type u) [Field E] [Algebra k E] [Finite E] :
    letI := geometricAction k G a
    let τ : Equiv.Perm _ := pointFrobenius k X
    let n := Module.finrank k E
    Finite (FixedTwist p (τ ^ n)) ∧
    (Nat.card (FixedTwist p (τ ^ n)) : PadicAlgCl ℓ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
        (compactTranslation ℓ k G a i p⁻¹ * compactFrobenius ℓ X i ^ n) := by
  let := geometricAction k G a
  intro τ n
  let b := Spec.algebraMap k E
  let c := Spec.algebraMap E (AlgebraicClosure E)
  let d := Spec.algebraMap k (AlgebraicClosure k)
  let GE := (CommGroupScheme.baseChange b).obj G
  let XE := (Over.pullback b).obj X
  have : LocallyOfFiniteType GE.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom b))
  have : QuasiCompact GE.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom b))
  have : LocallyOfFiniteType XE.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom b))
  have : QuasiCompact XE.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom b))
  have : IsSeparated XE.hom := inferInstanceAs (IsSeparated (pullback.snd X.hom b))
  have : Fact (ringChar E).Prime := by rw [← char_eq k E]; infer_instance
  have : Fact (ringChar E ≠ ℓ) := by rw [← char_eq k E]; infer_instance
  have : Fact (ringChar (AlgebraicClosure E)).Prime := by
    rw [← char_eq E (AlgebraicClosure E)]; infer_instance
  have : Fact (ringChar (AlgebraicClosure E) ≠ ℓ) := by
    rw [← char_eq E (AlgebraicClosure E)]; infer_instance
  obtain ⟨s,aE,f,r,hs,ha,hf,-,hr,-,hF,-⟩ := htw k G X a E
  let := geometricAction E GE aE
  let q := f.symm p
  have hq : f q = p := f.apply_symm_apply p
  -- Only the point and action comparisons are needed for the fixed sets.
  let eqv : FixedTwist q (pointFrobenius E XE) ≃ FixedTwist p (τ ^ n) := by
    refine Equiv.subtypeEquiv r ?_
    intro x
    rw [← r.injective.eq_iff, hr, hq, hF]
  obtain ⟨hfin, hcount⟩ := geometricCount ℓ E GE XE aE q
  refine ⟨Finite.of_equiv _ eqv, (congrArg Nat.cast (Nat.card_congr eqv).symm).trans
    (hcount.trans ?_)⟩
  let j := Spec.map (CommRingCat.ofHom s.toRingHom)
  have : IsIso j := by unfold j; infer_instance
  have hj : d = j ≫ c ≫ b := overBase s hs
  obtain ⟨e,he,hx⟩ := comparison b c d j X hj
  have hp : (p⁻¹).left = j ≫ (q⁻¹).left ≫ proj b G.X := by
    rw [← hq, ← map_inv]
    exact hf _
  -- On cohomology we need actual commuting squares for both endomorphisms.
  have ht := translation b c d j hj a aE ha e he hx p⁻¹ q⁻¹ hp
  have hφ := frobenius (E := E) X j e he hx
  apply finsum_congr
  intro i
  obtain ⟨t,ht'⟩ := hco ℓ (AlgebraicClosure E) (AlgebraicClosure k) s
    ((geometricBaseChange E (AlgebraicClosure E)).obj XE)
    ((geometricBaseChange k (AlgebraicClosure k)).obj X) e he i
  apply congrArg ((i.negOnePow : ℤ) • ·)
  apply trace_product t
  · exact ht' (geometricTranslation E GE aE q⁻¹).hom (geometricTranslation k G a p⁻¹).hom ht
  · have h := ht' (baseChangeModelFrobenius (AlgebraicClosure E) XE 1 (Iso.refl _).hom)
        (frobeniusIterate (baseChangeModelFrobenius (AlgebraicClosure k) X 1 (Iso.refl X).hom) n) hφ
    rw [compact_iterate] at h
    exact h

end DegreeGeometric

/-- Count geometric twists for every positive Frobenius power. -/
theorem degreeGeometric : DegreeGeometricStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ G _ _ X _ _ _ a p n hn
  have : Finite (FiniteField.galoisExtension k n) := Module.finite_of_finite k
  have h := DegreeGeometric.count_extension degreeTwists compactConjugacy ℓ k G X a p
    (FiniteField.galoisExtension k n)
  simpa only [FiniteField.finrank_galoisExtension k n hn.ne'] using h

end Langlands.Ngo.Counting
