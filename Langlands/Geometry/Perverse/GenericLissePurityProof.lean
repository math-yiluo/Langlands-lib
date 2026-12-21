import Langlands.Geometry.Perverse.GenericLissePurity
import WeilConjectures.WeilSheaf.UpperStarExact
import WeilConjectures.WeilSheaf.StalkUpperStar

/-! # Generic purity by induction on a mixed filtration -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.WeilSheaf
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

private lemma lisseOnSmallerOpen {k : Type u} [Field k] [Finite k]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {U V : X.Opens} (h : V ≤ U) {A : WeilSheaf k ℓ X} (hl : ((upperStar U.ι).obj A).IsLisse) :
    ((upperStar V.ι).obj A).IsLisse := by
  have : (X.homOfLE h).IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over U.ι, Scheme.homOfLE_ι_assoc, comp_over V.ι]⟩
  apply (isLisse_upperStar_congr (X.homOfLE_ι h) A).mp
  exact (isLisse_upperStar_comp_iff _ U.ι A).mpr (hl.upperStar _)

private lemma dichotomy {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [Preadditive D] [HasZeroObject D] {S : ShortComplex C}
    (P : C ⥤ D) [P.PreservesZeroMorphisms] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (hs₀ : S.ShortExact) {L : D} (e : P.obj S.X₂ ≅ L)
    (h : ∀ f : P.obj S.X₁ ⟶ L, Mono f → IsZero (P.obj S.X₁) ∨ IsIso f) :
    Nonempty (P.obj S.X₁ ≅ L) ∨ ∃ f : L ⟶ P.obj S.X₃, Mono f := by
  have hs := hs₀.map_of_exact P
  have : Mono (P.map S.f) := hs.mono_f
  rcases h (P.map S.f ≫ e.hom) inferInstance with hz | he
  · have : Mono (P.map S.g) := ((S.map P).exact_iff_mono (hz.eq_of_src _ _)).mp hs.exact
    exact Or.inr ⟨e.inv ≫ P.map S.g, inferInstance⟩
  · exact Or.inl ⟨asIso (P.map S.f ≫ e.hom)⟩

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

-- Keeping the functors explicit avoids reducing the construction of pullback
-- when comparing presentations of the restriction on a variable open.
variable (P : ∀ V : X.Opens, WeilSheaf k ℓ X ⥤ WeilSheaf k ℓ V)

private def pureOnOpen (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (F : WeilSheaf k ℓ X) : Prop :=
  ∃ U : X.Opens, Dense (U : Set X) ∧ ∀ V : X.Opens, V ≤ U →
    ∀ (L : WeilSheaf k ℓ V), ((P V).obj F ≅ L) →
      L.IsIrreducibleLisse → ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] in
private lemma pureOnOpenOfZero (hp : ∀ V, P V = upperStar V.ι) (A : WeilSheaf k ℓ X)
    (hz : IsZero A) : pureOnOpen P ι w A := by
  refine ⟨⊤, by simp, fun V _ L e hi ↦ ?_⟩
  have : (P V).PreservesZeroMorphisms := by rw [hp]; infer_instance
  exact (hi.2.1 (((P V).map_isZero hz).of_iso e.symm)).elim

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] in
private lemma pureSubobjectOfPullback {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    {G : WeilSheaf k ℓ X} (h : isPunctuallyPureOfWeightLE ι w G)
    {L : WeilSheaf k ℓ Y} (g : L ⟶ (upperStar f).obj G) [Mono g] :
    ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v := by
  obtain ⟨v, hv, hp⟩ := h
  exact ⟨v, hv, (IsPunctuallyPureOfWeight.upperStar hp f).of_mono g⟩

private lemma pullDichotomy {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    {S : ShortComplex (WeilSheaf k ℓ X)} (hs : S.ShortExact)
    {L : WeilSheaf k ℓ Y} (e : (upperStar f).obj S.X₂ ≅ L)
    (hA : ((upperStar f).obj S.X₁).IsLisse) (hi : L.IsIrreducibleLisse) :
    Nonempty ((upperStar f).obj S.X₁ ≅ L) ∨ ∃ g : L ⟶ (upperStar f).obj S.X₃, Mono g :=
  dichotomy (S := S) (upperStar f) hs e (fun g hg ↦ hi.2.2 _ g hg hA)

private lemma purePullback {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    {S : ShortComplex (WeilSheaf k ℓ X)} (hs : S.ShortExact)
    (hQ : isPunctuallyPureOfWeightLE ι w S.X₃) {L : WeilSheaf k ℓ Y}
    (e : (upperStar f).obj S.X₂ ≅ L) (hA : ((upperStar f).obj S.X₁).IsLisse)
    (hi : L.IsIrreducibleLisse)
    (ih : ((upperStar f).obj S.X₁ ≅ L) → ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v) :
    ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v :=
  (pullDichotomy f hs e hA hi).elim (fun hh ↦ hh.elim ih)
    (fun hh ↦ hh.elim fun g _ ↦ pureSubobjectOfPullback f hQ g)

private lemma purePullbackOpen (S : ShortComplex (WeilSheaf k ℓ X)) (hs : S.ShortExact)
    (hQ : isPunctuallyPureOfWeightLE ι w S.X₃) (V : X.Opens)
    (hA : ((upperStar V.ι).obj S.X₁).IsLisse)
    (ih : ∀ L : WeilSheaf k ℓ V, ((upperStar V.ι).obj S.X₁ ≅ L) →
      L.IsIrreducibleLisse → ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v)
    (L : WeilSheaf k ℓ V) (e : (upperStar V.ι).obj S.X₂ ≅ L) (hi : L.IsIrreducibleLisse) :
    ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v := by
  have : LocallyOfFiniteType ((V : Scheme.{u}) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X ↘ Spec (.of k)))
  exact purePullback V.ι hs hQ e hA hi (fun e' ↦ ih L e' hi)

private lemma pureStep (S : ShortComplex (WeilSheaf k ℓ X)) (hs : S.ShortExact)
    (hQ : isPunctuallyPureOfWeightLE ι w S.X₃) (V : X.Opens)
    (hA : ((upperStar V.ι).obj S.X₁).IsLisse) (R : WeilSheaf k ℓ X ⥤ WeilSheaf k ℓ V)
    (hr : R = upperStar V.ι)
    (ih : ∀ L : WeilSheaf k ℓ V, (R.obj S.X₁ ≅ L) →
      L.IsIrreducibleLisse → ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v) :
    ∀ L : WeilSheaf k ℓ V, (R.obj S.X₂ ≅ L) →
      L.IsIrreducibleLisse → ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v := by
  subst R
  exact purePullbackOpen S hs hQ V hA ih

private lemma pureOnOpenOfShortExact [QuasiCompact (X ↘ Spec (.of k))] [IsReduced X]
    (hp : ∀ V, P V = upperStar V.ι)
    (S : ShortComplex (WeilSheaf k ℓ X)) (hs : S.ShortExact) (ih : pureOnOpen P ι w S.X₁)
    (hQ : (isPunctuallyPureOfWeightLE ι w) S.X₃) : pureOnOpen P ι w S.X₂ := by
  refine Exists.elim ih fun U hu ↦ ?_
  refine Exists.elim (exists_dense_isLisse_upperStar S.X₁) fun W hw ↦ ?_
  exact ⟨U ⊓ W, hu.1.inter_of_isOpen_left hw.1 U.isOpen, fun V hV ↦
    pureStep S hs hQ V (lisseOnSmallerOpen (hV.trans inf_le_right) hw.2) (P V) (hp V)
      (hu.2 V (hV.trans inf_le_left))⟩

private lemma ofFiltration {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) (Q : C → Prop)
    (hz : ∀ A, IsZero A → Q A)
    (he : ∀ S : ShortComplex C, S.ShortExact → Q S.X₁ → P S.X₃ → Q S.X₂)
    {F : C} (hf : P.filtrationClosure F) : Q F := by
  induction hf with
  | of_isZero h => exact hz _ h
  | of_mono i _ hQ ih =>
    have hs : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      .mk' (ShortComplex.cokernelSequence_exact i) inferInstance inferInstance
    exact he _ hs ih hQ

private lemma genericBound [QuasiCompact (X ↘ Spec (.of k))] [IsReduced X]
    (F : WeilSheaf k ℓ X) (h : F.IsMixedOfWeightsAtMost ι w) (hp : ∀ V, P V = upperStar V.ι) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ ∀ V : X.Opens, V ≤ U →
      ∀ (L : WeilSheaf k ℓ V), ((P V).obj F ≅ L) →
        L.IsIrreducibleLisse → ∃ v ≤ w, L.IsPunctuallyPureOfWeight ι v := by
  refine ofFiltration (C := WeilSheaf k ℓ X) (isPunctuallyPureOfWeightLE ι w)
    (pureOnOpen P ι w) ?_ ?_ (isMixedOfWeightsAtMost_iff_filtrationClosure.mp h)
  · exact pureOnOpenOfZero P hp
  · exact pureOnOpenOfShortExact P hp

/-- Purity of irreducible lisse restrictions after a single generic shrinking. -/
theorem genericLissePurity : GenericLissePurityStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ _ F w h
  refine genericBound _ F h ?_
  intro V
  rfl

end Langlands.Geometry.Perverse
