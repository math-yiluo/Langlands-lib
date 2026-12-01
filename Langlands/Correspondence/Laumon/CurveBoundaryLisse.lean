import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.BoundaryLisseOpen
import Langlands.Correspondence.Laumon.ConstantFieldTransport

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.WeilSheaf

section ConstantField

variable {k₀ k' : Type u} [Field k₀] [Field k'] [Finite k₀] [Finite k'] [Algebra k₀ k']
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] [Fact (ringChar k' ≠ l)]
  {C U : Scheme.{u}} [C.Over (Spec (.of k₀))] [C.Over (Spec (.of k'))]
  [U.Over (Spec (.of k₀))] [U.Over (Spec (.of k'))]
  [IsCurve (C ↘ Spec (.of k'))] [GeometricallyConnected (C ↘ Spec (.of k'))]
  [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k'))] [Smooth (C ↘ Spec (.of k'))]
  [LocallyOfFiniteType (C ↘ Spec (.of k₀))]
  (hcU : (U ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    U ↘ Spec (.of k₀))
  (hcC : (C ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    C ↘ Spec (.of k₀))
  {m : ℕ} (hm : Module.finrank k₀ k' = m + 1)
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of k₀))]
  [j.IsOver (Spec (.of k'))]

include hcU hcC hm in
/-- Let `C` be a smooth curve over a finite field `k₀` which is geometrically connected over a
finite extension `k'` of `k₀`, `j : U ⟶ C` a nonempty quasi-compact open, `F` a lisse Weil sheaf
on `U` relative to `k₀` and `x` a closed point of `C` outside `U`. Then the geometric stalk of
`j_* F` at `x` has dimension at most that of the geometric stalk of `F` at any closed point `y`
of `U`: this holds for the first piece of `F` relative to `k'`
(`Langlands.Henniart.Laumon.finrank_stalk_directImage_le_of_isLisse`), which has the same
geometric stalks as `F`, and so has its direct image as `j_* F`. -/
theorem finrank_stalk_directImage_le_of_isLisse_of_constantField {F : WeilSheaf k₀ l U}
    (hF : F.IsLisse) (y : U.finitePoints) (x : C.finitePoints) (hx : x.1 ∉ Set.range j.base) :
    Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier ≤
      Module.finrank (PadicAlgCl l) (F.stalk y).carrier := by
  have h := (finrank_stalk_directImage_le_of_isLisse j
    (isLisse_constantFieldFunctor hcU hm hF) y x hx).1
  rw [finrank_stalk_constantFieldFunctor hcU hm F y,
    finrank_stalk_directImage_constantFieldFunctor hcU hcC hm j F x] at h
  exact h

omit [GeometricallyConnected (C ↘ Spec (.of k'))] [IsIntegral C] [Nonempty U]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k'))] [Smooth (C ↘ Spec (.of k'))] in
include hcU hcC hm in
/-- An open `ι : W ⟶ C` over `k'` on which the direct image of the first piece of `F` is lisse
is an open over `k₀` on which `j_* F` is lisse
(`Langlands.Henniart.Laumon.isLisse_upperStar_directImage_of_constantFieldFunctor`). -/
theorem exists_isLisse_upperStar_directImage_of_constantField_aux {F : WeilSheaf k₀ l U}
    (x : C) {W : Scheme.{u}} [W.Over (Spec (.of k'))] (ι : W ⟶ C) [hι : IsOpenImmersion ι]
    [ι.IsOver (Spec (.of k'))] (hxW : x ∈ Set.range ι.base)
    (hWU : ∀ w, ι.base w ∈ Set.range j.base ∨ ι.base w = x)
    (hL : ((upperStar ι).obj ((directImage j).obj
      ((constantFieldFunctor hcU hm).obj F))).IsLisse) :
    ∃ (W' : Scheme.{u}) (_ : W'.Over (Spec (.of k₀))) (ι' : W' ⟶ C) (_ : IsOpenImmersion ι')
      (_ : ι'.IsOver (Spec (.of k₀))), x ∈ Set.range ι'.base ∧
      (∀ w, ι'.base w ∈ Set.range j.base ∨ ι'.base w = x) ∧
      ((upperStar ι').obj ((directImage j).obj F)).IsLisse := by
  let : W.Over (Spec (.of k₀)) :=
    ⟨(W ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k'))⟩
  have : ι.IsOver (Spec (.of k₀)) := ⟨by
    change ι ≫ C ↘ Spec (.of k₀) = (W ↘ Spec (.of k')) ≫ _
    rw [← hcC, ← Category.assoc, comp_over ι (Spec (.of k'))]⟩
  exact ⟨W, _, ι, hι, _, hxW, hWU,
    isLisse_upperStar_directImage_of_constantFieldFunctor hcU hcC rfl hm j ι F hL⟩

include hcU hcC hm in
/-- In the situation of
`Langlands.Henniart.Laumon.finrank_stalk_directImage_le_of_isLisse_of_constantField`, if the
two dimensions agree, then `j_* F` is lisse on an open `W` of `C` containing `x` and consisting
of points of `U` and `x`: this holds for the first piece of `F` relative to `k'`
(`Langlands.Henniart.Laumon.exists_isLisse_upperStar_directImage_of_finrank_eq`), and the
direct image of the first piece is lisse exactly where `j_* F` is. -/
theorem exists_isLisse_upperStar_directImage_of_finrank_eq_of_constantField
    {F : WeilSheaf k₀ l U} (hF : F.IsLisse) (y : U.finitePoints) (x : C.finitePoints)
    (hx : x.1 ∉ Set.range j.base)
    (heq : Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (F.stalk y).carrier) :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k₀))) (ι : W ⟶ C) (_ : IsOpenImmersion ι)
      (_ : ι.IsOver (Spec (.of k₀))), x.1 ∈ Set.range ι.base ∧
      (∀ w, ι.base w ∈ Set.range j.base ∨ ι.base w = x.1) ∧
      ((upperStar ι).obj ((directImage j).obj F)).IsLisse := by
  have heq' : Module.finrank (PadicAlgCl l)
      (((directImage j).obj ((constantFieldFunctor hcU hm).obj F)).stalk x).carrier =
        Module.finrank (PadicAlgCl l) (((constantFieldFunctor hcU hm).obj F).stalk y).carrier := by
    rw [finrank_stalk_constantFieldFunctor hcU hm F y,
      finrank_stalk_directImage_constantFieldFunctor hcU hcC hm j F x]
    exact heq
  obtain ⟨W, _, ι, _, _, hxW, hWU, hL⟩ := exists_isLisse_upperStar_directImage_of_finrank_eq j
    (isLisse_constantFieldFunctor hcU hm hF) y x hx heq'
  exact exists_isLisse_upperStar_directImage_of_constantField_aux hcU hcC hm j x.1 ι hxW hWU hL

end ConstantField

section Restriction

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {C U A U' : Scheme.{u}} [C.Over (Spec (.of k₀))] [U.Over (Spec (.of k₀))]
  [A.Over (Spec (.of k₀))] [U'.Over (Spec (.of k₀))]
  {j : U ⟶ C} {f : A ⟶ C} {j' : U' ⟶ A} {f' : U' ⟶ U}
  [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k₀))]
  [IsOpenImmersion f] [f.IsOver (Spec (.of k₀))]
  [IsOpenImmersion j'] [QuasiCompact j'] [j'.IsOver (Spec (.of k₀))]
  [IsOpenImmersion f'] [f'.IsOver (Spec (.of k₀))]
  [LocallyOfFiniteType (C ↘ Spec (.of k₀))] [LocallyOfFiniteType (A ↘ Spec (.of k₀))]

/-- Let `j' ≫ f = f' ≫ j` be a cartesian square of `k₀`-schemes, with `j : U ⟶ C` a
quasi-compact open immersion and `f : A ⟶ C` an open immersion, `F` a Weil sheaf on `U` and
`x_A` a closed point of `A` over the closed point `x` of `C`. If the geometric stalk of
`j'_* f'^* F` at `x_A` has dimension at most that of `f'^* F` at a closed point `y_A`, and
`j'_* f'^* F` is lisse on an open of `A` around `x_A` consisting of points of `U'` and `x_A`
when the two dimensions agree, then the same holds for `j_* F` at `x` and `F` at the image of
`y_A`: the restriction of `j_* F` to `A` is `j'_* f'^* F`
(`Langlands.Henniart.Laumon.upperStarDirectImageCarrierIsoOfIsPullback`). -/
theorem exists_finrank_stalk_directImage_le_of_isPullback (h : IsPullback j' f' f j)
    (F : WeilSheaf k₀ l U) (x : C.finitePoints) (xA : A.finitePoints) (hxA : f.base xA.1 = x.1)
    (yA : U'.finitePoints)
    (hle : Module.finrank (PadicAlgCl l)
        (((directImage j').obj ((upperStar f').obj F)).stalk xA).carrier ≤
      Module.finrank (PadicAlgCl l) (((upperStar f').obj F).stalk yA).carrier)
    (hW : Module.finrank (PadicAlgCl l)
        (((directImage j').obj ((upperStar f').obj F)).stalk xA).carrier =
      Module.finrank (PadicAlgCl l) (((upperStar f').obj F).stalk yA).carrier →
      ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k₀))) (ι : W ⟶ A) (_ : IsOpenImmersion ι)
        (_ : ι.IsOver (Spec (.of k₀))), xA.1 ∈ Set.range ι.base ∧
        (∀ w, ι.base w ∈ Set.range j'.base ∨ ι.base w = xA.1) ∧
        ((upperStar ι).obj ((directImage j').obj ((upperStar f').obj F))).IsLisse) :
    ∃ y : U.finitePoints,
      Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier ≤
          Module.finrank (PadicAlgCl l) (F.stalk y).carrier ∧
        (Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
            Module.finrank (PadicAlgCl l) (F.stalk y).carrier →
          ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k₀))) (ι : W ⟶ C) (_ : IsOpenImmersion ι)
            (_ : ι.IsOver (Spec (.of k₀))), x.1 ∈ Set.range ι.base ∧
            (∀ w, ι.base w ∈ Set.range j.base ∨ ι.base w = x.1) ∧
            ((upperStar ι).obj ((directImage j).obj F)).IsLisse) := by
  have h₁ : Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
      Module.finrank (PadicAlgCl l)
        (((directImage j').obj ((upperStar f').obj F)).stalk xA).carrier := by
    rw [← finrank_stalk_upperStar f ((directImage j).obj F) xA x hxA]
    exact finrank_stalk_eq_of_carrierIso (upperStarDirectImageCarrierIsoOfIsPullback h F) xA
  let y : U.finitePoints := WeilGroup.finitePointsMap f' yA
  have h₂ := finrank_stalk_upperStar f' F yA y rfl
  refine ⟨y, ?_, fun heq ↦ ?_⟩
  · rw [h₁, ← h₂]
    exact hle
  · obtain ⟨W, _, ι, _, _, hxW, hWU, hL⟩ := hW (by rw [← h₁, h₂]; exact heq)
    refine ⟨W, _, ι ≫ f, inferInstance, _, ?_, fun w ↦ ?_,
      isLisse_upperStar_comp_directImage_of_isPullback h F ι hL⟩
    · obtain ⟨w, hw⟩ := hxW
      exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, hxA]⟩
    · rcases hWU w with ⟨u, hu⟩ | hw
      · left
        refine ⟨f'.base u, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply]
      · right
        rw [Scheme.Hom.comp_apply, hw, hxA]

end Restriction

section General

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {C U : Scheme.{u}} [C.Over (Spec (.of k₀))] [U.Over (Spec (.of k₀))] [IsIntegral C]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k₀))] [LocallyOfFiniteType (C ↘ Spec (.of k₀))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of k₀))]

set_option backward.isDefEq.respectTransparency false in
/-- **Direct image of a lisse sheaf at a missing point of a curve.** Let `C` be a smooth integral
curve over a finite field `k₀`, `j : U ⟶ C` a nonempty quasi-compact open, `F` a lisse Weil sheaf
on `U` and `x` a closed point of `C` outside `U`. Then there is a closed point `y` of `U` such that
the geometric stalk of `j_* F` at `x` has dimension at most that of `F` at `y`, and if the two
dimensions agree, then `j_* F` is lisse on an open `W` of `C` containing `x` and consisting of
points of `U` and `x`.

An affine open `A = Spec R` of `C` around `x` is geometrically connected over its constant field
`k'` (`AlgebraicGeometry.exists_constantField_of_smooth`), and smooth of relative dimension one
over it (`Langlands.Henniart.Laumon.smoothOfRelativeDimension_of_comp_of_formallyUnramified`), so
the statement holds for `A`, the open `U ×_C A` of `A` and the restriction of `F`
(`Langlands.Henniart.Laumon.finrank_stalk_directImage_le_of_isLisse_of_constantField`,
`Langlands.Henniart.Laumon.exists_isLisse_upperStar_directImage_of_finrank_eq_of_constantField`),
hence for `C` (`Langlands.Henniart.Laumon.exists_finrank_stalk_directImage_le_of_isPullback`). -/
theorem exists_finrank_stalk_directImage_le_of_isLisse {F : WeilSheaf k₀ l U} (hF : F.IsLisse)
    (x : C.finitePoints) (hx : x.1 ∉ Set.range j.base) :
    ∃ y : U.finitePoints,
      Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier ≤
          Module.finrank (PadicAlgCl l) (F.stalk y).carrier ∧
        (Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
            Module.finrank (PadicAlgCl l) (F.stalk y).carrier →
          ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k₀))) (ι : W ⟶ C) (_ : IsOpenImmersion ι)
            (_ : ι.IsOver (Spec (.of k₀))), x.1 ∈ Set.range ι.base ∧
            (∀ w, ι.base w ∈ Set.range j.base ∨ ι.base w = x.1) ∧
            ((upperStar ι).obj ((directImage j).obj F)).IsLisse) := by
  classical
  obtain ⟨R, f, _, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := x.1) trivial
  -- the affine open `A = Spec R` around `x`, over `k₀`
  let _ : (Spec R).Over (Spec (.of k₀)) := ⟨f ≫ C ↘ Spec (.of k₀)⟩
  have : f.IsOver (Spec (.of k₀)) := ⟨rfl⟩
  have : Nonempty (Spec R) := ⟨a⟩
  have : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion f
  have : SmoothOfRelativeDimension 1 (Spec R ↘ Spec (.of k₀)) :=
    (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (f ≫ C ↘ Spec (.of k₀)))
  have : Smooth (Spec R ↘ Spec (.of k₀)) := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFiniteType (Spec R ↘ Spec (.of k₀)) :=
    inferInstanceAs (LocallyOfFiniteType (f ≫ C ↘ Spec (.of k₀)))
  -- its constant field `k'`
  obtain ⟨k', _, _, _, c, hc, hcs, hcg⟩ :=
    exists_constantField_of_smooth (Spec R ↘ Spec (.of k₀))
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank k₀ k' = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  have : Fact (ringChar k' ≠ l) := ⟨Algebra.ringChar_eq k₀ k' ▸ Fact.out⟩
  let _ : (Spec R).Over (Spec (.of k')) := ⟨c⟩
  have : SmoothOfRelativeDimension 1 (Spec R ↘ Spec (.of k')) := by
    have := Scheme.Hom.formallyUnramified_specMap_algebraMap k₀ k'
    have := Scheme.Hom.locallyOfFiniteType_specMap_algebraMap k₀ k'
    have : SmoothOfRelativeDimension 1
        (c ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k'))) := by
      rw [hc]
      infer_instance
    exact smoothOfRelativeDimension_of_comp_of_formallyUnramified c
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ k'))) 1
  have : Smooth (Spec R ↘ Spec (.of k')) := hcs
  have : GeometricallyConnected (Spec R ↘ Spec (.of k')) := hcg
  have : IsCurve (Spec R ↘ Spec (.of k')) :=
    { toLocallyOfFiniteType := inferInstance
      krullDim_le_one := by
        exact_mod_cast
          topologicalKrullDim_le_of_smoothOfRelativeDimension (Spec R ↘ Spec (.of k')) 1 }
  -- the open `U' = U ×_C A` of `A`
  let _ : (pullback j f).Over (Spec (.of k₀)) :=
    ⟨pullback.snd j f ≫ Spec R ↘ Spec (.of k₀)⟩
  let _ : (pullback j f).Over (Spec (.of k')) :=
    ⟨pullback.snd j f ≫ Spec R ↘ Spec (.of k')⟩
  have : (pullback.snd j f).IsOver (Spec (.of k₀)) := ⟨rfl⟩
  have : (pullback.snd j f).IsOver (Spec (.of k')) := ⟨rfl⟩
  have : (pullback.fst j f).IsOver (Spec (.of k₀)) := ⟨by
    change pullback.fst j f ≫ U ↘ Spec (.of k₀) = pullback.snd j f ≫ f ≫ C ↘ Spec (.of k₀)
    rw [← comp_over j (Spec (.of k₀)), ← Category.assoc, pullback.condition, Category.assoc]⟩
  have hcU : (pullback j f ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
      pullback j f ↘ Spec (.of k₀) := by
    change (pullback.snd j f ≫ c) ≫ _ = pullback.snd j f ≫ Spec R ↘ Spec (.of k₀)
    rw [Category.assoc, hc]
  have : Nonempty (pullback j f : Scheme.{u}) := by
    obtain ⟨u⟩ := ‹Nonempty U›
    obtain ⟨z, ⟨v, hv⟩, ⟨b, hb⟩⟩ := nonempty_preirreducible_inter j.isOpenEmbedding.isOpen_range
      f.isOpenEmbedding.isOpen_range ⟨j.base u, u, rfl⟩ ⟨f.base a, a, rfl⟩
    obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback v b (hv.trans hb.symm)
    exact ⟨p⟩
  have : LocallyOfFiniteType (pullback j f ↘ Spec (.of k₀)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd j f ≫ Spec R ↘ Spec (.of k₀)))
  -- closed points
  let xA : (Spec R).finitePoints := ⟨a, (f.mem_finitePoints_iff_of_isIso a).1 (ha ▸ x.2)⟩
  have hxA : xA.1 ∉ Set.range (pullback.snd j f).base := by
    rintro ⟨p, hp⟩
    refine hx ⟨(pullback.fst j f).base p, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hp]
    exact ha
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (X := (pullback j f : Scheme.{u}))
    Set.univ_nonempty
  let yA : (pullback j f).finitePoints :=
    ⟨y, by rw [(pullback j f ↘ Spec (.of k₀)).finitePoints_eq_closedPoints]; exact hy⟩
  have hF' : ((upperStar (pullback.fst j f)).obj F).IsLisse := hF.upperStar _
  exact exists_finrank_stalk_directImage_le_of_isPullback (IsPullback.of_hasPullback j f).flip F
    x xA ha yA
    (finrank_stalk_directImage_le_of_isLisse_of_constantField hcU hc hm (pullback.snd j f) hF'
      yA xA hxA)
    (exists_isLisse_upperStar_directImage_of_finrank_eq_of_constantField hcU hc hm
      (pullback.snd j f) hF' yA xA hxA)

end General

end Langlands.Henniart.Laumon
