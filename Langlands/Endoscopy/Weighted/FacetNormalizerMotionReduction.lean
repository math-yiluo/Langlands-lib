import Langlands.Endoscopy.Weighted.FacetMotionCocharacters

/-! # Reduction of paired motion to transfer at a single tame pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- Transfer at just one prescribed move with tame endpoints and fixed
 displacement. The partner must also match the action on the cocharacters of
 the split apartment. -/
def TameNormalizerMotionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {W : Words I} {t : Transport R k} {t₀ : Transport R₀ k} {h : R ⊆ R₀}
    {C : Chart R P} {C₀ : Chart R₀ P} {E : Chart R P'} {E₀ : Chart R₀ P'}
    {j : C.G ⟶ C₀.G} {j' : E.G ⟶ E₀.G},
    t₀.Restricts t h →
    C.Realizes t → E.Realizes t → C₀.Realizes t₀ → E₀.Realizes t₀ →
    C.NormalizedBy W → E.NormalizedBy W → C₀.NormalizedBy W → E₀.NormalizedBy W →
    C₀.Restricts C h j → E₀.Restricts E h j' →
    C.MaxApartment → E.MaxApartment → C₀.MaxApartment → E₀.MaxApartment →
  ∀ (f : C.Coordinates) (f₀ : C₀.Coordinates) (b : E.Coordinates) (b₀ : E₀.Coordinates)
    (m : rationalPoints C.G), C.NormalizesSplitTorus m →

  ∀ (v w : ToralPoint D ℚ), t₀.Position v → t₀.Position w →
    TamePoint (ringChar k) v → TamePoint (ringChar k) w → t₀.FixedDirection (w - v) →
    C.Carries v w m → C₀.Carries v w (rationalPoints.map j m) →
  ∃ m' : rationalPoints E.G, E.NormalizesSplitTorus m' ∧ C.MatchingCocharacters E t m m' ∧
    E.Carries v w m' ∧ E₀.Carries v w (rationalPoints.map j' m') ∧
    f.MatchesMotion b v w m m' ∧
    f₀.MatchesMotion b₀ v w (rationalPoints.map j m) (rationalPoints.map j' m')

section

variable {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
  {N : ℕ} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {F' : Type u'} [Field F'] [ValuativeRel F']
  [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {W : Words I} {t : Transport R k} {t₀ : Transport R₀ k} {h : R ⊆ R₀}
  {C : Chart R P} {C₀ : Chart R₀ P} {E : Chart R P'} {E₀ : Chart R₀ P'}
  {j : C.G ⟶ C₀.G} {j' : E.G ⟶ E₀.G}

/-- One ambient move gives a single partner working at every pair of
positions in either chart. -/
theorem pairedMotion_of_move (hT : FacetTameRepresentativeStatement.{i,x,y,r,u})
    (hExt : FacetExtensionStatement.{i,x,y,r,u})
    (hPair : TameNormalizerMotionStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hs : t₀.Restricts t h)
    (ht : C.Realizes t) (ht' : E.Realizes t) (ht₀ : C₀.Realizes t₀) (ht₀' : E₀.Realizes t₀)
    (hn : C.NormalizedBy W) (hn' : E.NormalizedBy W)
    (hn₀ : C₀.NormalizedBy W) (hn₀' : E₀.NormalizedBy W)
    (hj : C₀.Restricts C h j) (hj' : E₀.Restricts E h j')
    (ha : C.MaxApartment) (ha' : E.MaxApartment) (ha₀ : C₀.MaxApartment) (ha₀' : E₀.MaxApartment)
    (f : C.Coordinates) (f₀ : C₀.Coordinates) (b : E.Coordinates) (b₀ : E₀.Coordinates)
    (m : rationalPoints C.G) (hm : C.NormalizesSplitTorus m)
    (v w : ToralPoint D ℚ) (hv : t₀.Position v) (hw : t₀.Position w)
    (hg : C₀.Carries v w (rationalPoints.map j m)) :
    ∃ m' : rationalPoints E.G, E.NormalizesSplitTorus m' ∧
      (∀ v w, t.Position v → t.Position w → C.Carries v w m →
        E.Carries v w m' ∧ f.MatchesMotion b v w m m') ∧
      (∀ v w, t₀.Position v → t₀.Position w → C₀.Carries v w (rationalPoints.map j m) →
        E₀.Carries v w (rationalPoints.map j' m') ∧
        f₀.MatchesMotion b₀ v w (rationalPoints.map j m) (rationalPoints.map j' m')) := by
  obtain ⟨v₁, w₁, hv₁, hw₁, hg₁, hvr, hwr⟩ := hg.exists_tame_move ht₀ hp hr hv hw
    (hm.moves_direction_map ht hs hj)
  obtain ⟨v₂, w₂, hv₂, hw₂, hg₂, hvT, hwT, hd⟩ :=
    hg₁.tame_representatives ht₀ hp hr hT hv₁ hw₁ hvr hwr
  have hgm := (hExt hp hr W t₀ hn₀ ht₀ h j hj v₂ w₂ hv₂ hw₂ m).mp hg₂
  obtain ⟨m', hm', hc, hgm', hg₂', he, he₀⟩ := hPair hp hr (W := W) hs ht ht' ht₀ ht₀'
    hn hn' hn₀ hn₀' hj hj' ha ha' ha₀ ha₀' f f₀ b b₀ m hm v₂ w₂ hv₂ hw₂ hvT hwT hd hgm hg₂
  exact ⟨m', hm', fun _ _ => he.extend ht ht' (hs.position hv₂) (hs.position hw₂)
    hgm hgm' hc.directions, fun _ _ => he₀.extend ht₀ ht₀' hv₂ hw₂ hg₂ hg₂'
      (hc.map hs hj hj').directions⟩

end

/-- Transfer at one tame pair, extension of motion between nested charts and
existence of tame representatives suffice for the unrestricted comparison. -/
theorem normalizerPairedMotion_of_tame (hT : FacetTameRepresentativeStatement.{i,x,y,r,u})
    (hExt : FacetExtensionStatement.{i,x,y,r,u})
    (hPair : TameNormalizerMotionStatement.{i,x,y,r,u,u'}) :
    NormalizerPairedMotionStatement.{i,x,y,r,u,u'} := by
  intro D I R R₀ k _ _ N hp hr F _ _ _ _ F' _ _ _ _ A B P A' B' P' W t t₀ h C C₀ E E₀ j j'
    hs ht ht' ht₀ ht₀' hn hn' hn₀ hn₀' hj hj' ha ha' ha₀ ha₀' f f₀ b b₀ m hm
  by_cases ho : ∃ v w, t₀.Position v ∧ t₀.Position w ∧ C₀.Carries v w (rationalPoints.map j m)
  · obtain ⟨v, w, hv, hw, hg⟩ := ho
    obtain ⟨m', hm', hi, he⟩ := pairedMotion_of_move hT hExt hPair hp hr hs ht ht' ht₀ ht₀'
      hn hn' hn₀ hn₀' hj hj' ha ha' ha₀ ha₀' f f₀ b b₀ m hm v w hv hw hg
    exact ⟨m', hm', fun v w hv hw hg => (hi v w hv hw hg).1,
      fun v w _ _ hv hw hg => (he v w hv hw hg).1,
      fun v w hv hw hg => (hi v w hv hw hg).2,
      fun v w _ _ hv hw hg => (he v w hv hw hg).2⟩
  by_cases hi : ∃ v w, t.Position v ∧ t.Position w ∧ C.Carries v w m
  · obtain ⟨v, w, hv, hw, hg⟩ := hi
    obtain ⟨m', hm', he, -⟩ := pairedMotion_of_move hT hExt hPair hp hr
      (ChartHeight.restricts_refl t) ht ht' ht ht' hn hn' hn hn'
      (Chart.Restricts.refl C) (Chart.Restricts.refl E) ha ha' ha ha'
      f f b b m hm v w hv hw (by rwa [rationalPoints_map_id])
    exact ⟨m', hm', fun v w hv hw hg => (he v w hv hw hg).1,
      fun v w _ _ hv hw hg => (ho ⟨v, w, hv, hw, hg⟩).elim,
      fun v w hv hw hg => (he v w hv hw hg).2,
      fun v w _ _ hv hw hg => (ho ⟨v, w, hv, hw, hg⟩).elim⟩
  obtain ⟨T, hT', a, hmax, hsub⟩ := ha'
  exact ⟨1, ⟨T, hT', a, hmax, hsub, Subgroup.one_mem _⟩,
    fun v w hv hw hg => (hi ⟨v, w, hv, hw, hg⟩).elim,
    fun v w _ _ hv hw hg => (ho ⟨v, w, hv, hw, hg⟩).elim,
    fun v w hv hw hg => (hi ⟨v, w, hv, hw, hg⟩).elim,
    fun v w _ _ hv hw hg => (ho ⟨v, w, hv, hw, hg⟩).elim⟩

end Langlands.Endoscopy.Weighted.Facet
