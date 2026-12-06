import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! # The affine bundle of a regular matrix cocycle -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Opposite TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison.CocycleAffineBundle

section LinearTransition

variable {S T V : Scheme} {a b c : Type} [Fintype a]

/-- The morphism over `f` given by a matrix on the source base and the standard coordinate vector. -/
def linearTransition (f : S ⟶ T) (M : Matrix b a Γ(S, ⊤)) : 𝔸(a; S) ⟶ 𝔸(b; T) :=
  AffineSpace.homOfVector (𝔸(a; S) ↘ S ≫ f)
    (M.map (𝔸(a; S) ↘ S).appTop.hom *ᵥ AffineSpace.coord S)

@[reassoc (attr := simp)]
lemma linearTransition_over (f : S ⟶ T) (M : Matrix b a Γ(S, ⊤)) :
    linearTransition f M ≫ 𝔸(b; T) ↘ T = 𝔸(a; S) ↘ S ≫ f := by
  simp [linearTransition]

@[simp]
lemma linearTransition_coord (f : S ⟶ T) (M : Matrix b a Γ(S, ⊤)) (j : b) :
    (linearTransition f M).appTop (AffineSpace.coord T j) =
      (M.map (𝔸(a; S) ↘ S).appTop.hom *ᵥ AffineSpace.coord S) j := by
  simp [linearTransition]

lemma linearTransition_comp [Fintype b] (f : S ⟶ T) (g : T ⟶ V)
    (M : Matrix b a Γ(S, ⊤)) (N : Matrix c b Γ(T, ⊤)) :
    linearTransition f M ≫ linearTransition g N =
      linearTransition (f ≫ g) (N.map f.appTop.hom * M) := by
  apply AffineSpace.hom_ext
  · simp
  intro j
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, linearTransition_coord,
    linearTransition_coord, Matrix.map_mul]
  change (linearTransition f M).appTop.hom
    ((N.map (𝔸(b; T) ↘ T).appTop.hom *ᵥ AffineSpace.coord T) j) = _
  rw [RingHom.map_mulVec]
  have hN :
      (N.map (𝔸(b; T) ↘ T).appTop.hom).map (linearTransition f M).appTop.hom =
        (N.map f.appTop.hom).map (𝔸(a; S) ↘ S).appTop.hom := by
    ext k l
    simp only [Matrix.map_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      linearTransition_over]
  rw [hN]
  have hv : (linearTransition f M).appTop.hom ∘ AffineSpace.coord T =
      M.map (𝔸(a; S) ↘ S).appTop.hom *ᵥ AffineSpace.coord S :=
    funext (linearTransition_coord f M)
  rw [hv, Matrix.mulVec_mulVec]

lemma linearTransition_one [DecidableEq a] (f : S ⟶ T) :
    linearTransition f (1 : Matrix a a Γ(S, ⊤)) = AffineSpace.map a f := by
  apply AffineSpace.hom_ext
  · simp
  · intro j
    simp [Matrix.map_one _ (map_zero _) (map_one _)]

lemma isPullback_linearTransition [Fintype b] [DecidableEq a] [DecidableEq b] (f : S ⟶ T)
    (M : Matrix b a Γ(S, ⊤)) (N : Matrix a b Γ(S, ⊤)) (hNM : N * M = 1) (hMN : M * N = 1) :
    IsPullback (linearTransition f M) (𝔸(a; S) ↘ S) (𝔸(b; T) ↘ T) f := by
  let e : 𝔸(a; S) ≅ 𝔸(b; S) :=
    { hom := linearTransition (𝟙 S) M
      inv := linearTransition (𝟙 S) N
      hom_inv_id := by
        rw [linearTransition_comp]
        simp [hNM, linearTransition_one]
      inv_hom_id := by
        rw [linearTransition_comp]
        simp [hMN, linearTransition_one] }
  refine (AffineSpace.isPullback_map (n := b) f).of_iso' e (.refl _) (.refl _) (.refl _)
    ?_ ?_ ?_ ?_
  · change linearTransition (𝟙 S) M ≫ AffineSpace.map b f = _
    rw [← linearTransition_one, linearTransition_comp]
    simp
  · simp [e]
  · simp
  · simp

end LinearTransition

variable {X : Scheme} {ι : Type} (U : ι → X.Opens)

/-- A subopen of a specified member of the cover. The same open with different tags may carry
different coordinate systems. -/
structure Chart where
  tag : ι
  opens : X.Opens
  le_tag : opens ≤ U tag

instance : Preorder (Chart U) := Preorder.lift Chart.opens

/-- The tagged original member of the cover. -/
def Chart.ofIndex (a : ι) : Chart U := ⟨a, U a, le_rfl⟩

variable {U} in
/-- The overlap chart in the first member's coordinates. -/
def Chart.overlap (i j : Chart U) : Chart U :=
  ⟨i.tag, i.opens ⊓ j.opens, inf_le_left.trans i.le_tag⟩

/-- The open cover whose members are all tagged subopens. -/
def baseCover (hU : ⨆ a, U a = ⊤) : X.OpenCover :=
  X.openCoverOfIsOpenCover Chart.opens <| by
    change (⨆ i : Chart U, i.opens) = ⊤
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ ⨆ a, U a := hU.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨Chart.ofIndex U a, ha⟩

variable {U} (hU : ⨆ a, U a = ⊤)

instance : Preorder (baseCover U hU).I₀ := inferInstanceAs (Preorder (Chart U))

instance : (baseCover U hU).LocallyDirected :=
  Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
    (fun {i j} => by
      change i.opens ≤ j.opens ↔ i.opens.ι.opensRange ≤ j.opens.ι.opensRange
      simp only [Scheme.Opens.opensRange_ι]) <| by
      rw [Opens.isBasis_iff_nbhd]
      intro W x hx
      have hx' : x ∈ ⨆ a, U a := hU.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx'
      let i : Chart U := ⟨a, W ⊓ U a, inf_le_right⟩
      exact ⟨i.opens, ⟨i, Scheme.Opens.opensRange_ι _⟩, ⟨hx, ha⟩, inf_le_left⟩

lemma baseCover_trans {i j : Chart U} (hij : i ⟶ j) :
    (baseCover U hU).trans hij = X.homOfLE (leOfHom hij : i.opens ≤ j.opens) :=
  rfl

variable {κ : ι → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
  (g : ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b))

/-- Restriction of sections followed by the identification with global sections of a subopen. -/
def restrictTop {W W' : X.Opens} (h : W ≤ W') : Γ(X, W') ⟶ Γ(W, ⊤) :=
  X.presheaf.map (homOfLE h).op ≫ W.topIso.inv

private lemma restrictTop_comp {W W' W'' : X.Opens} (h : W ≤ W') (h' : W' ≤ W'') :
    X.presheaf.map (homOfLE h').op ≫ restrictTop h = restrictTop (h.trans h') := by
  simp only [restrictTop, ← Category.assoc, ← Functor.map_comp, ← op_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma topIso_inv_comp_homOfLE_appTop {W W' : X.Opens} (h : W ≤ W') :
    W'.topIso.inv ≫ (X.homOfLE h).appTop = restrictTop h := by
  exact (X.restrictFunctorΓ.inv.naturality (homOfLE h).op).symm

/-- The transition from the coordinates of `b` to those of `a`, over a subopen of their overlap. -/
def matrixOn (a b : ι) {W : X.Opens} (h : W ≤ U a ⊓ U b) : Matrix (κ a) (κ b) Γ(W, ⊤) :=
  (g a b).map (restrictTop h).hom

omit [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] in
lemma matrixOn_restrict (a b : ι) {W W' : X.Opens} (h : W ≤ W') (h' : W' ≤ U a ⊓ U b) :
    (matrixOn g a b h').map (X.homOfLE h).appTop.hom = matrixOn g a b (h.trans h') := by
  have hr : restrictTop h' ≫ (X.homOfLE h).appTop = restrictTop (h.trans h') := by
    rw [restrictTop, Category.assoc, topIso_inv_comp_homOfLE_appTop, restrictTop_comp]
  ext i j
  simp only [matrixOn, Matrix.map_apply, ← CommRingCat.comp_apply, hr]

variable (hg : IsRegularMatrixCocycle U g)

include hg in
lemma matrixOn_id (a : ι) {W : X.Opens} (h : W ≤ U a ⊓ U a) : matrixOn g a a h = 1 := by
  rw [matrixOn, hg.1 a, Matrix.map_one _ (map_zero _) (map_one _)]

include hg in
lemma matrixOn_mul (a b c : ι) {W : X.Opens} (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) :
    matrixOn g a b (le_inf ha hb) * matrixOn g b c (le_inf hb hc) =
      matrixOn g a c (le_inf ha hc) := by
  have hh := congrArg (fun M : Matrix (κ a) (κ c) Γ(X, U a ⊓ U b ⊓ U c) =>
    M.map (restrictTop (le_inf (le_inf ha hb) hc)).hom) (hg.2 a b c)
  have hentry {i j : ι} (hij : U a ⊓ U b ⊓ U c ≤ U i ⊓ U j) :
      (regularMatrixRestrict hij (g i j)).map (restrictTop (le_inf (le_inf ha hb) hc)).hom =
        matrixOn g i j ((le_inf (le_inf ha hb) hc).trans hij) := by
    ext r s
    simp only [regularMatrixRestrict, matrixOn, Matrix.map_apply, ← CommRingCat.comp_apply,
      restrictTop_comp]
  simpa only [Matrix.map_mul, hentry] using hh

/-- The transition between affine charts on two tagged opens ordered by inclusion. -/
def transition {i j : Chart U} (hij : i ⟶ j) :
    𝔸(κ i.tag; i.opens) ⟶ 𝔸(κ j.tag; j.opens) :=
  linearTransition (X.homOfLE (leOfHom hij)) (matrixOn g j.tag i.tag
    (le_inf ((leOfHom hij : i.opens ≤ j.opens).trans j.le_tag) i.le_tag))

include hg in
lemma transition_id (i : Chart U) : transition g (𝟙 i) = 𝟙 _ := by
  rw [transition, matrixOn_id g hg, Scheme.homOfLE_rfl, linearTransition_one, AffineSpace.map_id]

include hg in
lemma transition_comp {i j k : Chart U} (hij : i ⟶ j) (hjk : j ⟶ k) :
    transition g (hij ≫ hjk) = transition g hij ≫ transition g hjk := by
  simp only [transition, linearTransition_comp, matrixOn_restrict, Scheme.homOfLE_homOfLE]
  have hj : i.opens ≤ U j.tag := (leOfHom hij : i.opens ≤ j.opens).trans j.le_tag
  have hk : i.opens ≤ U k.tag := (leOfHom (hij ≫ hjk) : i.opens ≤ k.opens).trans k.le_tag
  rw [matrixOn_mul g hg k.tag j.tag i.tag hk hj i.le_tag]

include hg in
lemma isPullback_transition {i j : Chart U} (hij : i ⟶ j) :
    IsPullback (transition g hij) (𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme))
      (𝔸(κ j.tag; j.opens) ↘ (j.opens : Scheme)) (X.homOfLE (leOfHom hij)) := by
  let hi := i.le_tag
  let hj : i.opens ≤ U j.tag := (leOfHom hij : i.opens ≤ j.opens).trans j.le_tag
  apply isPullback_linearTransition _ _ (matrixOn g i.tag j.tag (le_inf hi hj))
  · rw [matrixOn_mul g hg i.tag j.tag i.tag hi hj hi, matrixOn_id g hg]
  · rw [matrixOn_mul g hg j.tag i.tag j.tag hj hi hj, matrixOn_id g hg]

/-- Regular matrix cocycles give equifibered affine-space charts over the tagged open cover. -/
def gluingData : Scheme.Cover.RelativeGluingData (baseCover U hU) where
  functor :=
    { obj i := 𝔸(κ i.tag; i.opens)
      map hij := transition g hij
      map_id i := transition_id g hg i
      map_comp hij hjk := transition_comp g hg hij hjk }
  natTrans :=
    { app i := 𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme)
      naturality := by
        intro i j hij
        change transition g hij ≫ _ = _ ≫ X.homOfLE (leOfHom hij)
        exact linearTransition_over _ _ }
  equifibered := by
    intro i j hij
    change IsPullback (transition g hij) _ _ (X.homOfLE (leOfHom hij))
    exact isPullback_transition g hg hij

/-- The total scheme of the vector bundle given by the cocycle. -/
def totalSpace : Scheme :=
  (gluingData hU g hg).glued

/-- The projection of the affine bundle. -/
def projection : totalSpace hU g hg ⟶ X :=
  (gluingData hU g hg).toBase

/-- The open immersion of a tagged affine chart into the total space. -/
def chart (i : Chart U) : 𝔸(κ i.tag; i.opens) ⟶ totalSpace hU g hg :=
  colimit.ι (gluingData hU g hg).functor i

instance (i : Chart U) : IsOpenImmersion (chart hU g hg i) :=
  (gluingData hU g hg).cover.map_prop i

@[reassoc (attr := simp)]
lemma chart_projection (i : Chart U) :
    chart hU g hg i ≫ projection hU g hg = 𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme) ≫ i.opens.ι :=
  (gluingData hU g hg).ι_toBase i

@[reassoc (attr := simp)]
lemma transition_chart {i j : Chart U} (hij : i ⟶ j) :
    transition g hij ≫ chart hU g hg j = chart hU g hg i :=
  colimit.w (gluingData hU g hg).functor hij

/-- The tagged affine chart is the entire inverse image of its base open. -/
lemma isPullback_chart (i : Chart U) :
    IsPullback (𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme)) (chart hU g hg i)
      i.opens.ι (projection hU g hg) :=
  (gluingData hU g hg).isPullback_natTrans_ι_toBase i

lemma chart_opensRange (i : Chart U) :
    (chart hU g hg i).opensRange = projection hU g hg ⁻¹ᵁ i.opens := by
  have he : projection hU g hg ⁻¹ᵁ i.opens.ι.opensRange = (chart hU g hg i).opensRange :=
    (gluingData hU g hg).toBase_preimage_eq_opensRange_ι i
  rwa [Scheme.Opens.opensRange_ι, eq_comm] at he

private lemma projection_of_charts (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget P] (h : ∀ i : Chart U, P (𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme))) :
    P (projection hU g hg) := by
  apply IsZariskiLocalAtTarget.of_openCover (baseCover U hU)
  intro i
  change P (pullback.snd (projection hU g hg) i.opens.ι)
  rw [← (isPullback_chart hU g hg i).flip.isoPullback_inv_snd, P.cancel_left_of_respectsIso]
  exact h i

instance : IsAffineHom (projection hU g hg) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  have hx : x ∈ ⨆ a, U a := hU.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens ha
  let i : Chart U := ⟨a, W, hle⟩
  have : IsAffine (i.opens : Scheme) := hW
  refine ⟨W, hxW, hW, ?_⟩
  change IsAffineOpen (projection hU g hg ⁻¹ᵁ i.opens)
  rw [← chart_opensRange hU g hg i]
  exact isAffineOpen_opensRange (chart hU g hg i)

instance : Smooth (projection hU g hg) := by
  have : IsZariskiLocalAtTarget @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  apply projection_of_charts hU g hg (P := @Smooth)
  intro i
  infer_instance

/-- If the nonempty opens have the same number of coordinates, the bundle projection has
that pure relative dimension. -/
lemma smoothOfRelativeDimension_projection {n : ℕ}
    (h : ∀ a, (U a : Set X).Nonempty → Nat.card (κ a) = n) :
    SmoothOfRelativeDimension n (projection hU g hg) := by
  have : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{0} n) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  apply projection_of_charts hU g hg (P := @SmoothOfRelativeDimension n)
  intro i
  by_cases hi : (i.opens : Set X).Nonempty
  · exact AffineSpace.smoothOfRelativeDimension_of_card_eq _ (h i.tag (hi.mono i.le_tag))
  · refine ⟨fun x => ?_⟩
    let y : i.opens := (𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme)) x
    exact (hi ⟨y.1, y.2⟩).elim

end Langlands.Cohomology.ArtinComparison.CocycleAffineBundle
