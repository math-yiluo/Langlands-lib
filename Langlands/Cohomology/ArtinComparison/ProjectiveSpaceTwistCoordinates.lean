import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceFibreGrowth
import Langlands.Cohomology.ArtinComparison.AnalyticFrameCoordinates
import StacksFrontier.AlgebraicGeometry.Limits.AffineIntoProjective

/-! # Chart coordinates of holomorphic sections of the twists of complex projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Topology
open TopologicalSpace SheafOfModules
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

section Cover

/-- The standard opens `D₊(X i)` cover the integral model of projective space. -/
theorem iSup_chartOpen (n : ℕ) : ⨆ i, chartOpen n i = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (𝒜 := 𝒜 n) MvPolynomial.X (fun i ↦ ⟨1, X_mem_one n i⟩)
    (AlgebraicGeometry.StacksProjectiveSpace.adjoin_range_X_homogeneousSubmodule_zero n _)

/-- Every complex point of `ℙⁿ_Y` lies in one of the standard charts. -/
theorem exists_mem_chartOpenOver {n : ℕ} (Y : Over (Spec (.of ℂ)))
    (P : complexPoints (complexProjectiveSpace n Y)) :
    ∃ i, P ∈ complexZariskiOpen _ (chartOpenOver Y i) := by
  have h : toIntegral Y (((rationalPointEquiv ℂ _).symm P).left (IsLocalRing.closedPoint ℂ)) ∈
      (⨆ i, chartOpen n i) := by
    rw [iSup_chartOpen]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨i, hi⟩

/-- A section of a sheaf of modules on a topological space whose restrictions to the members of
an open cover vanish is zero. -/
theorem sheafOfModules_eq_zero_of_cover {T : TopCat.{0}} {R : T.Sheaf RingCat.{0}}
    (M : SheafOfModules.{0} R) {V : Opens T} {ι : Type} (U : ι → Opens T) (hU : ∀ i, U i ≤ V)
    (hcover : V ≤ iSup U) (s : M.val.obj (op V))
    (h : ∀ i, M.val.map (homOfLE (hU i)).op s = 0) : s = 0 := by
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj M) U V
    (fun i ↦ homOfLE (hU i)) hcover s 0 (fun i ↦ ?_)
  change M.val.map (homOfLE (hU i)).op s = M.val.map (homOfLE (hU i)).op 0
  rw [h i, map_zero]

end Cover

section Coordinates

variable (n D : ℕ) (Y : Over (Spec (.of ℂ)))

/-- The degree-`D` twist on `ℙⁿ_Y`, pulled back from the integral model. -/
abbrev twistX : (complexProjectiveSpace n Y).left.Modules :=
  (Scheme.Modules.pullback (toIntegral Y)).obj (integralTwist n D)

/-- The analytification of the degree-`D` twist on `ℙⁿ_Y`. -/
abbrev twistAn : SheafOfModules.{0} (complexHolomorphicRings (complexProjectiveSpace n Y)) :=
  (complexModuleAnalytification _).obj (twistX n D Y)

/-- The complex points of the standard chart `D₊(X i)` of `ℙⁿ_Y`. -/
abbrev chartOpenAn (i : Fin (n + 1)) : Opens (complexPoints (complexProjectiveSpace n Y)) :=
  complexZariskiOpen _ (chartOpenOver Y i)

/-- The holomorphic frame `X i ^ D` of the analytified twist over the chart of `X i`. -/
def anFrame (i : Fin (n + 1)) :=
  LocalFrame.analyticFrame (R := complexProjectiveSpace n Y)
    (LocalFrame.pullbackFrame (toIntegral Y) (chartFrame n D i))

variable {n D Y}

/-- The coordinate in the frame `X i ^ D` of a holomorphic section over `W`, a holomorphic
function on `W ∩ D₊(X i)`. -/
def chartCoordAn (i : Fin (n + 1)) {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W)) :
    complexHolomorphicSections (complexProjectiveSpace n Y) (W ⊓ chartOpenAn n Y i) :=
  (LocalFrame.frameBasis (anFrame n D Y i) inf_le_right).repr
    ((twistAn n D Y).val.map (homOfLE inf_le_left).op s) ()

/-- The chart coordinate, as a function on all complex points (extended by zero). -/
def coordFun (i : Fin (n + 1)) {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W)) : complexPoints (complexProjectiveSpace n Y) → ℂ :=
  extendSection (chartCoordAn i s)

variable (n D Y)

/-- The algebraic monomial section `X^α` of the twist on `ℙⁿ_Y`. -/
abbrev monomialX (α : Exponent n D) :
    (twistX n D Y).val.obj (op (toIntegral Y ⁻¹ᵁ ⊤)) :=
  pullbackSection n D (toIntegral Y)
    (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D α)

/-- The open of all complex points, written as the points of the inverse image of `⊤`. -/
abbrev topAn : Opens (complexPoints (complexProjectiveSpace n Y)) :=
  complexZariskiOpen _ (toIntegral Y ⁻¹ᵁ ⊤)

theorem le_topAn (W : Opens (complexPoints (complexProjectiveSpace n Y))) : W ≤ topAn n Y :=
  fun _ _ ↦ trivial

/-- The holomorphic monomial section `X^α`. -/
def monomialAn (α : Exponent n D) : (twistAn n D Y).val.obj (op (topAn n Y)) :=
  ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
    (op (toIntegral Y ⁻¹ᵁ ⊤)) (monomialX n D Y α)

/-- The holomorphic monomial section `X^α`, restricted to `W`. -/
abbrev monomialOn (α : Exponent n D) (W : Opens (complexPoints (complexProjectiveSpace n Y))) :
    (twistAn n D Y).val.obj (op W) :=
  (twistAn n D Y).val.map (homOfLE (le_topAn n Y W)).op (monomialAn n D Y α)

theorem monomialX_restrict (i : Fin (n + 1)) (α : Exponent n D) :
    (twistX n D Y).val.map (homOfLE ((toIntegral Y).preimage_mono le_top)).op
        (monomialX n D Y α) =
      pullbackSection n D (toIntegral Y) (W := chartOpen n i)
        ((integralTwist n D).val.map (homOfLE le_top).op
          (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D α)) :=
  (pullbackSection_restrict n D (toIntegral Y) (le_top : chartOpen n i ≤ ⊤) _).symm

theorem monomialAn_restrict (i : Fin (n + 1)) (α : Exponent n D) :
    (twistAn n D Y).val.map (homOfLE (le_topAn n Y (chartOpenAn n Y i))).op
        (monomialAn n D Y α) =
      ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
        (op (chartOpenOver Y i))
        ((twistX n D Y).val.map (homOfLE ((toIntegral Y).preimage_mono le_top)).op
          (monomialX n D Y α)) :=
  (PresheafOfModules.naturality_apply
    ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val
    (homOfLE ((toIntegral Y).preimage_mono (le_top : chartOpen n i ≤ ⊤))).op
    (monomialX n D Y α)).symm

/-- The coordinate of the holomorphic monomial section `X^α` in the frame `X i ^ D` is the
analytification of the chart function `X^α / X i ^ D`. -/
theorem chartCoordAn_monomialOn (i : Fin (n + 1)) (α : Exponent n D)
    (W : Opens (complexPoints (complexProjectiveSpace n Y))) :
    chartCoordAn i (monomialOn n D Y α W) =
      complexHolomorphicRestrict (homOfLE inf_le_right)
        (complexAnalytification _ (chartOpenOver Y i)
          ((toIntegral Y).app (chartOpen n i) (chartCoord n D i α))) := by
  have h1 : (twistAn n D Y).val.map (homOfLE inf_le_left).op (monomialOn n D Y α W) =
      (twistAn n D Y).val.map (homOfLE (inf_le_right : W ⊓ chartOpenAn n Y i ≤ _)).op
        ((twistAn n D Y).val.map (homOfLE (le_topAn n Y (chartOpenAn n Y i))).op
          (monomialAn n D Y α)) := by
    simp only [monomialOn]
    rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
    rfl
  unfold chartCoordAn
  rw [h1]
  have h2 := LocalFrame.frameBasis_repr_restrict (anFrame n D Y i) (le_refl _)
    (inf_le_right : W ⊓ chartOpenAn n Y i ≤ _)
    ((twistAn n D Y).val.map (homOfLE (le_topAn n Y (chartOpenAn n Y i))).op
      (monomialAn n D Y α)) ()
  refine h2.trans ?_
  rw [monomialAn_restrict, monomialX_restrict n D Y i]
  have h3 := LocalFrame.unit_frameBasis_repr (R := complexProjectiveSpace n Y)
    (LocalFrame.pullbackFrame (toIntegral Y) (chartFrame n D i)) (le_refl _)
    (pullbackSection n D (toIntegral Y) (W := chartOpen n i)
        ((integralTwist n D).val.map (homOfLE le_top).op
          (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D α))) ()
  erw [h3]
  have h4 := pullback_chartFrame_repr_monomial n D (toIntegral Y) i α (le_refl _) ()
  erw [h4]
  have h5 : (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.map
      (homOfLE (le_refl (chartOpen n i))).op = 𝟙 _ := by
    rw [show (homOfLE (le_refl (chartOpen n i))).op = 𝟙 (op (chartOpen n i)) from rfl,
      CategoryTheory.Functor.map_id]
  erw [h5]
  rfl

variable {n D Y}

/-- At a chart point `[w]` with `w i ≠ 0`, the coordinate of `X^α` in the frame `X i ^ D` is
`w^α / (w i) ^ D`. -/
theorem coordFun_monomialOn_chartPoint (i : Fin (n + 1)) (α : Exponent n D)
    {W : Opens (complexPoints (complexProjectiveSpace n Y))} {y : complexPoints Y}
    {w : Fin (n + 1) → ℂ} (hw : w i ≠ 0) (hP : chartPoint Y i y w hw ∈ W) :
    coordFun i (monomialOn n D Y α W) (chartPoint Y i y w hw) * w i ^ D =
      ∏ l, w l ^ α.1 l := by
  have hmem : chartPoint Y i y w hw ∈ W ⊓ chartOpenAn n Y i := ⟨hP, chartPoint_mem Y i y w hw⟩
  unfold coordFun
  rw [extendSection_apply _ ⟨_, hmem⟩, chartCoordAn_monomialOn]
  change complexLocalValue _ (chartOpenOver Y i)
      ((toIntegral Y).app (chartOpen n i) (chartCoord n D i α)) (chartPoint Y i y w hw) * _ = _
  unfold chartCoord
  rw [complexLocalValue_chartPoint, chartEval_mk_mul]
  simp [monomial, map_prod, map_pow]

/-- On an open inside the chart of `X k`, the frame `X k ^ D` is the monomial section
`X k ^ D`. -/
theorem frameBasis_anFrame (k : Fin (n + 1))
    {V : Opens (complexPoints (complexProjectiveSpace n Y))} (hV : V ≤ chartOpenAn n Y k) :
    LocalFrame.frameBasis (anFrame n D Y k) hV () = monomialOn n D Y (diagExponent n D k) V := by
  have h0 : LocalFrame.frameBasis (anFrame n D Y k) (le_refl (chartOpenAn n Y k)) () =
      (twistAn n D Y).val.map (homOfLE (le_topAn n Y (chartOpenAn n Y k))).op
        (monomialAn n D Y (diagExponent n D k)) := by
    rw [monomialAn_restrict, monomialX_restrict n D Y k,
      pullback_monomialSection_diag n D (toIntegral Y) k le_rfl ()]
    exact (LocalFrame.unit_frameBasis (R := complexProjectiveSpace n Y) _ _ ()).symm
  rw [← LocalFrame.frameBasis_restrict (anFrame n D Y k) (le_refl _) hV, h0, monomialOn,
    ← PresheafOfModules.map_comp_apply]
  rfl

/-- The chart coordinate at a point may be computed on any smaller open. -/
theorem coordFun_eq_repr (i : Fin (n + 1))
    {W W' : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W)) (hW' : W' ≤ W ⊓ chartOpenAn n Y i) (P : W') :
    coordFun i s P.1 =
      (show complexHolomorphicSections (complexProjectiveSpace n Y) W' from
        (LocalFrame.frameBasis (anFrame n D Y i) (hW'.trans inf_le_right)).repr
          ((twistAn n D Y).val.map (homOfLE (hW'.trans inf_le_left)).op s) ()).1 P := by
  have h := LocalFrame.frameBasis_repr_restrict (anFrame n D Y i)
    (inf_le_right : W ⊓ chartOpenAn n Y i ≤ _) hW'
    ((twistAn n D Y).val.map (homOfLE inf_le_left).op s) ()
  have e : (twistAn n D Y).val.map (homOfLE (hW'.trans inf_le_left)).op s =
      (twistAn n D Y).val.map (homOfLE hW').op
        ((twistAn n D Y).val.map (homOfLE inf_le_left).op s) := by
    rw [← PresheafOfModules.map_comp_apply]
    rfl
  unfold coordFun
  rw [extendSection_apply _ ⟨P.1, hW' P.2⟩, e, h]
  rfl

/-- Change of frame: on the overlap of the charts of `X i` and `X k`, the coordinate in the
frame `X i ^ D` is the coordinate in the frame `X k ^ D` times the coordinate of `X k ^ D` in
the frame `X i ^ D`. -/
theorem coordFun_transition (i k : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W)) {P : complexPoints (complexProjectiveSpace n Y)}
    (hW : P ∈ W) (hi : P ∈ chartOpenAn n Y i) (hk : P ∈ chartOpenAn n Y k) :
    coordFun i s P =
      coordFun k s P * coordFun i (monomialOn n D Y (diagExponent n D k) W) P := by
  let W' := W ⊓ chartOpenAn n Y i ⊓ chartOpenAn n Y k
  have hi' : W' ≤ W ⊓ chartOpenAn n Y i := inf_le_left
  have hk' : W' ≤ W ⊓ chartOpenAn n Y k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  let Q : W' := ⟨P, ⟨⟨hW, hi⟩, hk⟩⟩
  rw [coordFun_eq_repr i s hi' Q, coordFun_eq_repr k s hk' Q, coordFun_eq_repr i _ hi' Q]
  set bi := LocalFrame.frameBasis (anFrame n D Y i) (hi'.trans inf_le_right)
  set bk := LocalFrame.frameBasis (anFrame n D Y k) (hk'.trans inf_le_right)
  set x := (twistAn n D Y).val.map (homOfLE (hi'.trans inf_le_left)).op s
  have hexp : x = bk.repr x () • bk () := by
    conv_lhs => rw [← bk.sum_repr x]
    simp
  have hb : bk () = (twistAn n D Y).val.map (homOfLE (hi'.trans inf_le_left)).op
      (monomialOn n D Y (diagExponent n D k) W) := by
    rw [frameBasis_anFrame, monomialOn, monomialOn, ← PresheafOfModules.map_comp_apply]
    rfl
  conv_lhs => rw [hexp, hb, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- The transition relation between the chart coordinates of `0` and `k`, at a chart point. -/
theorem coordFun_chartPoint_transition (k : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W)) {y : complexPoints Y} {w : Fin (n + 1) → ℂ}
    (h0 : w 0 ≠ 0) (hk : w k ≠ 0) (hW : chartPoint Y 0 y w h0 ∈ W) :
    coordFun 0 s (chartPoint Y 0 y w h0) =
      coordFun k s (chartPoint Y 0 y w h0) * (w k / w 0) ^ D := by
  have hk' : chartPoint Y 0 y w h0 ∈ chartOpenAn n Y k := by
    rw [chartPoint_eq Y 0 k y w h0 hk]
    exact chartPoint_mem Y k y w hk
  rw [coordFun_transition 0 k s hW (chartPoint_mem Y 0 y w h0) hk']
  congr 1
  have h1 := coordFun_monomialOn_chartPoint 0 (diagExponent n D k) h0 hW
  rw [div_pow, eq_div_iff (pow_ne_zero _ h0), h1,
    Finset.prod_eq_single k (fun l _ hl ↦ by simp [diagExponent, hl]) (by simp)]
  simp [diagExponent]

theorem chartCoordAn_add (i : Fin (n + 1)) {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s t : (twistAn n D Y).val.obj (op W)) :
    chartCoordAn i (s + t) = chartCoordAn i s + chartCoordAn i t := by
  simp only [chartCoordAn, map_add, Finsupp.add_apply]

theorem chartCoordAn_smul (i : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (a : (complexHolomorphicRings (complexProjectiveSpace n Y)).obj.obj (op W))
    (s : (twistAn n D Y).val.obj (op W)) :
    chartCoordAn i (a • s) =
      complexHolomorphicRestrict (homOfLE inf_le_left) a * chartCoordAn i s := by
  unfold chartCoordAn
  rw [PresheafOfModules.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem coordFun_add (i : Fin (n + 1)) {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s t : (twistAn n D Y).val.obj (op W)) (P : complexPoints (complexProjectiveSpace n Y)) :
    coordFun i (s + t) P = coordFun i s P + coordFun i t P := by
  unfold coordFun extendSection
  split_ifs with h
  · rw [chartCoordAn_add]
    rfl
  · simp

/-- The value at a point of the chart coordinate, as an additive map. -/
def coordFunAddHom (i : Fin (n + 1)) (W : Opens (complexPoints (complexProjectiveSpace n Y)))
    (P : complexPoints (complexProjectiveSpace n Y)) : (twistAn n D Y).val.obj (op W) →+ ℂ :=
  AddMonoidHom.mk' (fun s ↦ coordFun i s P) (fun s t ↦ coordFun_add i s t P)

theorem coordFun_zero (i : Fin (n + 1)) (W : Opens (complexPoints (complexProjectiveSpace n Y)))
    (P : complexPoints (complexProjectiveSpace n Y)) :
    coordFun i (0 : (twistAn n D Y).val.obj (op W)) P = 0 :=
  map_zero (coordFunAddHom i W P)

theorem coordFun_sub (i : Fin (n + 1)) {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s t : (twistAn n D Y).val.obj (op W)) (P : complexPoints (complexProjectiveSpace n Y)) :
    coordFun i (s - t) P = coordFun i s P - coordFun i t P :=
  map_sub (coordFunAddHom i W P) s t

theorem coordFun_smul (i : Fin (n + 1)) {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (a : (complexHolomorphicRings (complexProjectiveSpace n Y)).obj.obj (op W))
    (s : (twistAn n D Y).val.obj (op W)) (P : W) :
    coordFun i (a • s) P.1 =
      (show complexHolomorphicSections (complexProjectiveSpace n Y) W from a).1 P *
        coordFun i s P.1 := by
  unfold coordFun extendSection
  split_ifs with h
  · rw [chartCoordAn_smul]
    rfl
  · simp

theorem coordFun_sum_smul (i : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))} {ι : Type} [Fintype ι]
    (a : ι → (complexHolomorphicRings (complexProjectiveSpace n Y)).obj.obj (op W))
    (m : ι → (twistAn n D Y).val.obj (op W)) (P : W) :
    coordFun i (∑ α, a α • m α) P.1 =
      ∑ α, (show complexHolomorphicSections (complexProjectiveSpace n Y) W from a α).1 P *
        coordFun i (m α) P.1 := by
  change coordFunAddHom i W P.1 (∑ α, a α • m α) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ coordFun_smul i (a α) (m α) P

/-- A holomorphic section of the twist whose chart coordinates all vanish is zero. -/
theorem eq_zero_of_coordFun {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W))
    (h : ∀ k, ∀ P ∈ W ⊓ chartOpenAn n Y k, coordFun k s P = 0) : s = 0 := by
  refine sheafOfModules_eq_zero_of_cover (twistAn n D Y) (fun k ↦ W ⊓ chartOpenAn n Y k)
    (fun k ↦ inf_le_left) (fun P hP ↦ ?_) s (fun k ↦ ?_)
  · obtain ⟨k, hk⟩ := exists_mem_chartOpenOver Y P
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hP, hk⟩
  · have hc : chartCoordAn k s = 0 := by
      apply Subtype.ext
      funext P
      have := h k P.1 P.2
      unfold coordFun at this
      rw [extendSection_apply _ P] at this
      exact this
    apply (LocalFrame.frameBasis (anFrame n D Y k) inf_le_right).repr.injective
    rw [map_zero]
    ext
    rw [Finsupp.zero_apply]
    exact hc

variable (n Y) in
/-- The complex points of `ℙⁿ_Y` lying over an open set of complex points of `Y`. -/
abbrev preimageAn (V : Opens (complexPoints Y)) :
    Opens (complexPoints (complexProjectiveSpace n Y)) :=
  (Opens.map (complexPointMap (complexProjectiveSpaceProjection n Y))).obj V

theorem chartPoint_mem_preimageAn {V : Opens (complexPoints Y)} (i : Fin (n + 1))
    {y : complexPoints Y} {w : Fin (n + 1) → ℂ} (hw : w i ≠ 0) :
    chartPoint Y i y w hw ∈ preimageAn n Y V ↔ y ∈ V := by
  change (schemePointTopCatFunctor ℂ ℂ).map (complexProjectiveSpaceProjection n Y)
    (chartPoint Y i y w hw) ∈ V ↔ _
  rw [chartPoint_proj]

variable (n D Y) in
/-- The holomorphic section `∑_α a_α X^α` over the preimage of `V`, for holomorphic functions
`a_α` on `V`. -/
def monomialCombination (V : Opens (complexPoints Y))
    (a : Exponent n D → complexHolomorphicSections Y V) :
    (twistAn n D Y).val.obj (op (preimageAn n Y V)) :=
  ∑ α, (show (complexHolomorphicRings (complexProjectiveSpace n Y)).obj.obj
      (op (preimageAn n Y V)) from
    complexHolomorphicSectionsPullback (complexProjectiveSpaceProjection n Y) V (a α)) •
    monomialOn n D Y α (preimageAn n Y V)

/-- On the fibre chart of `X 0` over `y`, the chart coordinate of `∑_α a_α X^α` is the
dehomogenized polynomial `∑_α a_α(y) z^α`. -/
theorem coordFun_monomialCombination_fibrePoint (V : Opens (complexPoints Y))
    (a : Exponent n D → complexHolomorphicSections Y V) {y : complexPoints Y} (hy : y ∈ V)
    (z : Fin n → ℂ) :
    coordFun 0 (monomialCombination n D Y V a) (fibrePoint Y 0 y z) =
      ∑ α, (a α).1 ⟨y, hy⟩ * ∏ l, (Fin.insertNth 0 (1 : ℂ) z : Fin (n + 1) → ℂ) l ^ α.1 l := by
  have hP : fibrePoint Y 0 y z ∈ preimageAn n Y V := (chartPoint_mem_preimageAn 0 _).2 hy
  unfold monomialCombination
  rw [coordFun_sum_smul 0 _ _ ⟨_, hP⟩]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  · change (a α).1 ⟨_, hP⟩ = _
    refine congrArg (a α).1 (Subtype.ext ?_)
    exact chartPoint_proj Y 0 y _ _
  · have h1 := coordFun_monomialOn_chartPoint 0 α (w := Fin.insertNth 0 (1 : ℂ) z) (by simp) hP
    have h2 : (Fin.insertNth 0 (1 : ℂ) z : Fin (n + 1) → ℂ) 0 ^ D = 1 := by simp
    rw [h2, mul_one] at h1
    exact h1

/-- Uniqueness of the coefficients: the monomial sections are linearly independent over the
holomorphic functions on the base. -/
theorem eq_zero_of_monomialCombination_eq_zero (V : Opens (complexPoints Y))
    (a : Exponent n D → complexHolomorphicSections Y V)
    (h : monomialCombination n D Y V a = 0) : a = 0 := by
  funext α
  apply Subtype.ext
  funext y
  refine eq_zero_of_sum_fibreExponent (c := fun α ↦ (a α).1 y) (fun z ↦ ?_) α
  have := coordFun_monomialCombination_fibrePoint V a y.2 z
  rw [h, coordFun_zero] at this
  exact this.symm

/-- Existence of the coefficients: every holomorphic section of the twist over the preimage of
`V` is a combination of the monomial sections with holomorphic coefficients on `V`. -/
theorem exists_eq_monomialCombination (V : Opens (complexPoints Y))
    (s : (twistAn n D Y).val.obj (op (preimageAn n Y V))) :
    ∃ a : Exponent n D → complexHolomorphicSections Y V, s = monomialCombination n D Y V a := by
  have hhol : ∀ (t : (twistAn n D Y).val.obj (op (preimageAn n Y V))) (k : Fin (n + 1))
      (y : complexPoints Y), y ∈ V → ∀ z, IsComplexAnalyticAt (coordFun k t) (fibrePoint Y k y z) :=
    fun t k y hy z ↦ isComplexAnalyticAt_extendSection _
      ⟨(chartPoint_mem_preimageAn k _).2 hy, chartPoint_mem Y k y _ _⟩
  have htrans : ∀ (t : (twistAn n D Y).val.obj (op (preimageAn n Y V))) (k : Fin (n + 1))
      (y : complexPoints Y), y ∈ V → ∀ (w : Fin (n + 1) → ℂ) (h0 : w 0 ≠ 0), w k ≠ 0 →
      coordFun 0 t (chartPoint Y 0 y w h0) =
        coordFun k t (chartPoint Y 0 y w h0) * (w k / w 0) ^ D :=
    fun t k y hy w h0 hk ↦
      coordFun_chartPoint_transition k t h0 hk ((chartPoint_mem_preimageAn 0 h0).2 hy)
  obtain ⟨f, hf⟩ := exists_fibreCoefficients D Y V (fun k ↦ coordFun k s) (hhol s) (htrans s)
  refine ⟨f, ?_⟩
  rw [← sub_eq_zero]
  have hz := fibre_eq_zero D Y V (fun k ↦ coordFun k (s - monomialCombination n D Y V f))
    (hhol _) (htrans _) (fun y hy z ↦ ?_)
  · apply eq_zero_of_coordFun
    intro k P hP
    obtain ⟨z, hz'⟩ := exists_eq_fibrePoint Y k P hP.2
    rw [hz']
    exact hz k _ hP.1 z
  · have h1 := hf ⟨y, hy⟩ z
    simp only at h1 ⊢
    rw [coordFun_sub, coordFun_monomialCombination_fibrePoint V f hy z, h1, sub_self]

end Coordinates

end Langlands.Cohomology.ArtinComparison.TwistFrames
