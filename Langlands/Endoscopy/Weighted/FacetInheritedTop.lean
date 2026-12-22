import Langlands.Endoscopy.Weighted.FacetFaceAverage
import Langlands.Endoscopy.Weighted.FacetInherited
import Langlands.Endoscopy.Weighted.FacetGradeAction
import Langlands.GroupScheme.Rational.IdentityParabolic

/-! # The whole group as the top face of the parahoric averaging -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- For the chart of an inherited datum, under the standing hypotheses of
Lemma 5.5, evaluation of the transport-fixed central real directions on
rational characters is bijective. -/
def ChartHeightStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → ∀ Y : Inherited t S W v₀ e P,
    Function.Bijective (Y.C.eval t e)

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rationalPoints_map_id {G : GroupScheme (Spec (CommRingCat.of F))}
    (g : rationalPoints G) : rationalPoints.map (𝟙 G) g = g := by
  simp [rationalPoints.map_apply]

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem targetMapLinear_id_apply {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (A : Type u) [CommRing A] [Algebra F A]
    (X : Additive (lieKernel G A)) : Lie.targetMapLinear (𝟙 G) A X = X := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.comp_id _

/-- The coordinates of a chart restrict to themselves along the identity. -/
theorem Chart.Coordinates.Restricts.refl {C : Chart R P} (f : C.Coordinates) :
    f.Restricts f (Set.Subset.refl R) (𝟙 C.G) where
  coords X := by
    rw [targetMapLinear_id_apply, insertRoots_refl]
  lattice v d X := by
    rw [targetMapLinear_id_apply]
  strict v d X := by
    rw [targetMapLinear_id_apply]
  leading v d X := by
    rw [insertRoots_refl]
    congr 1

/-- The same correction with the opposite coefficient. -/
def Correction.neg (c : Correction t S) : Correction t S :=
  { c with coefficient := -c.coefficient }

namespace Inherited

variable (Y : Inherited t S W v₀ e P)

/-- The whole group is a rational parabolic of itself, with the identity
as Levi inclusion; its Iwasawa covering is trivial. -/
abbrev topLocal : LocalParabolic Y.base.model (𝟙 Y.C.G) where
  P := Y.C.G
  p := 𝟙 _
  l := 𝟙 _
  parabolic := Y.C.redG.isParabolicSubgroup_id
  levi := Y.C.redG.isRationalLeviSubgroup_id
  inclusion := Category.comp_id _
  covering := by
    refine Set.eq_univ_of_forall fun g => ?_
    exact ⟨g, ⟨g, rationalPoints_map_id g⟩, 1, Y.base.model.integralPoints.one_mem, mul_one g⟩

/-- The whole group as the parabolic with Levi roots and parabolic roots
equal to all the roots. Its height map is the supplied bijection. -/
def top (h : Function.Bijective (Y.C.eval t e)) : Y.Parabolic R R where
  contains := Y.sub
  sub := Set.Subset.refl R
  roots := Set.Subset.refl R
  L := Y.C
  j := Y.i
  l := 𝟙 _
  inclusion := Category.comp_id _
  restricts := Chart.Restricts.refl _
  retains := Y.levi
  Q := Y.topLocal
  affineQ := show IsAffineHom Y.C.G.X.hom from inferInstance
  lie X z := by
    constructor
    · intro _ a ha
      exact absurd a.property ha
    · intro _
      exact ⟨Y.C.expand (X, z), targetMapLinear_id_apply K _⟩
  U := Grp.trivial _
  affineU := show IsAffine (Spec (CommRingCat.of F)) from inferInstance
  finiteTypeU := show LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of F))) from inferInstance
  u := kernelUnit Y.C.G
  radical := isUnipotentRadical_kernelUnit _ Y.C.redG.hasTrivialUnipotentRadical
  model := Y.base.model
  compact := by
    ext g
    simp [rationalPoints_map_id]
  height := h

variable {Y} {Z : Residual t v}

/-- The top slice: the whole chart with its own coordinates and parabolics. -/
def topSlice (h : Function.Bijective (Y.C.eval t e)) (U : Y.At Z) (d : ℚ) :
    (Y.top h).Slice t v d where
  restriction := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  realizes := Y.realizes
  b := Y.f
  coords := Chart.Coordinates.Restricts.refl Y.f
  range_eq := U.compact.range_eq d
  special := Y.base.special
  points := Y.base.points
  parabolics := Y.parabolics

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance tg : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G
private local instance ms : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance qm (H : Subgroup (rationalPoints Y.C.G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance qb (H : Subgroup (rationalPoints Y.C.G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩
private local instance rm (T : Set D.I) : MeasurableSpace (t.relative e S T) := borel _
private local instance rb (T : Set D.I) : BorelSpace (t.relative e S T) := ⟨rfl⟩

omit [FiniteDimensional ℝ V] in
/-- Every parabolic with Levi `M` lies in the whole group. -/
theorem top_chambers (h : Function.Bijective (Y.C.eval t e)) (a : Fin (Y.parabolics.n + 1)) :
    SubgroupFunctor.range (Y.parabolics.chart a).p ≤ SubgroupFunctor.range (Y.top h).Q.p := by
  intro T x _
  refine ⟨x, ?_⟩
  change x ≫ _ = x
  exact Category.comp_id x

/-- Translating the face weight of the whole group by an element of the
compact is undone by the inverse action of its reduction on the test. -/
theorem top_shifted (h : Function.Bijective (Y.C.eval t e)) (U : Y.At Z) (d : ℚ)
    (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z)) (φ : t.grade v d → ℂ)
    (x : U.compact.K) :
    (Y.topSlice h U d).shifted z hz m x.val (fun a => φ ((U.action d x)⁻¹ a)) =
      U.value z hz m φ := by
  change weightedLieIntegral F (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) m.ν volume
      ((Y.top h).vertices z hz x.val) (Y.f.inflate (U.compact.range_eq d)
        (fun a => φ ((U.action d x)⁻¹ a))) =
    weightedLieIntegral F (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) m.ν volume
      (Y.parabolics.vertices (Y.M.project t e Y.height R) _ hz)
      (Y.f.inflate (U.compact.range_eq d) φ)
  unfold weightedLieIntegral arthurIntegral
  congr 1
  refine Eq.trans ?_ ((m.compatible.right_invariant x.val).integral_comp
    (rightTranslate _ x.val).measurableEmbedding _)
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g => ?_
  simp only [arthurIntegrand, rightTranslate_mk]
  refine congrArg₂ (· * ·) (congrArg (fun r : ℝ => (r : ℂ)) ?_) ?_
  · unfold arthurWeight
    congr 2
    ext w
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨b.val, ?_⟩
      change _ = Y.parabolics.vertex _ (rationalPoints.map (𝟙 Y.C.G) g * x.val) b.val -
        Y.parabolics.vertex _ (rationalPoints.map (𝟙 Y.C.G) g * x.val) 0
      rw [rationalPoints_map_id]
      rfl
    · rintro ⟨a, rfl⟩
      refine ⟨⟨a, top_chambers h a⟩, ?_⟩
      change Y.parabolics.vertex _ (rationalPoints.map (𝟙 Y.C.G) g * x.val) a -
        Y.parabolics.vertex _ (rationalPoints.map (𝟙 Y.C.G) g * x.val) 0 = _
      rw [rationalPoints_map_id]
      rfl
  · change Y.f.inflate (U.compact.range_eq d) (fun a => φ ((U.action d x)⁻¹ a)) (g⁻¹ • _) =
      Y.f.inflate (U.compact.range_eq d) φ ((g * x.val)⁻¹ • _)
    rw [mul_inv_rev, mul_smul, ← Subgroup.coe_inv,
      (At.Inclusion.refl U).inflate_action (Chart.Coordinates.Restricts.refl Y.f)]
    congr 1
    funext a
    rw [(At.Inclusion.refl U).pull_action (Chart.Coordinates.Restricts.refl Y.f), map_inv]

omit [FiniteDimensional ℝ V] in
theorem volume_pos (U : Y.At Z) : 0 < U.volume :=
  ENNReal.toReal_pos
    (U.compact.isOpen.measure_pos (RationalLie.groupHaar Y.base.model)
      ⟨1, U.compact.K.one_mem⟩).ne' U.compact.isCompact.measure_lt_top.ne

omit [FiniteDimensional ℝ V] in
/-- The fibres of the reduction of the averaging compact are left translates
of its kernel, so they all have the same Haar mass. -/
theorem fibre_mass (U : Y.At Z) (g : Z.H) :
    (RationalLie.groupHaar Y.base.model).real
        (Subtype.val '' {x : U.compact.K | U.compact.red x = g}) =
      (RationalLie.groupHaar Y.base.model).real
        (Subtype.val '' {x : U.compact.K | U.compact.red x = 1}) := by
  obtain ⟨y, rfl⟩ := U.compact.onto g
  have he : Subtype.val '' {x : U.compact.K | U.compact.red x = U.compact.red y} =
      (fun w => y.val⁻¹ * w) ⁻¹' (Subtype.val '' {x : U.compact.K | U.compact.red x = 1}) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨y⁻¹ * x, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, map_mul, map_inv] at hx ⊢
      rw [hx, inv_mul_cancel]
    · rintro ⟨x, hx, hw⟩
      refine ⟨y * x, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, map_mul] at hx ⊢
        rw [hx, mul_one]
      · change y.val * x.val = w
        rw [hw, mul_inv_cancel_left]
  rw [he, measureReal_def, measureReal_def, measure_preimage_mul]

/-- The normalized integral of §5.3(ii) for the whole group, with the test
`φ` moved by the inverse permutation, is the integral of `φ`. -/
theorem top_integral (h : Function.Bijective (Y.C.eval t e)) (U : Y.At Z) (d : ℚ)
    (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z)) (φ : t.grade v d → ℂ) :
    (Y.topSlice h U d).integral z hz m U (At.Inclusion.refl U) (fun _ σ a => φ (σ⁻¹ a)) =
      U.value z hz m φ := by
  unfold Parabolic.Slice.integral
  rw [setIntegral_congr_fun U.compact.isOpen.measurableSet (g := fun _ => U.value z hz m φ)
    (fun x hx => by
      simp only [At.Inclusion.action_refl]
      exact (dite_eq_left hx).trans (top_shifted h U d z hz m φ ⟨x, hx⟩)), setIntegral_const]
  exact inv_smul_smul₀ (volume_pos U).ne' _

omit [FiniteDimensional ℝ V] in
/-- The top test of §5.3 for the whole group and the test `φ` moved by the
inverse permutation is the average of `φ` over the finite quotient. -/
theorem top_meanTest (h : Function.Bijective (Y.C.eval t e)) (U : Y.At Z) (d : ℚ)
    (φ : t.grade v d → ℂ) :
    (Y.top h).meanTest U (At.Inclusion.refl U) (fun _ σ a => φ (σ⁻¹ a)) = Z.average φ := by
  classical
  let _ : Fintype Z.H := Fintype.ofFinite Z.H
  let p (g : Z.H) : ℝ := (RationalLie.groupHaar Y.base.model).real
    (Subtype.val '' {x : U.compact.K | U.compact.red x = g}) /
      (RationalLie.groupHaar Y.base.model).real U.compact.K
  have hlab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ψ : Z.H → E) :
      U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
        (if hx : x ∈ U.compact.K then ψ (U.compact.red ⟨x, hx⟩) else 0)
          ∂(RationalLie.groupHaar Y.base.model)) = ∑ᶠ g, p g • ψ g :=
    integral_labels _ U.compact.isOpen U.compact.isCompact U.compact.red
      U.locallyConstant_red p (fun _ => rfl) ψ _ (fun x => dite_eq_left x.property)
  have hs : ∑ g : Z.H, p g = 1 := by
    have h2 := hlab (fun _ => (1 : ℝ))
    rw [finsum_eq_sum_of_fintype] at h2
    simp only [smul_eq_mul, mul_one] at h2
    have hi : ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
        (if hx : x ∈ U.compact.K then (1 : ℝ) else 0) ∂(RationalLie.groupHaar Y.base.model) =
        ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), (1 : ℝ)
          ∂(RationalLie.groupHaar Y.base.model) :=
      setIntegral_congr_fun U.compact.isOpen.measurableSet (fun x hx => dite_eq_left hx)
    rw [← h2, hi, setIntegral_const, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (volume_pos U).ne'
  have h1 (g : Z.H) : p g = p 1 := by
    simp only [p, fibre_mass U g]
  have hpg (g : Z.H) : p g = (Fintype.card Z.H : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    rw [h1 g]
    exact eq_inv_of_mul_eq_one_right hs
  funext a
  show (Y.top h).mean U (At.Inclusion.refl U) d (fun _ σ => φ (σ⁻¹ a)) = Z.average φ a
  rw [← (Y.top h).integral_mean U (At.Inclusion.refl U) d (fun _ σ => φ (σ⁻¹ a))
    (fun x => if hx : x ∈ U.compact.K then φ ((U.compact.red ⟨x, hx⟩)⁻¹ • a) else 0)
    (fun x => by
      rw [dite_eq_left x.property, At.Inclusion.action_refl]
      rfl),
    hlab (fun g => φ (g⁻¹ • a)), finsum_eq_sum_of_fintype]
  simp only [hpg, Residual.average]
  rw [← Finset.smul_sum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv Z.H) _ _ (fun g => rfl)

/-- The lower data of a correction serve for the correction with the
opposite coefficient. -/
def Lower.neg {c : Correction t S} (L : Y.Lower c) : Y.Lower c.neg :=
  ⟨L.L, L.b, L.j, L.l, L.inclusion, L.levi, L.realizes, L.restricts, L.retains, L.coords,
    L.range_eq, L.base, L.compact, L.parabolics⟩

/-- The descent of §5.3 for the whole group and the test `φ` moved by the
inverse permutation expands `φ` with the opposite coefficients. -/
theorem expands_of_descends (h : Function.Bijective (Y.C.eval t e)) (U : Y.At Z)
    (φ : t.grade v d → ℂ) {n : ℕ} {a : Fin n → Correction t S}
    (hD : (Y.topSlice h U d).Descends U (At.Inclusion.refl U) (fun _ σ y => φ (σ⁻¹ y)) a) :
    U.Expands φ (fun j => (a j).neg) := by
  obtain ⟨L, hL⟩ := hD
  refine ⟨fun j => (L j).neg, fun z hr hz m => ?_⟩
  obtain ⟨hj, mj, hE⟩ := hL z hr hz m
  refine ⟨hj, mj, ?_⟩
  have hE' : U.value z hz m φ - U.value z hz m (Z.average φ) =
      ∑ j, (a j).coefficient * (L j).value z (hj j) (mj j) := by
    rw [← top_integral h U d z hz m φ, ← top_meanTest h U d φ]
    exact hE
  change _ = ∑ j, -(a j).coefficient * (L j).value z (hj j) (mj j)
  rw [← neg_sub, hE']
  simp only [neg_mul, Finset.sum_neg_distrib]

end Inherited

/-- Waldspurger's Lemma 5.5, from the varying-test induction of §5.3
applied to the whole group, given bijective heights for the whole charts. -/
theorem inheritedAveraging_of_faceAverage (h : FaceAverageStatement.{i,x,y,r,u,u',w})
    (hc : ChartHeightStatement.{i,x,y,r,u,w}) (hc' : ChartHeightStatement.{i,x,y,r,u',w}) :
    InheritedAveragingStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he h₀ hv hd Y Y' Z U U' φ
  have hb := hc hp hr he h₀ Y
  have hb' := hc' hp hr he h₀ Y'
  obtain ⟨-, n, a, -, hD, hD', hadm⟩ := h hp hr he h₀ hv hd he h₀ hv hd hd
    (Y.topSlice hb U d) (Y'.topSlice hb' U' d) U U' (Inherited.At.Inclusion.refl U)
    (Inherited.At.Inclusion.refl U') (fun _ σ y => φ (σ⁻¹ y))
  exact ⟨n, fun j => (a j).neg, Inherited.expands_of_descends hb U φ hD,
    Inherited.expands_of_descends hb' U' φ hD', hadm⟩

end Langlands.Endoscopy.Weighted.Facet
