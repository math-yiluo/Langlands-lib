import Langlands.Stabilization.Local.WeightedReal.EquisingularLimit
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.LinearAlgebra.GMFamilyChamberFaces
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # The equisingular case of the real perturbation formulas

Without real roots of the centralizer, the correction families are the
constant `1`, so Arthur's and the modified perturbation sums reduce to the
term of the Levi space `a`, whose value at height zero is `equisingularJ`.
Under a uniform bound on the perturbed weighted orbit measures, dominated
convergence gives the limits along the regular approach (MW II.1.2, II.1.5). -/

noncomputable section

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Stabilization.Local.Weighted
open scoped RealInnerProductSpace Topology Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Combinatorics

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The roots vanishing on `leviSpaceOf R q` are those orthogonal to `q`. -/
lemma filter_restrictedRoot_leviSpaceOf (R : Finset E) (q : E) :
    (R.filter fun β => restrictedRoot (leviSpaceOf R q) β = 0) =
      R.filter fun β => ⟪β, q⟫ = 0 := by
  refine Finset.filter_congr fun β hb => ⟨fun h => ?_,
    restrictedRoot_eq_zero_of_pairing_eq_zero rfl hb⟩
  exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mp h q (isRegular_leviSpaceOf q).1

/-- The volume of the point of the zero inner product space is one. -/
lemma volume_real_singleton_of_subsingleton (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Subsingleton V] : (volume : Measure V).real {0} = 1 := by
  have hb := (stdOrthonormalBasis ℝ V).volume_parallelepiped
  obtain ⟨y, hy⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := (volume : Measure V))
    (s := parallelepiped (stdOrthonormalBasis ℝ V)) (by rw [hb]; exact one_ne_zero)
  have he : parallelepiped (stdOrthonormalBasis ℝ V) = {0} :=
    Set.Subsingleton.eq_singleton_of_mem Set.subsingleton_of_subsingleton
      (Subsingleton.elim y 0 ▸ hy)
  rw [he] at hb
  simp [Measure.real, hb]

/-- A point of a nonzero inner product space has volume zero. -/
lemma volume_real_singleton_of_nontrivial (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] : (volume : Measure V).real {0} = 0 := by
  simp [Measure.real]

/-- The Levi coefficient of the constant family `1`: one for `L = a`, zero
for every other Levi space. -/
theorem leviCorrection_const_one {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    leviCorrection R a L (fun _ _ => 1) = if L = a then 1 else 0 := by
  obtain ⟨x, hx, rfl⟩ := (mem_leviSpaces_iff_exists_point hR ha).mp hL
  have hQ : posSet R x ∈ faces R a := mem_faces_iff.mpr ⟨x, hx, rfl⟩
  have hfil := leviRoots_posSet_eq_filter hR x
  have hu : (R.filter fun β => restrictedRoot (leviSpaceOf R x) β = 0) =
      leviRoots R (posSet R x) := by
    rw [hfil]; exact filter_restrictedRoot_leviSpaceOf R x
  have hU : IsRootSet (leviRoots R (posSet R x)) := isRootSet_leviRoots hR hQ
  have hA : IsLeviSpace (leviRoots R (posSet R x)) a :=
    isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have hc : centralSpace (leviRoots R (posSet R x)) = leviSpaceOf R x := by
    rw [hfil]; rfl
  have h1 : (fun (_ : Finset E) (_ : StrongDual ℝ a) => (1 : ℂ)) =
      heightFamily a (fun _ => 0) := by
    funext S Λ; simp [heightFamily]
  have hpos : IsPositiveOrthogonalSet (leviRoots R (posSet R x)) a (-(fun _ => (0 : a))) :=
    fun _ _ _ _ _ _ => ⟨0, le_rfl, by simp⟩
  unfold leviCorrection
  rw [hu, h1, ← twistedWeight_eq_familyZeroValue, weightHull.{0} _ a hU hA _ hpos]
  have hne : Nonempty (parabolics (leviRoots R (posSet R x)) a) := by
    obtain ⟨q, hq⟩ := exists_isRegular (leviRoots R (posSet R x)) a
    exact ⟨⟨_, mem_parabolics_iff.mpr ⟨q, hq, rfl⟩⟩⟩
  have hle : leviSpaceOf R x ≤ a := leviSpaceOf_le_of_mem ha hx
  have hrel : relativeSpace (leviRoots R (posSet R x)) a = a ⊓ (leviSpaceOf R x)ᗮ := by
    simp only [relativeSpace, hc]
  simp only [projectedWeight, arthurWeight, neg_zero, ZeroMemClass.coe_zero,
    map_zero, Set.range_const, convexHull_singleton]
  split_ifs with h
  · have hb : relativeSpace (leviRoots R (posSet R x)) a = ⊥ := by
      rw [hrel, h, Submodule.inf_orthogonal_eq_bot]
    have : Subsingleton (relativeSpace (leviRoots R (posSet R x)) a) :=
      Submodule.subsingleton_iff_eq_bot.mpr hb
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    exact_mod_cast volume_real_singleton_of_subsingleton _
  · have hb : relativeSpace (leviRoots R (posSet R x)) a ≠ ⊥ := by
      intro hb
      apply h
      have := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
      rw [inf_comm, ← hrel, hb, sup_bot_eq] at this
      exact this
    have : Nontrivial (relativeSpace (leviRoots R (posSet R x)) a) :=
      Submodule.nontrivial_iff_ne_bot.mpr hb
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    exact_mod_cast volume_real_singleton_of_nontrivial _

end Combinatorics

section Families

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p : rationalPoints M}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- With zero coefficients every root factor is one. -/
lemma correctionFamily_zero_coeff (b : a → ℝ) : correctionFamily a 0 b = fun _ _ => 1 := by
  funext S Λ
  simp [correctionFamily, rootCorrection]

namespace RealCorrection

variable (C : RealCorrection D p R a)

/-- Descending over no real roots gives the zero vector system. -/
lemma descendVector_empty (ρ : C.B → C.B) : C.descendVector ∅ ρ = 0 := by
  funext α
  simp [descendVector, projectedRho]

lemma original_eq_zero (h : C.realRoots = ∅) : C.original = 0 := by
  have hi : indivisibleRoots C.realRoots = ∅ := by
    rw [h]; simp [indivisibleRoots]
  rw [original, hi, descendVector_empty]

lemma modified_eq_zero (h : C.realRoots = ∅) : C.modified = 0 := by
  rw [modified, h, descendVector_empty]

lemma arthurFamily_eq_one (h : C.realRoots = ∅) (H : a) :
    C.arthurFamily H = fun _ _ => 1 := by
  rw [arthurFamily, C.original_eq_zero h, correctionFamily_zero_coeff]

lemma mwFamily_eq_one (h : C.realRoots = ∅) (H : a) :
    C.mwFamily H = fun _ _ => 1 := by
  rw [mwFamily, C.modified_eq_zero h, correctionFamily_zero_coeff]

end RealCorrection

end Families

section Sums

open scoped CategoryTheory.MonObj

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Character-weighted orbit functions at equal points agree. -/
lemma weightedOrbit_congr {Γ : Type} [Group Γ] {Y : Type} (B : TwistedSpace Γ Y) {y y' : Y}
    (hy : y = y') {H : Subgroup Γ} (h : H ≤ B.centralizer y) (h' : H ≤ B.centralizer y')
    (χ : Γ →* ℂˣ) (f : Y → ℂ) : weightedOrbit B y h χ f = weightedOrbit B y' h' χ f := by
  subst hy; rfl

/-- Descended functions of equal functions agree. -/
lemma descend_congr {Γ : Type} [Group Γ] (H : Subgroup Γ) {A : Type} {F F' : Γ → A}
    (hF : F = F') (h : ∀ (z : H) x, F (z.val * x) = F x) (h' : ∀ (z : H) x, F' (z.val * x) = F' x) :
    descend H F h = descend H F' h' := by
  subst hF; rfl

namespace RealJData

variable (X : RealJData D R a)

/-- The Levi space `a` itself, as a member of `leviSpaces R a`. -/
def selfLevi : leviSpaces R a := ⟨a, self_mem_leviSpaces X.A.roots X.A.flat⟩

lemma leviCorrection_one (L : leviSpaces R a) :
    leviCorrection R a L.val (fun _ _ => 1) = if L = X.selfLevi then 1 else 0 := by
  rw [leviCorrection_const_one X.A.roots X.A.flat L.property]
  congr 1
  exact propext ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

variable [MeasurableSpace E] [BorelSpace E]

lemma quotientWeight_self (p : rationalPoints M) :
    X.quotientWeight p X.selfLevi = X.A.orbitWeight volume (X.C p) := by
  unfold quotientWeight RealParabolicHeights.orbitWeight
  refine descend_congr _ ?_ _ _
  funext g
  simp [weight, selfLevi]

/-- At height zero the density of the term at `a` is the equisingular density. -/
lemma density_zero_self (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (f : rationalPoints G → ℂ) :
    X.density w p f 0 X.selfLevi = equisingularDensity X.A volume (X.C p) w f := by
  funext q
  unfold density equisingularDensity
  rw [X.quotientWeight_self,
    weightedOrbit_congr _ (by rw [X.exp_zero, one_mul]) _ (D.stabilizer_le (X.C p))]

variable [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)]
  (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
  (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p)) [dg.IsHaarMeasure]
  [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))

/-- A perturbation sum of the constant family `1` is its term at `a`. -/
lemma perturbationSum_one (r : a → Finset E → StrongDual ℝ a → ℂ)
    (hr : ∀ H, r H = fun _ _ => 1) (H : a) :
    X.perturbationSum w p dg dh f r H = X.perturbedJ w p dg dh f H X.selfLevi := by
  unfold perturbationSum
  rw [Finset.sum_eq_single X.selfLevi]
  · simp [hr, X.leviCorrection_one]
  · intro L _ hL
    simp [hr, X.leviCorrection_one, hL]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mwSum_eq (h : (X.correction p).realRoots = ∅) (H : a) :
    X.mwSum w p dg dh f H = X.perturbedJ w p dg dh f H X.selfLevi :=
  X.perturbationSum_one w p dg dh f _ ((X.correction p).mwFamily_eq_one h) H

lemma arthurSum_eq (h : (X.correction p).realRoots = ∅) (H : a) :
    X.arthurSum w p dg dh f H = X.perturbedJ w p dg dh f H X.selfLevi :=
  X.perturbationSum_one w p dg dh f _ ((X.correction p).arthurFamily_eq_one h) H

lemma perturbedJ_zero_self (he : Equisingular D (X.C p)) :
    X.perturbedJ w p dg dh f 0 X.selfLevi =
      equisingularJ X.A volume (X.C p) he ((X.measures p).orbit dg dh) w f := by
  unfold perturbedJ equisingularJ
  rw [X.density_zero_self w p f.val, X.exp_zero, one_mul]

end RealJData

end Sums

section Limits

open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

/-- The value of a character-weighted orbit function at a coset. -/
lemma weightedOrbit_mk {Γ : Type} [Group Γ] {Y : Type} (B : TwistedSpace Γ Y) (y : Y)
    {H : Subgroup Γ} (h : H ≤ B.centralizer y) (χ : Γ →* ℂˣ) (f : Y → ℂ) (x : Γ) :
    weightedOrbit B y h χ f (Quotient.mk _ x) =
      if H ≤ χ.ker then (χ x : ℂ) * f (B.conj x y) else 0 := by
  unfold weightedOrbit
  split_ifs <;> rfl

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Twisted conjugation of a fixed point is continuous in the conjugating element. -/
lemma continuous_conj_left (y : rationalPoints G) :
    Continuous (fun x : rationalPoints G => (rationalTwist θ).conj x y) := by
  change Continuous (fun x : rationalPoints G => x⁻¹ * y * rationalPoints.map θ.hom x)
  exact (continuous_id.inv.mul continuous_const).mul (continuous_rationalPointMap ℝ θ.hom.hom.hom)

/-- For continuous `ω` and `f` the weighted orbit function is continuous on the quotient. -/
lemma continuous_weightedOrbit_rational (w : rationalPoints G →* ℂˣ) (y : rationalPoints G)
    {H : Subgroup (rationalPoints G)} (hy : H ≤ (rationalTwist θ).centralizer y)
    (hw : Continuous (fun x => (w x : ℂ))) (f : rationalPoints G → ℂ) (hf : Continuous f) :
    Continuous (weightedOrbit (rationalTwist θ) y hy w f) := by
  unfold weightedOrbit
  split_ifs
  · exact Continuous.quotient_lift (hw.mul (hf.comp (continuous_conj_left y))) _
  · exact continuous_const

namespace RealJData

variable (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)

/-- The perturbed point depends continuously on the height. -/
lemma continuous_point : Continuous (fun H : a => D.point (X.exp H * p)) := by
  have hj : Continuous (fun x : rationalPoints M => rationalPoints.map D.j x) :=
    continuous_rationalPointMap ℝ D.j.hom.hom
  have he : (fun H : a => D.point (X.exp H * p)) =
      fun H => rationalPoints.map D.j (X.exp H) * (rationalPoints.map D.j p * D.z) := by
    funext H
    simp only [LeviChart.point, map_mul, mul_assoc]
  rw [he]
  exact (hj.comp X.continuous_exp).mul continuous_const

lemma continuous_conj_point (x : rationalPoints G) :
    Continuous (fun H : a => (rationalTwist θ).conj x (D.point (X.exp H * p))) := by
  change Continuous (fun H : a => x⁻¹ * D.point (X.exp H * p) * rationalPoints.map θ.hom x)
  exact (continuous_const.mul (X.continuous_point p)).mul continuous_const

variable [MeasurableSpace E] [BorelSpace E]

/-- At a fixed coset the density is continuous in the height. -/
lemma continuous_density_apply (f : rationalPoints G → ℂ) (hf : Continuous f)
    (L : leviSpaces R a) (q : LeftQuotient (D.stabilizer (X.C p))) :
    Continuous (fun H => X.density w p f H L q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    unfold density
    simp only [weightedOrbit_mk]
    by_cases hk : D.stabilizer (X.C p) ≤ w.ker
    · simp only [hk, ite_true]
      exact (continuous_const.mul (hf.comp (X.continuous_conj_point p x))).mul continuous_const
    · simp only [hk, ite_false, zero_mul]
      exact continuous_const

lemma aestronglyMeasurable_density (hw : Continuous (fun x => (w x : ℂ)))
    (hm : ∀ L, Measurable (X.quotientWeight p L)) (f : rationalPoints G → ℂ) (hf : Continuous f)
    (H : a) (L : leviSpaces R a) (ν : Measure (LeftQuotient (D.stabilizer (X.C p)))) :
    AEStronglyMeasurable (X.density w p f H L) ν :=
  ((continuous_weightedOrbit_rational w _ _ hw f hf).measurable.mul
    (Complex.measurable_ofReal.comp (hm L))).aestronglyMeasurable

/-- The density is bounded by `C F` once `|ω| |v_L|` is bounded by `F` on the
points carried into the support of `f`, and `‖f‖ ≤ C`. -/
lemma norm_density_le (f : rationalPoints G → ℂ) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    {F : LeftQuotient (D.stabilizer (X.C p)) → ℝ} (hF0 : ∀ q, 0 ≤ F q) (H : a)
    (L : leviSpaces R a)
    (hb : ∀ x, (rationalTwist θ).conj x (D.point (X.exp H * p)) ∈ tsupport f →
      ‖(w x : ℂ)‖ * |X.weight L x| ≤ F (leftQuotientMap _ x))
    (q : LeftQuotient (D.stabilizer (X.C p))) :
    ‖X.density w p f H L q‖ ≤ C * F q := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  induction q using Quotient.inductionOn with
  | h x =>
    unfold density
    rw [weightedOrbit_mk]
    split_ifs
    · change ‖(w x : ℂ) * f ((rationalTwist θ).conj x (D.point (X.exp H * p))) *
        ((X.weight L x : ℝ) : ℂ)‖ ≤ C * F (Quotient.mk _ x)
      by_cases hs : (rationalTwist θ).conj x (D.point (X.exp H * p)) ∈ tsupport f
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖(w x : ℂ)‖ * ‖f ((rationalTwist θ).conj x (D.point (X.exp H * p)))‖ *
              |X.weight L x|
            = ‖f ((rationalTwist θ).conj x (D.point (X.exp H * p)))‖ *
                (‖(w x : ℂ)‖ * |X.weight L x|) := by ring
          _ ≤ C * F (Quotient.mk _ x) :=
            mul_le_mul (hC _) (hb x hs) (by positivity) hC0
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg hC0 (hF0 _)
    · rw [zero_mul, norm_zero]
      exact mul_nonneg hC0 (hF0 _)

end RealJData

end Limits

open scoped CategoryTheory.MonObj in
/-- **The equisingular case of the real perturbation formulas**
(`EquisingularLimitStatement`): part (A) from the constant correction families,
part (B) by dominated convergence with the bound `‖f‖∞ F`. -/
theorem equisingularLimit {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
    {τ : M ≅ M} {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom G.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (he : Equisingular D (X.C p)) : EquisingularLimitStatement V X w p he := by
  intro h
  refine ⟨fun dg dh _ _ f => ⟨?_, ⟨X.selfLevi, rfl, X.mwSum_eq w p dg dh f h⟩, ?_⟩, ?_⟩
  · funext H
    rw [X.mwSum_eq w p dg dh f h, X.arthurSum_eq w p dg dh f h]
  · rw [X.mwSum_eq w p dg dh f h, X.perturbedJ_zero_self w p dg dh f he]
  intro hw hm hdisc dg dh _ _ hdom f ν J
  have : (regularApproach R a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (dense_inner_ne_zero ((restrictedRoots a R).erase 0) (Finset.notMem_erase _ _) 0)
  have : (regularApproach R a).IsCountablyGenerated := by
    unfold regularApproach
    infer_instance
  have hfc : Continuous f.val := f.contMDiff.continuous
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support f.hasCompactSupport
  obtain ⟨F, hF0, hFi, hFb⟩ := hdom (tsupport f.val) f.hasCompactSupport
  have hbound : ∀ᶠ H in regularApproach R a, ∀ L q,
      ‖X.density w p f.val H L q‖ ≤ C * F q := by
    filter_upwards [hFb] with H hH L q
    exact X.norm_density_le w p f.val hC hF0 H L (fun x hx => hH L x hx) q
  have hmeas : ∀ H L, AEStronglyMeasurable (X.density w p f.val H L) ν :=
    fun H L => X.aestronglyMeasurable_density w p hw hm f.val hfc H L ν
  have hlim : ∀ q, Tendsto (fun H => X.density w p f.val H X.selfLevi q)
      (regularApproach R a) (𝓝 (equisingularDensity X.A volume (X.C p) w f.val q)) := by
    intro q
    rw [← X.density_zero_self w p f.val]
    exact ((X.continuous_density_apply w p f.val hfc _ q).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hint : ∀ᶠ H in regularApproach R a, ∀ L : leviSpaces R a,
      Integrable (X.density w p f.val H L) ν := by
    filter_upwards [hbound] with H hH L
    exact (hFi.const_mul C).mono' (hmeas H L) (Eventually.of_forall (hH L))
  have hint0 : Integrable (equisingularDensity X.A volume (X.C p) w f.val) ν := by
    refine (hFi.const_mul C).mono' ?_ (Eventually.of_forall fun q => ?_)
    · rw [← X.density_zero_self w p f.val]
      exact hmeas 0 X.selfLevi
    · exact le_of_tendsto (hlim q).norm (hbound.mono fun H hH => hH _ q)
  have hDCT : Tendsto (fun H => ∫ q, X.density w p f.val H X.selfLevi q ∂ν)
      (regularApproach R a) (𝓝 (∫ q, equisingularDensity X.A volume (X.C p) w f.val q ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun q => C * F q)
      (Eventually.of_forall fun H => hmeas H X.selfLevi)
      (hbound.mono fun H hH => Eventually.of_forall (hH _))
      (hFi.const_mul C) (Eventually.of_forall hlim)
  have hmw : Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 J) := by
    have hs : X.mwSum w p dg dh f = fun H => X.perturbedJ w p dg dh f H X.selfLevi :=
      funext (X.mwSum_eq w p dg dh f h)
    rw [hs]
    exact ((Complex.continuous_ofReal.tendsto _).comp hdisc).mul hDCT
  have har : Tendsto (X.arthurSum w p dg dh f) (regularApproach R a) (𝓝 J) := by
    have hs : X.arthurSum w p dg dh f = X.mwSum w p dg dh f :=
      funext fun H => by rw [X.arthurSum_eq w p dg dh f h, X.mwSum_eq w p dg dh f h]
    rw [hs]
    exact hmw
  exact ⟨hint, hint0, har, hmw, har.limUnder_eq, hmw.limUnder_eq⟩

end Langlands.Stabilization.Local.WeightedReal
