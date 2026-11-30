import Langlands.GroupScheme.Rational.RootHeisenbergChartLie
import Langlands.GroupScheme.VectorBilinearCoordinateNormalForm
import Langlands.GroupScheme.IntegralModel.VectorModelLieComparison

/-! # Adapted chart data from lattice subgroups

Let `N` be a Heisenberg normal form of a multipliable root group `U` over a field `k`, with
natural vector coordinates in which the cocycle is bilinear, and let `A` be a domain with
fraction field `K ⊇ k`. Let `R` be a subgroup of `U(K)` such that the vector chart
coordinates of the points of `R` are exactly the lattice `B_V Aᵈ`, a point with vanishing vector
chart coordinate lies in `R` if and only if its central chart coordinate lies in the lattice
`B_W Aᵐ`, and `R` is stable under the scalings `(x, w) ↦ (u x, u² w)` by units `u` of `A`. Then
`R` is the group of integral points of the model of some adapted chart data. This needs every
element of `A` to be a sum of two units and a unit `u` with `1 - u` a unit.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    (hb : IsBilinearVectorPairing e e' N.cocycle)

section ChartEquiv

variable (K : Type u) [Field K] [Algebra k K]

include he he' hb

/-- **Chart coordinates of the rational points of `U_K`**, read in `K`, as an isomorphism with
the vector bilinear coordinate group with the chart coefficients. -/
def ratChartEquiv : rationalPoints (GaloisPointComparison.baseChanged k K U) ≃*
    VectorBilinearCoordinate.Coordinates
      (fun i j l => algebraMap k K (N.chartCoefficients e e' i j l)) :=
  (basePointsEquiv he he' hb (Over.mk (𝟙 _))).trans
    (VectorBilinearCoordinate.Coordinates.mapEquiv
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv (fun i j l => by
        change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (N.chartCoeff (e := e) (e' := e')
          ((Over.map (Spec.algebraMap k K)).obj (Over.mk (𝟙 _))) i j l) = _
        rw [chartCoeff_map_eq]
        exact ΓSpecIso_hom_testRingHom_self _))

theorem vec_ratChartEquiv (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    (ratChartEquiv he he' hb K g).vec = chartVec he he' hb g := rfl

theorem center_ratChartEquiv (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    (ratChartEquiv he he' hb K g).center = chartCenter he he' hb g := rfl

omit [Algebra k K] in
include he he' hb in
/-- **Points of `U_K` with vanishing vector chart coordinates.** They are the images of the
points of `U₂(K)`, and their central chart coordinates are the coordinates of these points in
the coordinates `e'` extended to `K`. -/
theorem exists_eq_map_inclusion_of_chartVec_eq_zero [Algebra k K]
    (g : rationalPoints (GaloisPointComparison.baseChanged k K U))
    (hg : chartVec he he' hb g = 0) :
    ∃ w : rationalPoints (GaloisPointComparison.baseChanged k K U₂),
      g = rationalPoints.map ((GroupScheme.baseChange (GaloisPointComparison.baseMap k K)).map
        N.inclusion) w ∧
      chartCenter he he' hb g =
        rationalCoordinateVector (vectorBaseChangeCoordinates e' K) w := by
  set p := basePointsEquiv he he' hb (Over.mk (𝟙 _)) g with hp
  have hpv : p.vec = 0 := by
    funext l
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
      ((congrFun hg l).trans (map_zero _).symm)
  set w₀ := (e' ((Over.map (Spec.algebraMap k K)).obj (Over.mk (𝟙 _)))).symm
    (Multiplicative.ofAdd p.center) with hw₀
  have hbc : GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U (Over.mk (𝟙 _)) g =
      w₀ ≫ N.inclusion.hom.hom := by
    have h1 : GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U (Over.mk (𝟙 _)) g =
        N.chartEquiv he he' hb _ p := by
      rw [hp, basePointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [h1, ← chartEquiv_zero_vec he he' hb, hw₀, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    congr 1
    exact VectorBilinearCoordinate.Coordinates.ext hpv rfl
  refine ⟨(GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U₂ (Over.mk (𝟙 _))).symm w₀,
    ?_, ?_⟩
  · apply (GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U (Over.mk (𝟙 _))).injective
    rw [hbc, rationalPoints.map_apply, GroupScheme.baseChangePointsEquiv_comp,
      MulEquiv.apply_symm_apply]
  · funext l
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (p.center l) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((e' _ (GroupScheme.baseChangePointsEquiv
        (Spec.algebraMap k K) U₂ (Over.mk (𝟙 _))
          ((GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U₂ (Over.mk (𝟙 _))).symm
            w₀))).toAdd l)
    rw [MulEquiv.apply_symm_apply, hw₀, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- **Vector chart coordinates are regular functions.** Each vector chart coordinate of the
rational points of `U_K` is the value of a regular function on `U_K`: the coordinate of the
universal point. -/
theorem exists_chartVec_eq_evaluation (l : Fin d) :
    ∃ f : Γ((GaloisPointComparison.baseChanged k K U).X.left, ⊤),
      ∀ g : rationalPoints (GaloisPointComparison.baseChanged k K U),
        chartVec he he' hb g l =
          (GaloisPointComparison.baseChanged k K U).affinePointEvaluation (CommAlgCat.of K K)
            (GaloisPointComparison.rationalCoeffEquiv K _ g) f := by
  refine ⟨(basePointsEquiv he he' hb (GaloisPointComparison.baseChanged k K U).X (𝟙 _)).vec l,
    fun g => ?_⟩
  have h := basePointsEquiv_naturality he he' hb g (𝟙 _)
  rw [Category.comp_id] at h
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    ((basePointsEquiv he he' hb (Over.mk (𝟙 _)) g).vec l) = _
  rw [h]
  simp only [GroupScheme.affinePointEvaluation, GaloisPointComparison.rationalCoeffEquiv_left]
  rfl

end ChartEquiv

section TorusAction

omit he he' hb in
/-- The value of the character `2 • a` on a test point of the torus is the square of the value
of `a`. -/
theorem gm_pointsEquiv_two_nsmul (T : Over (Spec (CommRingCat.of k))) (s : T ⟶ S.X) :
    (Gm.pointsEquiv _ T (s ≫ (CommGroupScheme.groupHom (2 • a)).hom.hom) : Γ(T.left, ⊤)) =
      (Gm.pointsEquiv _ T (s ≫ (CommGroupScheme.groupHom a).hom.hom) : Γ(T.left, ⊤)) ^ 2 := by
  rw [two_nsmul, comp_groupHom_add, map_mul, Units.val_mul, sq]

include he he' hb in
/-- **The torus acts on chart coordinates by scaling.** A test point `s` of the split torus,
acting by conjugation `g ↦ s g s⁻¹`, scales the vector chart coordinates by the value of `a` at
`s` and the central chart coordinates by its square, for weight vector coordinates. -/
theorem act_chartEquiv (heW : IsWeightVectorCoordinates C.action a e)
    (he'W : IsWeightVectorCoordinates (subgroupAction i (2 • a) j₂ hj₂) (2 • a) e')
    (T : Over (Spec (CommRingCat.of k))) (s : T ⟶ S.X)
    (p : VectorBilinearCoordinate.Coordinates (N.chartCoeff (e := e) (e' := e') T)) :
    (subgroupAction i a j hj).act s (N.chartEquiv he he' hb T p) =
      N.chartEquiv he he' hb T
        ⟨(Gm.pointsEquiv _ T (s ≫ (CommGroupScheme.groupHom a).hom.hom) : Γ(T.left, ⊤)) • p.vec,
          (Gm.pointsEquiv _ T (s ≫ (CommGroupScheme.groupHom a).hom.hom) : Γ(T.left, ⊤)) ^ 2 •
            p.center⟩ := by
  rw [chartEquiv_apply, chartEquiv_apply, testChartPoint, testChartPoint,
    AutomorphicAction.act_mul_right, N.act_inclusion, N.act_sec]
  congr 1
  · congr 1
    apply (e' T).injective
    rw [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [he'W.2, MulEquiv.apply_symm_apply, toAdd_ofAdd, toAdd_ofAdd, gm_pointsEquiv_two_nsmul]
  · congr 1
    apply (e T).injective
    rw [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [heW.2, MulEquiv.apply_symm_apply, toAdd_ofAdd, toAdd_ofAdd]

include he he' hb in
/-- **The torus acts on the chart coordinates of `K`-points by scaling.** For a `K`-point `s`
of the split torus, the conjugate `s g s⁻¹` of a `K`-point `g` of `U` has vector chart
coordinates scaled by the value of `a` at `s` and central chart coordinates scaled by its
square. -/
theorem chart_act_baseChangeCoeff (K : Type u) [Field K] [Algebra k K]
    (heW : IsWeightVectorCoordinates C.action a e)
    (he'W : IsWeightVectorCoordinates (subgroupAction i (2 • a) j₂ hj₂) (2 • a) e')
    (s : (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k K)) ⟶ S.X)
    (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartVec he he' hb ((GaloisPointComparison.baseChangeCoeffEquiv k K U).symm
        ((subgroupAction i a j hj).act s (GaloisPointComparison.baseChangeCoeffEquiv k K U g))) =
      (Lie.characterValue a s : K) • chartVec he he' hb g ∧
    chartCenter he he' hb ((GaloisPointComparison.baseChangeCoeffEquiv k K U).symm
        ((subgroupAction i a j hj).act s (GaloisPointComparison.baseChangeCoeffEquiv k K U g))) =
      (Lie.characterValue a s : K) ^ 2 • chartCenter he he' hb g := by
  obtain ⟨p, hp⟩ : ∃ p, GaloisPointComparison.baseChangeCoeffEquiv k K U g =
      N.chartEquiv he he' hb _ p :=
    ⟨(N.chartEquiv he he' hb _).symm (GaloisPointComparison.baseChangeCoeffEquiv k K U g),
      (MulEquiv.apply_symm_apply _ _).symm⟩
  constructor
  · rw [chartVec_eq_coeff he he' hb K, chartVec_eq_coeff he he' hb K, MulEquiv.apply_symm_apply,
      hp, act_chartEquiv he he' hb heW he'W, MulEquiv.symm_apply_apply,
      MulEquiv.symm_apply_apply]
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (map_mul (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom _ _).trans rfl
  · rw [chartCenter_eq_coeff he he' hb K, chartCenter_eq_coeff he he' hb K,
      MulEquiv.apply_symm_apply, hp, act_chartEquiv he he' hb heW he'W,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    refine (map_mul (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom _ _).trans ?_
    exact congrArg (· * _) ((map_pow (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom _ 2).trans rfl)

include he he' hb in
/-- **The torus acts on the chart coordinates of rational points by scaling.** For a rational
point `s` of the split torus, the conjugate `s g s⁻¹` of a rational point `g` of `U` has vector
chart coordinates scaled by `a(s)`. -/
theorem ratVec_act (heW : IsWeightVectorCoordinates C.action a e)
    (he'W : IsWeightVectorCoordinates (subgroupAction i (2 • a) j₂ hj₂) (2 • a) e')
    (s : rationalPoints S.toGrp) (g : rationalPoints U) :
    ratVec he he' hb ((subgroupAction i a j hj).act s g) =
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm a) s : k) •
        ratVec he he' hb g := by
  obtain ⟨p, rfl⟩ : ∃ p, N.chartEquiv he he' hb (Over.mk (𝟙 _)) p = g :=
    ⟨(N.chartEquiv he he' hb _).symm g, MulEquiv.apply_symm_apply _ _⟩
  funext l
  simp only [ratVec, Pi.smul_apply, smul_eq_mul]
  rw [act_chartEquiv he he' hb heW he'W, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact (map_mul (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom _ _).trans rfl

end TorusAction

section Existence

variable {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Algebra k K]

include he he' hb in
/-- **Adapted chart data from lattice subgroups.** A subgroup `R` of `U_K(K)` whose vector
chart coordinates are exactly `B_V Aᵈ`, whose points with vanishing vector chart coordinate are
exactly those with central chart coordinate in `B_W Aᵐ`, and which is stable under the unit
scalings `(x, w) ↦ (u x, u² w)`, is the group of integral points of the model of adapted chart
data, provided every element of `A` is a sum of two units and some unit `u` has `1 - u` a
unit. -/
theorem exists_adaptedChart_of_subgroup
    (R : Subgroup (rationalPoints (GaloisPointComparison.baseChanged k K U)))
    (BV : (Matrix (Fin d) (Fin d) K)ˣ) (BW : (Matrix (Fin m) (Fin m) K)ˣ)
    (hV : ∀ g ∈ R, ∃ a : Fin d → A, chartVec he he' hb g =
      VectorBilinearCoordinate.matrixVec (fun i j => (BV : Matrix (Fin d) (Fin d) K) i j)
        (fun i => algebraMap A K (a i)))
    (hV' : ∀ a : Fin d → A, ∃ g ∈ R, chartVec he he' hb g =
      VectorBilinearCoordinate.matrixVec (fun i j => (BV : Matrix (Fin d) (Fin d) K) i j)
        (fun i => algebraMap A K (a i)))
    (hW : ∀ g, chartVec he he' hb g = 0 → (g ∈ R ↔ ∃ b : Fin m → A, chartCenter he he' hb g =
      VectorBilinearCoordinate.matrixVec (fun i j => (BW : Matrix (Fin m) (Fin m) K) i j)
        (fun l => algebraMap A K (b l))))
    (hscale : ∀ u : Aˣ, ∀ g ∈ R, ∃ g' ∈ R,
      chartVec he he' hb g' = algebraMap A K u • chartVec he he' hb g ∧
        chartCenter he he' hb g' = algebraMap A K u ^ 2 • chartCenter he he' hb g)
    (hsum : ∀ a : A, ∃ u u' : Aˣ, a = u + u') (hunit : ∃ u : Aˣ, IsUnit (1 - (u : A))) :
    ∃ D : N.AdaptedChart e e' A K, R = (D.model he he' hb).integralPoints := by
  classical
  let Φ := ratChartEquiv he he' hb K
  let R' : Subgroup (VectorBilinearCoordinate.Coordinates
      (fun i j l => algebraMap k K (N.chartCoefficients e e' i j l))) := R.map Φ.toMonoidHom
  have hmem : ∀ p, p ∈ R' ↔ Φ.symm p ∈ R := by
    intro p
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      exact hg
    · intro hp
      exact ⟨Φ.symm p, hp, Φ.apply_symm_apply p⟩
  obtain ⟨q, cA, hcompat, hR⟩ := VectorBilinearCoordinate.exists_quadMap_of_subgroup R' BV BW
    (fun p hp => by
      obtain ⟨g, hg, rfl⟩ := hp
      exact hV g hg)
    (fun a => by
      obtain ⟨g, hg, hgv⟩ := hV' a
      exact ⟨Φ g, ⟨g, hg, rfl⟩, hgv⟩)
    (fun w => by
      rw [hmem]
      have hv : chartVec he he' hb (Φ.symm ⟨0, w⟩) = 0 := by
        rw [← vec_ratChartEquiv, MulEquiv.apply_symm_apply]
      rw [hW _ hv]
      have hc : chartCenter he he' hb (Φ.symm ⟨0, w⟩) = w := by
        rw [← center_ratChartEquiv, MulEquiv.apply_symm_apply]
      rw [hc])
    (fun u p hp => by
      obtain ⟨g, hg, rfl⟩ := hp
      obtain ⟨g', hg', hv, hc⟩ := hscale u g hg
      refine ⟨g', hg', ?_⟩
      apply VectorBilinearCoordinate.Coordinates.ext
      · exact hv
      · exact hc)
    hsum hunit
  refine ⟨⟨BV, BW, q, cA, hcompat⟩, ?_⟩
  ext g
  rw [AdaptedChart.mem_integralPoints_iff]
  have hg : g ∈ R ↔ Φ g ∈ R' := by
    rw [hmem, MulEquiv.symm_apply_apply]
  rw [hg, hR]
  rfl

end Existence

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
