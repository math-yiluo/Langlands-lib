import Langlands.Stabilization.Geometric.KGroupCentre
import Langlands.Stabilization.Geometric.HeightDomain
import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.Global.AdelicLocalInclusion
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Rational points bounded outside a finite set of places have height zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj NNReal

universe u

namespace Langlands.Stabilization.Geometric

section Bounded

variable {K : Type u} [Field K] [CharZero K] [TopologicalSpace K]

/-- Over a Hausdorff topological field the point topology of a component is Hausdorff. -/
theorem Component.t2Space_points [T2Space K] (C : Component K) :
    letI := C.pointTopology
    T2Space C.points := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  exact Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space K C.G

/-- A point is bounded exactly when it lies in a compact subgroup. -/
theorem Component.isBoundedPoint_iff [IsTopologicalRing K] [T2Space K] (C : Component K)
    (x : C.points) :
    C.IsBoundedPoint x ↔
      letI := C.pointTopology
      ∃ H : Subgroup C.points, IsCompact (H : Set C.points) ∧ x ∈ H := by
  let := C.pointTopology
  have := C.isTopologicalGroup_points
  have := C.t2Space_points
  constructor
  · rintro ⟨s, hs, hpow⟩
    refine ⟨(Subgroup.zpowers x).topologicalClosure, ?_,
      Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)⟩
    have hsub : ((Subgroup.zpowers x : Subgroup C.points) : Set C.points) ⊆ s := by
      rintro _ ⟨n, rfl⟩
      exact hpow n
    refine hs.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) ?_
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal hsub hs.isClosed
  · rintro ⟨H, hH, hx⟩
    exact ⟨H, hH, fun n => zpow_mem hx n⟩

end Bounded

section Places

variable {F : Type u} [Field F] [NumberField F]

/-- Every completion of a number field is Hausdorff. -/
instance AtPlace.t2Space : (v : Place F) → T2Space (AtPlace F v)
  | .inl w => inferInstanceAs (T2Space w.Completion)
  | .inr v => inferInstanceAs (T2Space (FiniteCompletion F v))

end Places

section Local

variable {F : Type u} [Field F] [NumberField F] {v : Place F}
  {C : Component F} {D : Component (AtPlace F v)}

/-- The localization of a rational point, in the coefficient model of the
completion, is the place coordinate of the diagonal adelic point. -/
theorem ComponentLocalization.toPlacePoints_onPoints (l : ComponentLocalization C D)
    (x : C.points) :
    letI := C.reductive.isAffineHom
    letI := isAffine_of_isAffineHom C.G.X.hom
    l.toPlacePoints (l.onPoints x) =
      AdelicGroupPoints.atPlace F C.G v
        (AdelicGroupPoints.rational F C.G (GaloisPointComparison.rationalCoeffEquiv F C.G x)) := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  have hinv : rationalPoints.map l.iso.inv (l.onPoints x) =
      GaloisPointComparison.rationalExtend F (AtPlace F v) C.G x := by
    change ((GaloisPointComparison.rationalExtend F (AtPlace F v) C.G x) ≫ l.iso.hom.hom.hom) ≫
      l.iso.inv.hom.hom = _
    simp only [Category.assoc, ← Grp.comp_hom_hom, l.iso.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id]
  change C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)
      (GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G
        (rationalPoints.map l.iso.inv (l.onPoints x))) = _
  rw [hinv, GaloisPointComparison.baseChangeCoeffEquiv_rationalExtend]
  change C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)
      (C.G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F (AtPlace F v))) _) =
    C.G.affinePointMap (CommAlgCat.ofHom (adeleProjection F v))
      (C.G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F _)) _)
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← affinePointMap_comp,
    ← affinePointMap_comp]
  congr 2
  ext

/-- The comparison of a completion with the bundled coefficient algebra is
continuous (it is the identity at every place). -/
theorem AtPlace.continuous_equiv (v : Place F) : Continuous (AtPlace.equiv F v) := by
  cases v <;> exact continuous_id

/-- Localization of points is continuous for the point topologies. -/
theorem ComponentLocalization.continuous_toPlacePoints (l : ComponentLocalization C D) :
    letI := D.pointTopology
    letI := C.reductive.isAffineHom
    letI := isAffine_of_isAffineHom C.G.X.hom
    Continuous l.toPlacePoints := by
  let := D.pointTopology
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom D.G.X.hom
  have : IsAffine (GaloisPointComparison.baseChanged F (AtPlace F v) C.G).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback C.G.X.hom
      (GaloisPointComparison.baseMap F (AtPlace F v)))
    infer_instance
  let : TopologicalSpace
      (rationalPoints (GaloisPointComparison.baseChanged F (AtPlace F v) C.G)) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology (AtPlace F v)
      (GaloisPointComparison.baseChanged F (AtPlace F v) C.G).X
  have h1 : Continuous (rationalPoints.map l.iso.inv) :=
    Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap (AtPlace F v)
      l.iso.inv.hom.hom
  let : TopologicalSpace (C.G.affinePoints (CommAlgCat.of F (AtPlace F v))) :=
    C.G.affinePointsTopologicalSpace _
  let : TopologicalSpace (C.G.affinePoints (CommAlgCat.of F (placeCompletion F v))) :=
    C.G.affinePointsTopologicalSpace _
  have h2 :=
    (GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F (AtPlace F v) C.G).continuous
  have h3 : Continuous
      (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)) :=
    C.G.continuous_affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)
      (by exact AtPlace.continuous_equiv v)
  exact h3.comp (h2.comp h1)

end Local

section Norm

/-- A compact subgroup of the positive reals is trivial. -/
theorem nnrealUnits_eq_one_of_mem_compact {H : Subgroup ℝ≥0ˣ}
    (hH : IsCompact (H : Set ℝ≥0ˣ)) {u : ℝ≥0ˣ} (hu : u ∈ H) : u = 1 := by
  obtain ⟨M, hM⟩ := (hH.image Units.continuous_val).bddAbove
  have key : ∀ w ∈ H, ¬ (1 < (w : ℝ≥0)) := by
    intro w hw h1
    obtain ⟨n, hn⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually (Filter.eventually_gt_atTop M)).exists
    exact absurd (hM ⟨w ^ n, H.pow_mem hw n, by simp⟩) (not_le.mpr hn)
  have h1 : (u : ℝ≥0) ≤ 1 := not_lt.mp (key u hu)
  have h2 : ((u⁻¹ : ℝ≥0ˣ) : ℝ≥0) ≤ 1 := not_lt.mp (key u⁻¹ (H.inv_mem hu))
  have hpos : (0 : ℝ≥0) < u := pos_iff_ne_zero.mpr u.ne_zero
  apply Units.ext
  apply le_antisymm h1
  rw [Units.val_inv_eq_inv_val] at h2
  simpa using (inv_le_one₀ hpos).mp h2

variable {F : Type u} [Field F] [NumberField F]

/-- The local norm of a rational character is one on a compact subgroup. -/
theorem AdelicGroupPoints.localCharacterNorm_eq_one_of_mem_compact
    {G : GroupScheme (Spec (CommRingCat.of F))} (χ : AdelicGroupPoints.AlgebraicCharacter F G)
    {v : Place F} {K : Subgroup (PlaceGroupPoints F G v)}
    (hK : IsCompact (K : Set (PlaceGroupPoints F G v))) {y : PlaceGroupPoints F G v}
    (hy : y ∈ K) : AdelicGroupPoints.localCharacterNorm F G χ v y = 1 :=
  nnrealUnits_eq_one_of_mem_compact
    (H := K.map (AdelicGroupPoints.localCharacterNorm F G χ v).toMonoidHom)
    (hK.image (AdelicGroupPoints.localCharacterNorm F G χ v).continuous) ⟨y, hy, rfl⟩

end Norm

section Height

variable {F : Type u} [Field F] [NumberField F]

open AdelicGroupPoints

/-- If an adelic point has trivial logarithm and lies in a compact subgroup at
every place outside `V`, then the logarithms of its coordinates at the places
of `V` add up to zero. -/
theorem AdelicGroupPoints.sum_characterLog_ofPlace_eq_zero
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (a : AdelicGroupPoints F G) (ha : characterLog F G a = 0) (V : Finset (Place F))
    (hb : ∀ v ∉ V, ∃ K : Subgroup (PlaceGroupPoints F G v),
      IsCompact (K : Set (PlaceGroupPoints F G v)) ∧ atPlace F G v a ∈ K) :
    ∑ v ∈ V, characterLog F G (ofPlace F G v (atPlace F G v a)) = 0 := by
  classical
  have hinv : ∀ y : AdelicGroupPoints F G, characterLog F G y⁻¹ = -characterLog F G y := by
    intro y
    have h := characterLog_mul F G y y⁻¹
    rw [mul_inv_cancel, characterLog_one] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have key : ∀ s : Finset (Place F), ∃ c : AdelicGroupPoints F G,
      (∀ w, atPlace F G w c = if w ∈ s then 1 else atPlace F G w a) ∧
      characterLog F G c + ∑ v ∈ s, characterLog F G (ofPlace F G v (atPlace F G v a)) =
        characterLog F G a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨a, fun w => by simp, by simp⟩
    | insert v s hv ih =>
      obtain ⟨c, hc, hsum⟩ := ih
      refine ⟨c * (ofPlace F G v (atPlace F G v a))⁻¹, fun w => ?_, ?_⟩
      · rw [map_mul, map_inv, atPlace_ofPlace, hc]
        by_cases hw : w = v
        · subst hw
          simp [hv]
        · simp [hw, Finset.mem_insert]
      · rw [Finset.sum_insert hv, characterLog_mul, hinv, ← hsum]
        abel
  obtain ⟨c, hc, hsum⟩ := key V
  have hc0 : characterLog F G c = 0 := by
    rw [characterLog_eq_zero_iff, mem_normOneSubgroup]
    intro χ
    have hloc : ∀ w, ((localCharacterNorm F G χ w (atPlace F G w c) : ℝ≥0) : ℝ) = 1 := by
      intro w
      rw [hc w]
      split_ifs with hw
      · simp
      · obtain ⟨K, hK, hmem⟩ := hb w hw
        rw [localCharacterNorm_eq_one_of_mem_compact χ hK hmem]
        simp
    apply Units.ext
    apply NNReal.eq
    rw [coe_characterNorm_eq_prod_localCharacterNorm]
    simp [hloc]
  rw [hc0, ha, zero_add] at hsum
  exact hsum

/-- A rational point of a component which lies in a compact subgroup at every
place outside `V` has trivial height on `V`. -/
theorem GlobalKGroup.height_rationalAt_eq_one (G : GlobalKGroup F) {V : Finset (Place F)}
    {i : G.Index} {x : (G.component i).points} (hx : G.BoundedOutside V i x) :
    G.height V i (G.rationalAt V i x) = 1 := by
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  let a := rational F (G.component i).G
    (GaloisPointComparison.rationalCoeffEquiv F (G.component i).G x)
  have hloc : ∀ v, ((G.localization v).component i).toPlacePoints
      (((G.localization v).component i).onPoints x) = atPlace F (G.component i).G v a :=
    fun v => ComponentLocalization.toPlacePoints_onPoints _ x
  have hb : ∀ v ∉ V, ∃ K : Subgroup (PlaceGroupPoints F (G.component i).G v),
      IsCompact (K : Set (PlaceGroupPoints F (G.component i).G v)) ∧
        atPlace F (G.component i).G v a ∈ K := by
    intro v hv
    let := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
    obtain ⟨K, hK, hmem⟩ := hx v hv
    refine ⟨K.map ((G.localization v).component i).toPlacePoints,
      hK.image (ComponentLocalization.continuous_toPlacePoints _), ?_⟩
    rw [← hloc v]
    exact ⟨_, hmem, rfl⟩
  have hsum := AdelicGroupPoints.sum_characterLog_ofPlace_eq_zero a
    (characterLog_rational F _ _) V hb
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  change Multiplicative.toAdd (∏ v : V, G.localHeight i v.val (G.rationalAt V i x v)) = 0
  rw [toAdd_prod]
  change ∑ v : V, characterLog F (G.component i).G (ofPlace F (G.component i).G v.val
    (((G.localization v.val).component i).toPlacePoints
      (((G.localization v.val).component i).onPoints x))) = 0
  simp only [hloc]
  rw [Finset.sum_coe_sort V (fun v => characterLog F (G.component i).G
    (ofPlace F (G.component i).G v (atPlace F (G.component i).G v a)))]
  exact hsum

end Height

section Centre

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

namespace GlobalCentre

variable (C : GlobalCentre G)

/-- The image of a rational central element in the localization of a global
component is the localization of its image in that component. -/
theorem atComponent_index (v : Place F) (i : G.Index) (z : rationalPoints C.Z.toGrp) :
    C.atComponent v ((G.localization v).index i) z =
      ((G.localization v).component i).onPoints (C.onPoints i z) := by
  change rationalPoints.map ((C.localCentre v).embed ((G.localization v).index i))
      (rationalPoints.map (C.identify v).hom
        (GaloisPointComparison.rationalExtend F (AtPlace F v) C.Z.toGrp z)) =
    rationalPoints.map ((G.localization v).component i).iso.hom
      (GaloisPointComparison.rationalExtend F (AtPlace F v) (G.component i).G
        (rationalPoints.map (C.embed i) z))
  rw [GaloisPointComparison.rationalExtend_map]
  change (_ ≫ (C.identify v).hom.hom.hom) ≫
      ((C.localCentre v).embed ((G.localization v).index i)).hom.hom =
    (_ ≫ ((GroupScheme.baseChange
      (GaloisPointComparison.baseMap F (AtPlace F v))).map (C.embed i)).hom.hom) ≫
        ((G.localization v).component i).iso.hom.hom.hom
  simp only [Category.assoc]
  congr 1
  exact congrArg (fun f => f.hom.hom) (C.localizes v i)

/-- On the tuple of components labelled by a global index, a rational central
element is the diagonal image of its image in the global component. -/
theorem atIndices_indices (V : Finset (Place F)) (i : G.Index)
    (z : rationalPoints C.Z.toGrp) :
    C.atIndices V (G.indices V i) z = G.rationalAt V i (C.onPoints i z) := by
  funext v
  exact C.atComponent_index v.val i z

/-- An element of `Z(G)_{V,o}` lies in a compact subgroup at every place outside
`V`, in every global component. -/
theorem boundedOutside_onPoints {V : Finset (Place F)} {z : rationalPoints C.Z.toGrp}
    (hz : z ∈ C.boundedOutside V) (i : G.Index) :
    G.BoundedOutside V i (C.onPoints i z) := by
  intro v hv
  have h := hz v hv ((G.localization v).index i)
  rw [C.atComponent_index] at h
  exact (Component.isBoundedPoint_iff _ _).mp h

/-- Elements of `Z(G)_{V,o}` have trivial height. -/
theorem height_atIndices {V : Finset (Place F)} {z : rationalPoints C.Z.toGrp}
    (hz : z ∈ C.boundedOutside V) (i : G.Index) :
    G.height V i (C.atIndices V (G.indices V i) z) = 1 := by
  rw [C.atIndices_indices]
  exact G.height_rationalAt_eq_one (C.boundedOutside_onPoints hz i)

/-- Elements of `Z(G)_{V,o}` lie in the height domain of every central torus. -/
theorem atIndices_mem_domain (Z : GlobalCentralTorus G) {V : Finset (Place F)}
    (j : G.Indices V) {z : rationalPoints C.Z.toGrp} (hz : z ∈ C.boundedOutside V) :
    C.atIndices V j z ∈ Z.domain V j := by
  have key : ∀ (i : G.Index) (hi : G.indices V i = j),
      C.atIndices V j z ∈ (hi ▸ Z.componentDomain V i : Subgroup (G.ComponentPoints V j)) := by
    rintro i rfl
    change G.height V i (C.atIndices V (G.indices V i) z) ∈ Z.heightImage i
    rw [C.height_atIndices hz i]
    exact one_mem _
  exact key _ (G.onto V j).choose_spec

/-- Left translation of the height domain by an element of `Z(G)_{V,o}`. -/
def translateDomain (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (z : C.boundedOutside V) (x : Z.Domain V) : Z.Domain V :=
  ⟨x.1, ⟨C.atIndices V x.1 z.val * x.2.val, mul_mem (C.atIndices_mem_domain Z x.1 z.2) x.2.2⟩⟩

/-- Translation of the height domain is the restriction of `translatePoint`. -/
theorem translateDomain_point (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (z : C.boundedOutside V) (x : Z.Domain V) :
    (⟨(C.translateDomain Z V z x).1, (C.translateDomain Z V z x).2.val⟩ : G.Points V) =
      C.translatePoint V z.val ⟨x.1, x.2.val⟩ := rfl

theorem translateDomain_one (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (x : Z.Domain V) : C.translateDomain Z V 1 x = x := by
  obtain ⟨j, y⟩ := x
  change (⟨j, ⟨C.atIndices V j 1 * y.val, _⟩⟩ : Z.Domain V) = ⟨j, y⟩
  congr 1
  ext1
  simp

theorem translateDomain_mul (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (z w : C.boundedOutside V) (x : Z.Domain V) :
    C.translateDomain Z V (z * w) x = C.translateDomain Z V z (C.translateDomain Z V w x) := by
  obtain ⟨j, y⟩ := x
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change C.atIndices V j (z.val * w.val) * y.val =
    C.atIndices V j z.val * (C.atIndices V j w.val * y.val)
  rw [map_mul, mul_assoc]

/-- Arthur's translate `f_z(x) = f(zx)` of a function on the height domain. -/
def translateFun {E : Type*} (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (z : C.boundedOutside V) (f : Z.Domain V → E) : Z.Domain V → E :=
  fun x => f (C.translateDomain Z V z x)

/-- The translate `f_z` is linear in `f`. -/
def translateLinear (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (z : C.boundedOutside V) : (Z.Domain V → ℂ) →ₗ[ℂ] (Z.Domain V → ℂ) where
  toFun := C.translateFun Z V z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A space of functions on the height domain is stable under translation by
`Z(G)_{V,o}`. -/
def TranslationInvariant (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (S : Submodule ℂ (Z.Domain V → ℂ)) : Prop :=
  ∀ z : C.boundedOutside V, ∀ f ∈ S, C.translateFun Z V z f ∈ S

end GlobalCentre

end Centre

end Langlands.Stabilization.Geometric
