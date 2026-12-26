import Langlands.Stabilization.Geometric.SL2CentralSeparation
import Langlands.Stabilization.Geometric.UnipotentComparison
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelInduction
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.SpecialLinearRootGroups
import Langlands.Geometry.Building.KPTorusCharacterFiltration
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.Stabilization.Geometric.KGroupCentreHeight

/-! # Proof of the split `SL₂` separation of the two central unipotent translates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus.UnramifiedProduct

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

/-! ### Local matrices -/

/-- The local points of a component, identified with `SL₂` of the completion. -/
def localSL (v : Place F) (i : G.Index) :
    ((G.localGroup v).component ((G.localization v).index i)).points ≃*
      Matrix.SpecialLinearGroup (Fin 2) (AtPlace F v) :=
  (rationalPoints.mapEquiv (X.localIso v i)).trans
    (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) (AtPlace F v))

theorem localMatrix_eq (v : Place F) (i : G.Index)
    (x : ((G.localGroup v).component ((G.localization v).index i)).points) :
    X.localMatrix v i x = ((X.localSL v i x : Matrix.SpecialLinearGroup (Fin 2) (AtPlace F v)) :
      Matrix (Fin 2) (Fin 2) (AtPlace F v)) := by
  ext a b
  change (Scheme.ΓSpecIso _).hom
    ((GeneralLinear.pointsEquiv (Fin 2) _ _ ((x ≫ (X.localIso v i).hom.hom.hom) ≫
      (SpecialLinear.inclusion (Fin 2) (CommRingCat.of (AtPlace F v))).hom.hom)).val a b) = _
  rw [SpecialLinear.pointsEquiv_inclusion]
  rfl

theorem localMatrix_mul (v : Place F) (i : G.Index)
    (x y : ((G.localGroup v).component ((G.localization v).index i)).points) :
    X.localMatrix v i (x * y) = X.localMatrix v i x * X.localMatrix v i y := by
  simp only [localMatrix, map_mul, Units.val_mul]

theorem trace_localMatrix_conj (v : Place F) (i : G.Index)
    (h x : ((G.localGroup v).component ((G.localization v).index i)).points) :
    (X.localMatrix v i (h * x * h⁻¹)).trace = (X.localMatrix v i x).trace := by
  simp only [localMatrix, map_mul, map_inv, Units.val_mul]
  exact Matrix.trace_units_conj _ _

/-- A unipotent point has trace `2` in the standard representation. -/
theorem trace_localMatrix_of_unipotent (v : Place F) (i : G.Index)
    {y : ((G.localGroup v).component ((G.localization v).index i)).points}
    (hy : ((G.localGroup v).component ((G.localization v).index i)).Unipotent y) :
    (X.localMatrix v i y).trace = 2 := by
  have h0 := (Matrix.isNilpotent_trace_of_isNilpotent (hy 2 (X.standard v i))).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at h0
  exact_mod_cast h0

theorem continuous_trace (v : Place F) (i : G.Index) :
    letI := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
    Continuous (fun y => (X.localMatrix v i y).trace) := by
  let C := (G.localGroup v).component ((G.localization v).index i)
  have := C.reductive.isAffineHom
  have := isAffine_of_isAffineHom C.G.X.hom
  simp only [Matrix.trace, Matrix.diag]
  exact continuous_finsetSum _ fun a _ =>
    MatrixRepresentation.continuous_rationalMatrix_entry (X.standard v i) a a

end SplitSL2Data

/-! ### Local indices -/

theorem index_surjective {F : Type u} [Field F] [NumberField F] (G : GlobalKGroup F)
    (v : Place F) : Function.Surjective (G.localization v).index := by
  intro a
  obtain ⟨i, hi⟩ := G.onto {v} (fun w => cast (congrArg (fun p => (G.localGroup p).Index)
    (Finset.mem_singleton.mp w.2).symm) a)
  exact ⟨i, (congrFun hi ⟨v, Finset.mem_singleton_self v⟩).trans (cast_eq _ _)⟩

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

include X in
theorem localIndex_subsingleton (v : Place F) : Subsingleton (G.localGroup v).Index := by
  have := X.single
  refine ⟨fun a b => ?_⟩
  obtain ⟨i, rfl⟩ := index_surjective G v a
  obtain ⟨k, rfl⟩ := index_surjective G v b
  rw [Subsingleton.elim i k]

/-- The trace of a local point in the standard representation of its component. -/
def ltr (v : Place F) (x : (G.localGroup v).toMultipleGroup.points) : AtPlace F v :=
  (X.localMatrix v (Classical.choose (index_surjective G v x.1))
    (cast (congrArg (fun j => ((G.localGroup v).component j).points)
      (Classical.choose_spec (index_surjective G v x.1)).symm) x.2)).trace

theorem ltr_mk (v : Place F) (i : G.Index)
    (y : ((G.localGroup v).component ((G.localization v).index i)).points) :
    X.ltr v ⟨(G.localization v).index i, y⟩ = (X.localMatrix v i y).trace := by
  have := X.single
  have key : ∀ (i' : G.Index) (h : ((G.localGroup v).component
      ((G.localization v).index i)).points =
        ((G.localGroup v).component ((G.localization v).index i')).points),
      (X.localMatrix v i' (cast h y)).trace = (X.localMatrix v i y).trace := by
    intro i' h
    obtain rfl := Subsingleton.elim i' i
    rfl
  exact key _ _

theorem mem_traceSet (v : Place F) (B : Set (AtPlace F v))
    (x : (G.localGroup v).toMultipleGroup.points) :
    x ∈ X.traceSet v B ↔ X.ltr v x ∈ B := by
  constructor
  · rintro ⟨i, y, rfl, hy⟩
    rwa [ltr_mk]
  · intro hx
    obtain ⟨j, y⟩ := x
    obtain ⟨i, rfl⟩ := index_surjective G v j
    exact ⟨i, y, rfl, by rwa [ltr_mk] at hx⟩

theorem continuous_ltr (v : Place F) (j : (G.localGroup v).Index) :
    letI := ((G.localGroup v).component j).pointTopology
    Continuous (fun y => X.ltr v ⟨j, y⟩) := by
  obtain ⟨i, rfl⟩ := index_surjective G v j
  simp only [ltr_mk]
  exact X.continuous_trace v i

end SplitSL2Data

/-! ### Traces of geometrically conjugate points -/

section GeometricTrace

variable {K : Type u} [Field K] [CharZero K]

theorem trace_rationalMatrix_eq_pointMatrix (C : Component K) {n : Type} [Fintype n]
    [DecidableEq n] (ρ : MatrixRepresentation C.G n) (x : C.points) :
    (ρ.rationalMatrix x : Matrix n n K).trace =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((ρ.pointMatrix (Over.mk (𝟙 (Spec (CommRingCat.of K)))) x).val.trace) := by
  simp only [Matrix.trace, Matrix.diag, map_sum]
  rfl

/-- Conjugate geometric points have the same trace in every representation. -/
theorem trace_rationalMatrix_eq_of_isConj (C : Component K) {n : Type} [Fintype n]
    [DecidableEq n] (ρ : MatrixRepresentation C.G n) (x y : C.points)
    (h : IsConj
      ((Over.homMk (barSpec K).hom : barSpec K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ x)
      ((Over.homMk (barSpec K).hom : barSpec K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ y)) :
    (ρ.rationalMatrix x : Matrix n n K).trace = (ρ.rationalMatrix y : Matrix n n K).trace := by
  set a : barSpec K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) := Over.homMk (barSpec K).hom
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have h2 : (ρ.pointMatrix (barSpec K) (a ≫ x)).val.trace =
      (ρ.pointMatrix (barSpec K) (a ≫ y)).val.trace := by
    rw [← hc, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
    exact (Matrix.trace_units_conj (ρ.pointMatrix (barSpec K) c) _).symm
  have key : ∀ z : C.points, a.left.appTop.hom
      ((ρ.pointMatrix (Over.mk (𝟙 (Spec (CommRingCat.of K)))) z).val.trace) =
      (ρ.pointMatrix (barSpec K) (a ≫ z)).val.trace := by
    intro z
    rw [ρ.pointMatrix_naturality]
    simp only [Matrix.trace, Matrix.diag, map_sum]
    rfl
  rw [← key, ← key] at h2
  have : Nontrivial Γ((barSpec K).left, ⊤) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h' := congrArg (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure K))).hom.hom h
    exact zero_ne_one ((RingHom.map_zero _).symm.trans (h'.trans (RingHom.map_one _)))
  have hinj := (a.left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).injective
  rw [trace_rationalMatrix_eq_pointMatrix, trace_rationalMatrix_eq_pointMatrix]
  have hinv : ∀ u, (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
      ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom u) = u := fun u => by
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv).hom u = u
    rw [Iso.hom_inv_id]
    rfl
  apply hinj
  simp only [RingHom.comp_apply, hinv]
  exact h2

end GeometricTrace

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

theorem ltr_eq_of_geometricallyConjugate (v : Place F)
    (x y : (G.localGroup v).toMultipleGroup.points)
    (h : (G.localGroup v).toMultipleGroup.GeometricallyConjugate (i := x.1) (j := y.1) x.2 y.2) :
    X.ltr v x = X.ltr v y := by
  have := X.localIndex_subsingleton v
  obtain ⟨j, x⟩ := x
  obtain ⟨j', y⟩ := y
  obtain rfl : j = j' := Subsingleton.elim _ _
  obtain ⟨i, rfl⟩ := index_surjective G v j
  obtain ⟨e, he, -⟩ := (G.localGroup v).toMultipleGroup.isClass
  have hc := h e he
  have eq := ((e.ψ ((G.localization v).index i) ((G.localization v).index i)).toFun (𝟙 _)).injective
    (e.comp _ _ _ (𝟙 _) ((Over.homMk (barSpec (AtPlace F v)).hom :
      barSpec (AtPlace F v) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (AtPlace F v))))) ≫ y))
  rw [← eq] at hc
  rw [ltr_mk, ltr_mk]
  exact trace_rationalMatrix_eq_of_isConj _ (X.standard v i) x y hc

include X in
/-- The points of the central torus are trivial at every place. -/
theorem localPoints_subsingleton (v : Place F) : Subsingleton (Z.LocalPoints v) := by
  have := X.trivialTorus ((Over.map (algebraBaseMap F (AtPlace F v))).obj
    (Over.mk (𝟙 (Spec (CommRingCat.of (AtPlace F v))))))
  refine ⟨fun a b => (rationalPoints.mapEquiv (Z.identify v)).symm.injective ?_⟩
  exact (baseChangePointsEquiv (algebraBaseMap F (AtPlace F v)) Z.Z.toGrp _).injective
    (Subsingleton.elim _ _)

include X in
theorem embedAt_eq_one (V : Finset (Place F)) (j : G.Indices V) (c : Z.Points V) :
    Z.embedAt V j c = 1 := by
  have : c = 1 := funext fun v => (X.localPoints_subsingleton v.val).elim _ _
  rw [this, map_one]

include X in
theorem localEmbed_eq_one (v : Place F) (j : (G.localGroup v).Index) (t : Z.LocalPoints v) :
    rationalPoints.map ((Z.localTorus v).embed j) t = 1 := by
  rw [(X.localPoints_subsingleton v).elim t 1, map_one]

end SplitSL2Data


/-! ### The matrix `-1` -/

section NegOne

variable (R : Type*) [CommRing R]

/-- The scalar matrix `-1` in `SL₂`. -/
def negOne : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨-1, by rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]; norm_num⟩

theorem negOne_coe : ((negOne R : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R) = -1 := rfl

variable {R}

theorem map_negOne {S : Type*} [CommRing S] (f : R →+* S) :
    Matrix.SpecialLinearGroup.map f (negOne R) = negOne S := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe, negOne_coe, negOne_coe, map_neg, map_one]

theorem negOne_commute (B : Matrix.SpecialLinearGroup (Fin 2) R) : Commute (negOne R) B := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, negOne_coe,
    neg_one_mul, mul_neg_one]

end NegOne

/-! ### Base change of rational matrices -/

theorem rationalMatrixEquiv_rationalExtend {F : Type u} [Field F] (K : Type u) [Field K]
    [Algebra F K] (s : rationalPoints (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F))) :
    SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) K
        (rationalPoints.map (SpecialLinear.baseChangeModelIso (Fin 2) (algebraBaseMap F K)).hom
          (GaloisPointComparison.rationalExtend F K _ s)) =
      Matrix.SpecialLinearGroup.map (algebraMap F K)
        (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F s) := by
  have hb : GroupScheme.baseChangePointsEquiv (algebraBaseMap F K) _ (Over.mk (𝟙 _))
      (GaloisPointComparison.rationalExtend F K _ s) =
        (Over.homMk (algebraBaseMap F K) (by simp) :
          (Over.map (algebraBaseMap F K)).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ⟶
            Over.mk (𝟙 (Spec (CommRingCat.of F)))) ≫ s := by
    apply Over.OverMorphism.ext
    rw [GroupScheme.baseChangePointsEquiv_left, Over.comp_left]
    exact GaloisPointComparison.rationalExtend_fst F K _ s
  ext a b
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
      ((SpecialLinear.pointsEquiv (Fin 2) _ _ (GaloisPointComparison.rationalExtend F K _ s ≫
        (SpecialLinear.baseChangeModelIso (Fin 2) (algebraBaseMap F K)).hom.hom.hom)).val a b) =
    algebraMap F K ((Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
      ((SpecialLinear.pointsEquiv (Fin 2) _ _ s).val a b))
  rw [SpecialLinear.pointsEquiv_baseChangeModelIso_hom, hb, SpecialLinear.pointsEquiv_naturality]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap F K))) _

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

/-- The matrix of a global rational point, through `ambient`. -/
def globalSL (i : G.Index) : (G.component i).points ≃* Matrix.SpecialLinearGroup (Fin 2) F :=
  (rationalPoints.mapEquiv (X.ambient i)).trans
    (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F)

theorem rationalPoints_map_comp {k : Type u} [Field k]
    {A B C : GroupScheme (Spec (CommRingCat.of k))} (f : A ⟶ B) (g : B ⟶ C)
    (y : rationalPoints A) :
    rationalPoints.map (f ≫ g) y = rationalPoints.map g (rationalPoints.map f y) := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Category.assoc]
  rfl

/-- The local matrix of the localization of a global point is the image of its global matrix. -/
theorem localSL_onPoints (v : Place F) (i : G.Index) (g : (G.component i).points) :
    X.localSL v i (((G.localization v).component i).onPoints g) =
      Matrix.SpecialLinearGroup.map (algebraMap F (AtPlace F v)) (X.globalSL i g) := by
  let l := (G.localization v).component i
  have h1 : rationalPoints.map (X.localIso v i).hom (l.onPoints g) =
      rationalPoints.map (SpecialLinear.baseChangeModelIso (Fin 2) (algebraBaseMap F (AtPlace F v))).hom
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map
          (X.ambient i).hom)
          (GaloisPointComparison.rationalExtend F (AtPlace F v) _ g)) := by
    change rationalPoints.map (l.iso.inv ≫ (GroupScheme.baseChange
        (algebraBaseMap F (AtPlace F v))).map (X.ambient i).hom ≫
          (SpecialLinear.baseChangeModelIso (Fin 2) (algebraBaseMap F (AtPlace F v))).hom)
        (rationalPoints.map l.iso.hom (GaloisPointComparison.rationalExtend F (AtPlace F v) _ g)) = _
    rw [rationalPoints_map_comp, rationalPoints_map_comp]
    congr 2
    exact (rationalPoints.mapEquiv l.iso).symm_apply_apply _
  change SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) (AtPlace F v)
    (rationalPoints.map (X.localIso v i).hom (l.onPoints g)) = _
  rw [h1, ← GaloisPointComparison.rationalExtend_map, rationalMatrixEquiv_rationalExtend]
  rfl

end SplitSL2Data

/-! ### Central points -/

section Bounded

variable {K : Type u} [Field K] [CharZero K] [TopologicalSpace K]

/-- A point of order dividing two is bounded. -/
theorem isBoundedPoint_of_mul_self (C : Component K) {x : C.points} (hx : x * x = 1) :
    C.IsBoundedPoint x := by
  let := C.pointTopology
  refine ⟨{1, x}, ((Set.finite_singleton x).insert 1).isCompact, fun n => ?_⟩
  have h2 : x ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hx
  rw [zpow_eq_zpow_emod n h2]
  rcases Int.emod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp

end Bounded

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

theorem localMatrix_injective (v : Place F) (i : G.Index) :
    Function.Injective (X.localMatrix v i) := by
  intro a b h
  rw [localMatrix_eq, localMatrix_eq] at h
  exact (X.localSL v i).injective (Subtype.ext h)

theorem localMatrix_one (v : Place F) (i : G.Index) : X.localMatrix v i 1 = 1 := by
  rw [localMatrix_eq, map_one]
  rfl

/-- A central local point has matrix `1` or `-1`. -/
theorem localMatrix_of_central (v : Place F) (i : G.Index)
    (x : ((G.localGroup v).component ((G.localization v).index i)).points)
    (hx : ∀ y, Commute x y) : X.localMatrix v i x = 1 ∨ X.localMatrix v i x = -1 := by
  have hc : X.localSL v i x ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (AtPlace F v)) := by
    rw [Subgroup.mem_center_iff]
    intro B
    obtain ⟨y, rfl⟩ := (X.localSL v i).surjective B
    rw [← (X.localSL v i).map_mul, ← (X.localSL v i).map_mul, (hx y).eq]
  obtain ⟨r, hr, hs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  rw [Fintype.card_fin, pow_two, mul_self_eq_one_iff] at hr
  rw [localMatrix_eq, ← hs]
  rcases hr with rfl | rfl
  · exact Or.inl (map_one _)
  · exact Or.inr (by rw [map_neg, map_one])

theorem localMatrix_atComponent (Q : GlobalCentre G) (v : Place F) (i : G.Index)
    (z : rationalPoints Q.Z.toGrp) :
    X.localMatrix v i (Q.atComponent v ((G.localization v).index i) z) = 1 ∨
      X.localMatrix v i (Q.atComponent v ((G.localization v).index i) z) = -1 :=
  X.localMatrix_of_central v i _ fun y =>
    (Q.localCentre v).commute_onPoints _ (Q.rationalAt v z) y

theorem onPoints_injective (Q : GlobalCentre G) (i : G.Index) :
    Function.Injective (Q.onPoints i) := by
  have := (Q.represents i).1
  intro a b h
  rw [Centre.onPoints, rationalPoints.map_apply, rationalPoints.map_apply] at h
  exact (cancel_mono _).mp h

theorem eq_one_of_localMatrix (Q : GlobalCentre G) (v : Place F) (i : G.Index)
    (z : rationalPoints Q.Z.toGrp)
    (h : X.localMatrix v i (Q.atComponent v ((G.localization v).index i) z) = 1) : z = 1 := by
  rw [localMatrix_eq, Q.atComponent_index, localSL_onPoints] at h
  have h1 : X.globalSL i (Q.onPoints i z) = 1 := by
    ext a b
    have hab := congrFun (congrFun h a) b
    rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply] at hab
    apply (algebraMap F (AtPlace F v)).injective
    rw [hab, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  exact onPoints_injective Q i
    (((X.globalSL i).injective (h1.trans (map_one _).symm)).trans (map_one _).symm)

/-- The rational point `-1` of a component. -/
def globalNeg (i : G.Index) : (G.component i).points := (X.globalSL i).symm (negOne F)

end SplitSL2Data

theorem pointsEquiv_negOne {k : Type u} [Field k] (T : Over (Spec (CommRingCat.of k)))
    (a : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) :
    SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of k) T
      (a ≫ (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) k).symm (negOne k)) =
        negOne _ := by
  rw [SpecialLinear.pointsEquiv_naturality]
  have : SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of k) (Over.mk (𝟙 _))
      ((SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) k).symm (negOne k)) = negOne _ := by
    rw [SpecialLinear.Root.rationalMatrixEquiv, MulEquiv.symm_trans_apply,
      MulEquiv.apply_symm_apply]
    exact map_negOne _
  rw [this, map_negOne]

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

theorem globalNeg_mem_center (i : G.Index) :
    X.globalNeg i ∈ (Langlands.GroupScheme.center (G.component i).G).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
  intro T' a h
  let e := X.ambient i
  have hinj : Function.Injective (fun x : T' ⟶ (G.component i).G.X => x ≫ e.hom.hom.hom) := by
    intro x y hxy
    have h2 := congrArg (· ≫ e.inv.hom.hom) hxy
    simpa only [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id] using h2
  have hs : (a ≫ X.globalNeg i) ≫ e.hom.hom.hom =
      a ≫ (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F).symm (negOne F) := by
    rw [Category.assoc]
    exact congrArg (a ≫ ·) ((rationalPoints.mapEquiv e).apply_symm_apply _)
  show (a ≫ X.globalNeg i) * h = h * (a ≫ X.globalNeg i)
  apply hinj
  simp only [MonObj.mul_comp, hs]
  apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T').injective
  rw [map_mul, map_mul, pointsEquiv_negOne]
  exact (negOne_commute _).eq

theorem exists_negPoint (Q : GlobalCentre G) (i : G.Index) :
    ∃ z : rationalPoints Q.Z.toGrp, Q.onPoints i z = X.globalNeg i := by
  have h := X.globalNeg_mem_center i
  rw [← (Q.represents i).2] at h
  exact SubgroupFunctor.mem_range.mp h

theorem localMatrix_negPoint (Q : GlobalCentre G) (v : Place F) (i : G.Index)
    (z : rationalPoints Q.Z.toGrp) (hz : Q.onPoints i z = X.globalNeg i) :
    X.localMatrix v i (Q.atComponent v ((G.localization v).index i) z) = -1 := by
  rw [localMatrix_eq, Q.atComponent_index, localSL_onPoints, hz, globalNeg,
    MulEquiv.apply_symm_apply, map_negOne]
  rfl

include X in
/-- Every rational central element squares to `1`. -/
theorem mul_self_eq_one (Q : GlobalCentre G) (v : Place F) (z : rationalPoints Q.Z.toGrp) :
    z * z = 1 := by
  obtain ⟨i⟩ := G.nonempty
  apply X.eq_one_of_localMatrix Q v i
  rw [map_mul, localMatrix_mul]
  rcases X.localMatrix_atComponent Q v i z with h | h <;> rw [h] <;> simp

include X in
theorem mem_boundedOutside (Q : GlobalCentre G) (V : Finset (Place F))
    (z : rationalPoints Q.Z.toGrp) : z ∈ Q.boundedOutside V := fun v _ j =>
  isBoundedPoint_of_mul_self _ (by rw [← map_mul, X.mul_self_eq_one Q v z, map_one])

include X in
theorem eq_one_of_mem_torusKernel (Q : GlobalCentre G) (V : Finset (Place F)) (v : V)
    {w : Q.boundedOutside V} (hw : w ∈ Q.torusKernel Z V) : w = 1 := by
  obtain ⟨i⟩ := G.nonempty
  obtain ⟨c, hc⟩ := hw (G.indices V i)
  rw [X.embedAt_eq_one] at hc
  have h : Q.atComponent v.val ((G.localization v.val).index i) w.val = 1 := congrFun hc v
  apply OneMemClass.coe_eq_one.mp
  apply X.eq_one_of_localMatrix Q v.val i
  rw [h, X.localMatrix_one]

theorem neg_ne_one_matrix (v : Place F) : (-1 : Matrix (Fin 2) (Fin 2) (AtPlace F v)) ≠ 1 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at h0
  have h1 : algebraMap F (AtPlace F v) (-1) = algebraMap F (AtPlace F v) 1 := by
    rw [map_neg, map_one, h0]
  have h2 := (algebraMap F (AtPlace F v)).injective h1
  norm_num at h2

/-- The two central classes: `1` and the class of `-1`. -/
theorem boundedQuotient_eq (Q : GlobalCentre G) (S : Finset (Place F)) (q : FinitePlace F)
    (hq : Sum.inr q ∈ S) :
    ∃ m : Q.BoundedQuotient Z S, m ≠ 1 ∧ (∀ y, y = 1 ∨ y = m) ∧
      ∀ i, X.localMatrix (.inr q) i
        (Q.atComponent (.inr q) ((G.localization (.inr q)).index i) (Quotient.out m).val) = -1 := by
  obtain ⟨i₀⟩ := G.nonempty
  have := X.single
  obtain ⟨z, hz⟩ := X.exists_negPoint Q i₀
  have hneg : ∀ (v : Place F) (i : G.Index),
      X.localMatrix v i (Q.atComponent v ((G.localization v).index i) z) = -1 := by
    intro v i
    obtain rfl := Subsingleton.elim i i₀
    exact X.localMatrix_negPoint Q v i z hz
  let zb : Q.boundedOutside S := ⟨z, X.mem_boundedOutside Q S z⟩
  have hmk : ∀ a b : Q.boundedOutside S,
      (QuotientGroup.mk a : Q.BoundedQuotient Z S) = QuotientGroup.mk b ↔ a = b := by
    intro a b
    rw [QuotientGroup.eq]
    constructor
    · intro h
      exact inv_mul_eq_one.mp (X.eq_one_of_mem_torusKernel Q S ⟨_, hq⟩ h)
    · rintro rfl
      rw [inv_mul_cancel]
      exact one_mem _
  refine ⟨QuotientGroup.mk zb, ?_, ?_, ?_⟩
  · intro h
    have h' : (QuotientGroup.mk zb : Q.BoundedQuotient Z S) = QuotientGroup.mk 1 := h
    have hz1 : z = 1 := congrArg Subtype.val ((hmk _ _).mp h')
    have := hneg (.inr q) i₀
    rw [hz1, map_one, localMatrix_one] at this
    exact neg_ne_one_matrix (.inr q) this.symm
  · intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rcases X.localMatrix_atComponent Q (.inr q) i₀ y.val with h | h
    · left
      have hy : y = 1 := Subtype.ext (X.eq_one_of_localMatrix Q _ i₀ _ h)
      rw [hy]
      rfl
    · right
      rw [hmk]
      apply Subtype.ext
      have h1 : y.val * z = 1 := by
        apply X.eq_one_of_localMatrix Q (.inr q) i₀
        rw [map_mul, X.localMatrix_mul, h, hneg]
        simp
      calc y.val = z⁻¹ := eq_inv_of_mul_eq_one_left h1
        _ = z := inv_eq_of_mul_eq_one_left (X.mul_self_eq_one Q (.inr q) z)
  · intro i
    have hout : Quotient.out (QuotientGroup.mk zb : Q.BoundedQuotient Z S) = zb :=
      (hmk _ _).mp (QuotientGroup.out_eq' _)
    rw [hout]
    exact hneg _ i

/-! ### A clopen trace condition at a finite place -/

theorem exists_clopen (q : FinitePlace F) :
    ∃ B : Set (AtPlace F (.inr q)), IsClopen B ∧ (2 : AtPlace F (.inr q)) ∈ B ∧
      (-2 : AtPlace F (.inr q)) ∉ B := by
  let K := FiniteCompletion F q
  have h4 : (4 : K) ≠ 0 := by
    intro h
    have h' : algebraMap F K 4 = algebraMap F K 0 := by rw [map_ofNat, h, map_zero]
    have := (algebraMap F K).injective h'
    norm_num at this
  let B : Set K := (fun x => x - 2) ⁻¹' {x | Valued.v.restrict x < Valued.v.restrict (4 : K)}
  have hB : @IsClopen K _ B := (Valued.isClopen_ball K _).preimage (continuous_sub_right (2 : K))
  refine ⟨B, hB, ?_, ?_⟩
  · show Valued.v.restrict ((2 : K) - 2) < Valued.v.restrict (4 : K)
    rw [sub_self, Valuation.restrict_lt_iff, map_zero]
    exact (Valuation.pos_iff _).mpr h4
  · show ¬ Valued.v.restrict ((-2 : K) - 2) < Valued.v.restrict (4 : K)
    rw [Valuation.restrict_lt_iff, show (-2 : K) - 2 = -4 by ring, Valuation.map_neg]
    exact lt_irrefl _

theorem stableClopen_traceSet (v : Place F) (B : Set (AtPlace F v)) (hB : IsClopen B) :
    Z.StableClopen v (X.traceSet v B) := by
  refine ⟨fun j => ?_, fun x y t h => ?_⟩
  · let := ((G.localGroup v).component j).pointTopology
    have : {y : ((G.localGroup v).component j).points | ⟨j, y⟩ ∈ X.traceSet v B} =
        (fun y => X.ltr v ⟨j, y⟩) ⁻¹' B := by
      ext y
      exact X.mem_traceSet v B _
    rw [this]
    exact hB.preimage (X.continuous_ltr v j)
  · rw [X.mem_traceSet, X.mem_traceSet, X.ltr_eq_of_geometricallyConjugate v x
      (⟨y.1, rationalPoints.map ((Z.localTorus v).embed y.1) t * y.2⟩ :
        (G.localGroup v).toMultipleGroup.points) h, X.localEmbed_eq_one, one_mul]

end SplitSL2Data

/-! ### Linear forms on spans of bases -/

theorem basis_apply_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    {U : Submodule ℂ (M →ₗ[ℂ] ℂ)} {I : Type*} (b : Module.Basis I ℂ U) (a a' : M)
    (hb : ∀ k, (b k).val a' = (b k).val a) (L : U) : L.val a' = L.val a := by
  have h := b.ext (f₁ := (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) a').comp U.subtype)
    (f₂ := (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) a).comp U.subtype) (fun k => by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.applyₗ_apply_apply] using hb k)
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.applyₗ_apply_apply]
    using LinearMap.congr_fun h L

theorem basis_apply_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {U : Submodule ℂ (M →ₗ[ℂ] ℂ)} {I : Type*} (b : Module.Basis I ℂ U) (a' : M)
    (hb : ∀ k, (b k).val a' = 0) (L : U) : L.val a' = 0 := by
  have h := b.ext (f₁ := (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) a').comp U.subtype)
    (f₂ := 0) (fun k => by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.applyₗ_apply_apply, LinearMap.zero_apply] using hb k)
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.applyₗ_apply_apply,
    LinearMap.zero_apply] using LinearMap.congr_fun h L

/-! ### Cutting tests by clopen sets -/

section Cut

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
  {ζ : Z.Character} {S : Finset (Place F)}

theorem support_subset_image (T : GeometricTests ζ S) (h : T.space) (R : Set (Z.Domain S))
    (hR : @IsClosed _ (GeometricTests.domainTopology Z S) R)
    (hs : Function.support h.val ⊆ R) :
    T.support h ⊆ GeometricTests.forgetHeight Z S '' R := by
  let := GeometricTests.domainTopology Z S
  exact Set.image_mono (closure_minimal hs hR)

/-- A linear form vanishing off `A` does not see the cut of a test by a clopen set
containing the points over `A`, and kills the cut by a clopen set missing them. -/
theorem cut_apply (T : GeometricTests ζ S) (L : T.space →ₗ[ℂ] ℂ) (A : Set (G.Points S))
    (hL : ∀ h : T.space, Disjoint (T.support h) A → L h = 0)
    (R : Set (Z.Domain S)) (hR : @IsClopen _ (GeometricTests.domainTopology Z S) R)
    (h h' : T.space) (hh : h'.val = R.indicator h.val) :
    ((∀ x, GeometricTests.forgetHeight Z S x ∈ A → x ∈ R) → L h' = L h) ∧
    ((∀ x, GeometricTests.forgetHeight Z S x ∈ A → x ∉ R) → L h' = 0) := by
  let := GeometricTests.domainTopology Z S
  constructor
  · intro hA
    have hs : Function.support (h - h').val ⊆ Rᶜ := by
      intro x hx hxR
      apply hx
      rw [Submodule.coe_sub, Pi.sub_apply, hh, Set.indicator_of_mem hxR, sub_self]
    have h0 : L (h - h') = 0 := by
      apply hL
      rw [Set.disjoint_left]
      intro p hp hpA
      obtain ⟨x, hx, rfl⟩ := support_subset_image T (h - h') Rᶜ hR.compl.isClosed hs hp
      exact hx (hA x hpA)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro hA
    have hs : Function.support h'.val ⊆ R := by
      intro x hx
      by_contra hxR
      apply hx
      rw [hh, Set.indicator_of_notMem hxR]
    apply hL
    rw [Set.disjoint_left]
    intro p hp hpA
    obtain ⟨x, hx, rfl⟩ := support_subset_image T h' R hR.isClosed hs hp
    exact hA x hpA hx

end Cut

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

theorem continuous_domainTrace (S : Finset (Place F)) (w : S) :
    let := GeometricTests.domainTopology Z S
    Continuous (fun x : Z.Domain S =>
      X.ltr w.val (G.taggedPoint S w (GeometricTests.forgetHeight Z S x))) := by
  let : ∀ (v : S) (i : (G.localGroup v.val).Index),
      TopologicalSpace ((G.localGroup v.val).component i).points :=
    fun v i => ((G.localGroup v.val).component i).pointTopology
  let := GeometricTests.domainTopology Z S
  refine continuous_sigma fun j => ?_
  exact (X.continuous_ltr w.val (j w)).comp ((continuous_apply w).comp continuous_subtype_val)

theorem ltr_central_mul (Q : GlobalCentre G) (v : Place F) (z : rationalPoints Q.Z.toGrp)
    (c : AtPlace F v)
    (hc : ∀ i, X.localMatrix v i (Q.atComponent v ((G.localization v).index i) z) = c • 1)
    (a : (G.localGroup v).Index) (b : ((G.localGroup v).component a).points) :
    X.ltr v ⟨a, Q.atComponent v a z * b⟩ = c * X.ltr v ⟨a, b⟩ := by
  obtain ⟨i, rfl⟩ := index_surjective G v a
  rw [ltr_mk, ltr_mk, localMatrix_mul, hc, smul_mul_assoc, one_mul, Matrix.trace_smul,
    smul_eq_mul]

theorem ltr_conj_unipotent (v : Place F) (a : (G.localGroup v).Index)
    (h u : ((G.localGroup v).component a).points)
    (hu : ((G.localGroup v).component a).Unipotent u) : X.ltr v ⟨a, h * u * h⁻¹⟩ = 2 := by
  obtain ⟨i, rfl⟩ := index_surjective G v a
  rw [ltr_mk, trace_localMatrix_conj, X.trace_localMatrix_of_unipotent v i hu]

theorem ltr_translate (Q : GlobalCentre G) (S : Finset (Place F)) (w : S)
    (z : Q.boundedOutside S) (c : AtPlace F w.val)
    (hc : ∀ i, X.localMatrix w.val i
      (Q.atComponent w.val ((G.localization w.val).index i) z.val) = c • 1)
    (x : Z.Domain S) :
    X.ltr w.val (G.taggedPoint S w
        (GeometricTests.forgetHeight Z S (Q.translateDomain Z S z x))) =
      c * X.ltr w.val (G.taggedPoint S w (GeometricTests.forgetHeight Z S x)) :=
  X.ltr_central_mul Q w.val z.val c hc (x.1 w) (x.2.val w)

/-- An invariant form attached to a unipotent class vanishes off a set of points whose
trace at `w` is `2`. -/
theorem unipotent_support {S : Finset (Place F)} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T) (w : S) {α : D.Γ} (hα : α ∈ D.Γunip) :
    ∃ A : Set (G.Points S), (∀ p ∈ A, X.ltr w.val (G.taggedPoint S w p) = 2) ∧
      ∀ h : T.space, Disjoint (T.support h) A → D.invariant α h = 0 := by
  obtain ⟨C, -, hC, hvan⟩ := D.supported α
  refine ⟨⋃₀ C, ?_, hvan⟩
  rintro p ⟨c, hcC, hpc⟩
  obtain ⟨j, x, s, rfl, hs, hJ⟩ := hC c hcC
  obtain ⟨j₀, hj₀⟩ := hα
  have hs1 : s.val = 1 := by
    have hmem : (⟨j, s.val⟩ : G.Points S) ∈ Z.orbit (Z.domain S) j s.val :=
      ⟨1, 1, by simp [X.embedAt_eq_one]⟩
    rw [← hs, hj₀] at hmem
    obtain ⟨t, h, ht⟩ := hmem
    rw [X.embedAt_eq_one, one_mul, map_one] at ht
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj ht
    exact eq_of_heq hh
  obtain ⟨u, hu, -, hxu⟩ := (hJ w).2
  rw [hs1, Pi.one_apply, one_mul] at hxu
  rw [← hxu] at hu
  obtain ⟨t, h, rfl⟩ := hpc
  rw [X.embedAt_eq_one, one_mul, MulAut.conj_apply]
  exact X.ltr_conj_unipotent w.val (j w) (h.val w) (x.val w) hu

/-- Separation of the translates of a trace cut. -/
theorem sep {S : Finset (Place F)} {T : GeometricTests ζ S} (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space) (w : S) (B : Set (AtPlace F w.val))
    (hB : IsClopen B) (f g : T.space)
    (hg : g.val = ((G.taggedPoint S w ∘ GeometricTests.forgetHeight Z S) ⁻¹'
      X.traceSet w.val B).indicator f.val)
    (z : Q.boundedOutside S) (c : AtPlace F w.val)
    (hc : ∀ i, X.localMatrix w.val i
      (Q.atComponent w.val ((G.localization w.val).index i) z.val) = c • 1)
    (L : T.space →ₗ[ℂ] ℂ) (A : Set (G.Points S))
    (hA : ∀ p ∈ A, X.ltr w.val (G.taggedPoint S w p) = 2)
    (hL : ∀ h : T.space, Disjoint (T.support h) A → L h = 0) :
    (c * 2 ∈ B → L (Q.translateTest T hT z g) = L (Q.translateTest T hT z f)) ∧
    (c * 2 ∉ B → L (Q.translateTest T hT z g) = 0) := by
  let := GeometricTests.domainTopology Z S
  let R : Set (Z.Domain S) := (fun x => c * X.ltr w.val
    (G.taggedPoint S w (GeometricTests.forgetHeight Z S x))) ⁻¹' B
  have hR : IsClopen R := hB.preimage (continuous_const.mul (X.continuous_domainTrace S w))
  have hh : (Q.translateTest T hT z g).val = R.indicator (Q.translateTest T hT z f).val := by
    funext x
    have hiff : Q.translateDomain Z S z x ∈
        ((G.taggedPoint S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' X.traceSet w.val B) ↔
          x ∈ R := by
      rw [Set.mem_preimage, Function.comp_apply, X.mem_traceSet,
        X.ltr_translate Q S w z c hc x]
      rfl
    rw [GlobalCentre.translateTest_apply, hg, Set.indicator_apply, Set.indicator_apply]
    simp only [hiff, GlobalCentre.translateTest_apply]
  have hA' : ∀ x, GeometricTests.forgetHeight Z S x ∈ A → (x ∈ R ↔ c * 2 ∈ B) := by
    intro x hx
    show c * X.ltr w.val _ ∈ B ↔ _
    rw [hA _ hx]
  obtain ⟨h1, h2⟩ := cut_apply T L A hL R hR _ _ hh
  exact ⟨fun hc2 => h1 fun x hx => (hA' x hx).mpr hc2,
    fun hc2 => h2 fun x hx hxR => hc2 ((hA' x hx).mp hxR)⟩

/-- A trace cut of a stably null test is stably null. -/
theorem stablyNull_cut {S : Finset (Place F)} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T) (w : S) (B : Set (AtPlace F w.val)) (hB : IsClopen B)
    (f g : T.space)
    (hg : g.val = ((G.taggedPoint S w ∘ GeometricTests.forgetHeight Z S) ⁻¹'
      X.traceSet w.val B).indicator f.val)
    (hK : D.StableOrbitalKernels w) (hf : f ∈ D.stablyNull) : g ∈ D.stablyNull := by
  let := GeometricTests.domainTopology Z S
  obtain ⟨Bs, hBs, hiff⟩ := hK
  rw [hiff] at hf ⊢
  intro L hL
  obtain ⟨A, hrel, hvan⟩ := hBs L hL
  let R : Set (Z.Domain S) := (fun x => X.ltr w.val
    (G.taggedPoint S w (GeometricTests.forgetHeight Z S x))) ⁻¹' B
  have hR : IsClopen R := hB.preimage (X.continuous_domainTrace S w)
  have hg' : g.val = R.indicator f.val := by
    rw [hg]
    congr 1
    ext x
    exact X.mem_traceSet _ B _
  obtain ⟨h1, h2⟩ := cut_apply T L A hvan R hR f g hg'
  by_cases hex : ∃ x, GeometricTests.forgetHeight Z S x ∈ A ∧ x ∈ R
  · obtain ⟨x₀, hx₀A, hx₀R⟩ := hex
    rw [h1 ?_]
    · exact hf L hL
    intro x hxA
    obtain ⟨t, ht⟩ := hrel _ hxA _ hx₀A
    have hst := (X.stableClopen_traceSet w.val B hB).2
      (G.taggedPoint S w (GeometricTests.forgetHeight Z S x))
      (G.taggedPoint S w (GeometricTests.forgetHeight Z S x₀)) t ht
    rw [X.mem_traceSet, X.mem_traceSet] at hst
    exact hst.mpr hx₀R
  · simp only [not_exists, not_and] at hex
    exact h2 hex

end SplitSL2Data

/-! ### Finite sums -/

theorem finsum_mem_mul_ite {I : Type*} (s : Set I) (a b x : I → ℂ) (P : Prop) [Decidable P]
    (h : ∀ i ∈ s, b i = if P then x i else 0) :
    ∑ᶠ i ∈ s, a i * b i = if P then ∑ᶠ i ∈ s, a i * x i else 0 := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    exact finsum_mem_congr rfl fun i hi => by simp only [h i hi, hP, ↓reduceIte]
  · simp only [hP, ↓reduceIte]
    exact (finsum_mem_congr rfl fun i hi => by
      simp only [h i hi, hP, ↓reduceIte, mul_zero]).trans (finsum_mem_zero s)

/-- Linear independence of finitely many linear forms detects vanishing coefficients. -/
theorem eq_zero_of_linearIndependent {I M : Type*} (s : Set I) (φ : I → M → ℂ) (d : I → ℂ)
    (hfin : (s ∩ Function.support d).Finite)
    (hli : LinearIndependent ℂ (fun α : ↥s => φ α.val))
    (hsum : ∀ m, ∑ᶠ α ∈ s, d α * φ α m = 0) : ∀ α ∈ s, d α = 0 := by
  have hfin' : (Function.support fun α : ↥s => d α.val).Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun α hα => ⟨α.2, hα⟩
  let l : ↥s →₀ ℂ := Finsupp.ofSupportFinite (fun α => d α.val) hfin'
  have hlx : ∀ α, l α = d α.val := fun α => rfl
  have hl : Finsupp.linearCombination ℂ (fun α : ↥s => φ α.val) l = 0 := by
    funext m
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
    have h1 := hsum m
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_support_subset _
      (s := l.support) (fun α hα => by
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hlx]
        exact left_ne_zero_of_mul hα)] at h1
    simpa only [Pi.smul_apply, smul_eq_mul, hlx] using h1
  have hl0 := linearIndependent_iff.mp hli l hl
  intro α hα
  have h := DFunLike.congr_fun hl0 ⟨α, hα⟩
  rwa [hlx, Finsupp.coe_zero, Pi.zero_apply] at h

/-- A difference of coefficients, each finitely supported on `s`, distributes over the sum. -/
theorem finsum_mem_sub_mul_of_finite {I : Type*} (s : Set I) (a b x : I → ℂ)
    (ha : (s ∩ Function.support a).Finite) (hb : (s ∩ Function.support b).Finite) :
    ∑ᶠ i ∈ s, (a i - b i) * x i = ∑ᶠ i ∈ s, a i * x i - ∑ᶠ i ∈ s, b i * x i := by
  have ht : (s ∩ (Function.support a ∪ Function.support b)).Finite := by
    rw [Set.inter_union_distrib_left]
    exact ha.union hb
  have e : ∀ c : I → ℂ, (∀ i, c i ≠ 0 → a i ≠ 0 ∨ b i ≠ 0) →
      ∑ᶠ i ∈ s, c i = ∑ᶠ i ∈ s ∩ (Function.support a ∪ Function.support b), c i :=
    fun c hc => finsum_mem_inter_support_eq' c s _ fun i hi =>
      ⟨fun hs => ⟨hs, hc i hi⟩, fun h => h.1⟩
  have h1 : ∑ᶠ i ∈ s, (a i - b i) * x i =
      ∑ᶠ i ∈ s ∩ (Function.support a ∪ Function.support b), (a i - b i) * x i :=
    e _ fun i hi => by
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      rw [hc.1, hc.2, sub_zero, zero_mul] at hi
      exact hi rfl
  have h2 : ∑ᶠ i ∈ s, a i * x i =
      ∑ᶠ i ∈ s ∩ (Function.support a ∪ Function.support b), a i * x i :=
    e _ fun i hi => Or.inl (left_ne_zero_of_mul hi)
  have h3 : ∑ᶠ i ∈ s, b i * x i =
      ∑ᶠ i ∈ s ∩ (Function.support a ∪ Function.support b), b i * x i :=
    e _ fun i hi => Or.inr (left_ne_zero_of_mul hi)
  rw [h1, h2, h3]
  exact (finsum_mem_congr rfl fun i _ => sub_mul _ _ _).trans
    (finsum_mem_sub_distrib (fun i => a i * x i) (fun i => b i * x i) ht)

/-- If every vector of `W` can be cut, inside `W`, to the single term `z₀` of a family of
forms, then the vanishing of the sum of the family on `W` gives the vanishing of each term. -/
theorem vanish_of_isolate {Y M : Type*} [DecidableEq Y] (W : Set M) (Φ : Y → M → ℂ)
    (hiso : ∀ f ∈ W, ∀ z₀, ∃ g ∈ W, ∀ y, Φ y g = if y = z₀ then Φ y f else 0)
    (hsum : ∀ f ∈ W, ∑ᶠ z, Φ z f = 0) : ∀ f ∈ W, ∀ z, Φ z f = 0 := by
  intro f hf z₀
  obtain ⟨g, hg, hΦ⟩ := hiso f hf z₀
  have h := hsum g hg
  rw [finsum_eq_single _ z₀ fun y hy => by rw [hΦ y, ite_eq_right hy]] at h
  rwa [hΦ z₀, ite_eq_left rfl] at h

namespace SplitSL2Data

variable {F : Type u} [Field F] [NumberField F]
  {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

/-- Coordinates in a finitely supported family vanish off finitely many unipotent indices. -/
theorem finite_unipotentPart_support {S : Finset (Place F)} {κ : ζ.Part S → Type u}
    (c : ∀ p, κ p →₀ ℂ) :
    {x : Σ p, κ p | ζ.IsUnipotentPart S x.1 ∧ c x.1 x.2 ≠ 0}.Finite := by
  by_cases h : ∃ p, ζ.IsUnipotentPart S p
  · obtain ⟨p, hp⟩ := h
    refine (((c p).support.finite_toSet).image (Sigma.mk p)).subset ?_
    rintro ⟨p', k⟩ ⟨hu, hc⟩
    obtain rfl := hu.unique hp
    exact ⟨k, Finsupp.mem_support_iff.mpr hc, rfl⟩
  · refine Set.finite_empty.subset ?_
    rintro ⟨p', k⟩ ⟨hu, -⟩
    exact (h ⟨p', hu⟩).elim

include X in
theorem out_one (Q : GlobalCentre G) (S : Finset (Place F)) (v : S)
    (y : Q.BoundedQuotient Z S) (hy : y = 1) : Quotient.out y = 1 := by
  subst hy
  exact X.eq_one_of_mem_torusKernel Q S v
    ((QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' 1))

include X in
theorem classTranslate_one (Q : GlobalCentre G) (S : Finset (Place F)) (v : S)
    (T : GeometricTests ζ S) (hT : Q.TranslationInvariant Z S T.space) (f : T.space) :
    Q.classTranslate T hT 1 f = f := by
  apply Subtype.ext
  funext x
  change f.val (Q.translateDomain Z S (Quotient.out (1 : Q.BoundedQuotient Z S)) x) = f.val x
  have hx : Q.translateDomain Z S (Quotient.out (1 : Q.BoundedQuotient Z S)) x = x := by
    rw [X.out_one Q S v 1 rfl]
    obtain ⟨j, y⟩ := x
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    change Q.atIndices S j (1 : Q.boundedOutside S).val * y.val = y.val
    rw [OneMemClass.coe_one, map_one, one_mul]
  rw [hx]

/-- The two classes with their signs at `q`. -/
theorem sign_cases (Q : GlobalCentre G) (S : Finset (Place F)) (q : FinitePlace F)
    (hq : Sum.inr q ∈ S) :
    ∃ m : Q.BoundedQuotient Z S, m ≠ 1 ∧ ∀ y : Q.BoundedQuotient Z S,
      (y = 1 ∧ ∀ i, X.localMatrix (.inr q) i (Q.atComponent (.inr q)
        ((G.localization (.inr q)).index i) (Quotient.out y).val) =
          (1 : AtPlace F (.inr q)) • 1) ∨
      (y = m ∧ ∀ i, X.localMatrix (.inr q) i (Q.atComponent (.inr q)
        ((G.localization (.inr q)).index i) (Quotient.out y).val) =
          (-1 : AtPlace F (.inr q)) • 1) := by
  obtain ⟨m, hm1, hy, hmneg⟩ := X.boundedQuotient_eq Q S q hq
  refine ⟨m, hm1, fun y => ?_⟩
  rcases hy y with rfl | rfl
  · refine Or.inl ⟨rfl, fun i => ?_⟩
    rw [X.out_one Q S ⟨Sum.inr q, hq⟩ _ rfl, OneMemClass.coe_one, map_one, X.localMatrix_one,
      one_smul]
  · exact Or.inr ⟨rfl, fun i => by rw [hmneg i, neg_smul, one_smul]⟩

/-- Cutting by a clopen trace condition that holds at `2` exactly for the sign of `z₀`
keeps the unipotent forms at the translate by `z₀` and kills them at the other one. -/
theorem cut_translates {S : Finset (Place F)} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T) (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (q : FinitePlace F) (hq : Sum.inr q ∈ S) (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩)
    (B : Set (AtPlace F (.inr q))) (hB : IsClopen B) (z₀ : Q.BoundedQuotient Z S)
    (hcy : ∀ y : Q.BoundedQuotient Z S, ∃ c : AtPlace F (.inr q),
      (∀ i, X.localMatrix (.inr q) i (Q.atComponent (.inr q) ((G.localization (.inr q)).index i)
        (Quotient.out y).val) = c • 1) ∧ (c * 2 ∈ B ↔ y = z₀))
    (f : T.space) :
    ∃ g : T.space, g.val = ((G.taggedPoint S ⟨Sum.inr q, hq⟩ ∘
        GeometricTests.forgetHeight Z S) ⁻¹' X.traceSet (.inr q) B).indicator f.val ∧
      T.support g ⊆ T.support f ∧
      (D.StableOrbitalKernels ⟨Sum.inr q, hq⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      ∀ y : Q.BoundedQuotient Z S,
        (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) =
          if y = z₀ then D.invariant α (Q.classTranslate T hT y f) else 0) ∧
        (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) =
          if y = z₀ then D.endoscopic β (Q.classTranslate T hT y f) else 0) := by
  have hU := X.stableClopen_traceSet (.inr q) B hB
  let g : T.space := ⟨_, hcut _ hU f⟩
  have key : ∀ (y : Q.BoundedQuotient Z S) (L : T.space →ₗ[ℂ] ℂ) (A : Set (G.Points S)),
      (∀ p ∈ A, X.ltr (.inr q) (G.taggedPoint S ⟨Sum.inr q, hq⟩ p) = 2) →
      (∀ h : T.space, Disjoint (T.support h) A → L h = 0) →
      L (Q.classTranslate T hT y g) = if y = z₀ then L (Q.classTranslate T hT y f) else 0 := by
    intro y L A hA hL
    obtain ⟨c, hc, hc2⟩ := hcy y
    obtain ⟨k1, k2⟩ := X.sep Q hT ⟨Sum.inr q, hq⟩ B hB f g rfl (Quotient.out y) c hc L A hA hL
    by_cases h : y = z₀
    · rw [ite_eq_left h]
      exact k1 (hc2.mpr h)
    · rw [ite_eq_right h]
      exact k2 fun h' => h (hc2.mp h')
  have hinv : ∀ y : Q.BoundedQuotient Z S, ∀ α ∈ D.Γunip,
      D.invariant α (Q.classTranslate T hT y g) =
        if y = z₀ then D.invariant α (Q.classTranslate T hT y f) else 0 := by
    intro y α hα
    obtain ⟨A, hA, hL⟩ := X.unipotent_support D ⟨Sum.inr q, hq⟩ hα
    exact key y _ A hA hL
  refine ⟨g, rfl, ?_, X.stablyNull_cut D ⟨Sum.inr q, hq⟩ B hB f g rfl,
    fun y => ⟨hinv y, fun β hβ => ?_⟩⟩
  · let := GeometricTests.domainTopology Z S
    exact Set.image_mono (closure_mono fun x hx =>
      (Set.indicator_apply_ne_zero.mp (Function.mem_support.mp hx)).2)
  · have hk : ∀ k, (D.A β.1 k).val (Q.classTranslate T hT y g) =
        if y = z₀ then (D.A β.1 k).val (Q.classTranslate T hT y f) else 0 := fun k =>
      hinv y ⟨β.1, k⟩ ((D.mem_Γunip_iff_part ⟨β.1, k⟩).mpr hβ)
    by_cases h : y = z₀
    · rw [ite_eq_left h]
      exact basis_apply_eq (D.A β.1) _ _
        (fun k => (hk k).trans (ite_eq_left h)) (D.B β.1 β.2)
    · rw [ite_eq_right h]
      exact basis_apply_zero (D.A β.1) _
        (fun k => (hk k).trans (ite_eq_right h)) (D.B β.1 β.2)

/-- The separation of the two translates by a trace cut at `q`. -/
theorem separation {S : Finset (Place F)} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T) (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (q : FinitePlace F) (hq : Sum.inr q ∈ S) (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩)
    (B : Set (AtPlace F (.inr q))) (hB : IsClopen B) (h2 : (2 : AtPlace F (.inr q)) ∈ B)
    (hm2 : (-2 : AtPlace F (.inr q)) ∉ B) :
    Z.StableClopen (.inr q) (X.traceSet (.inr q) B) ∧
    ∀ f : T.space, ∃ g : T.space, g.val = ((G.taggedPoint S ⟨Sum.inr q, hq⟩ ∘
        GeometricTests.forgetHeight Z S) ⁻¹' X.traceSet (.inr q) B).indicator f.val ∧
      T.support g ⊆ T.support f ∧
      (D.StableOrbitalKernels ⟨Sum.inr q, hq⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      ∀ y : Q.BoundedQuotient Z S,
        (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) =
          if y = 1 then D.invariant α (Q.classTranslate T hT y f) else 0) ∧
        (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) =
          if y = 1 then D.endoscopic β (Q.classTranslate T hT y f) else 0) := by
  obtain ⟨m, hm1, hcases⟩ := X.sign_cases Q S q hq
  have hcy : ∀ y : Q.BoundedQuotient Z S, ∃ c : AtPlace F (.inr q),
      (∀ i, X.localMatrix (.inr q) i (Q.atComponent (.inr q) ((G.localization (.inr q)).index i)
        (Quotient.out y).val) = c • 1) ∧ (c * 2 ∈ B ↔ y = 1) := by
    intro y
    rcases hcases y with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · exact ⟨1, hc, by simp [h2]⟩
    · exact ⟨-1, hc, by rw [neg_one_mul]; exact iff_of_false hm2 hm1⟩
  exact ⟨X.stableClopen_traceSet (.inr q) B hB,
    fun f => X.cut_translates D Q hT q hq hcut B hB 1 hcy f⟩

include X in
/-- For each class `z₀` there is a cut of any test keeping the unipotent forms at the
translate by `z₀` and killing them at the other translate. -/
theorem isolate {S : Finset (Place F)} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T) (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (q : FinitePlace F) (hq : Sum.inr q ∈ S) (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩)
    (z₀ : Q.BoundedQuotient Z S) (f : T.space) :
    ∃ g : T.space, T.support g ⊆ T.support f ∧
      (D.StableOrbitalKernels ⟨Sum.inr q, hq⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      ∀ y : Q.BoundedQuotient Z S,
        (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) =
          if y = z₀ then D.invariant α (Q.classTranslate T hT y f) else 0) ∧
        (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) =
          if y = z₀ then D.endoscopic β (Q.classTranslate T hT y f) else 0) := by
  obtain ⟨B, hB, h2, hm2⟩ := exists_clopen q
  obtain ⟨m, hm1, hcases⟩ := X.sign_cases Q S q hq
  rcases hcases z₀ with ⟨hz, -⟩ | ⟨hz, -⟩
  · subst hz
    obtain ⟨g, -, h1, h2', h3⟩ :=
      (X.separation D Q hT q hq hcut B hB h2 hm2).2 f
    exact ⟨g, h1, h2', h3⟩
  · let B' : Set (AtPlace F (.inr q)) := (fun x => -x) ⁻¹' B
    have hB' : IsClopen B' := hB.preimage continuous_neg
    have hcy : ∀ y : Q.BoundedQuotient Z S, ∃ c : AtPlace F (.inr q),
        (∀ i, X.localMatrix (.inr q) i (Q.atComponent (.inr q)
          ((G.localization (.inr q)).index i) (Quotient.out y).val) = c • 1) ∧
        (c * 2 ∈ B' ↔ y = z₀) := by
      intro y
      rw [hz]
      rcases hcases y with ⟨hy, hc⟩ | ⟨hy, hc⟩
      · refine ⟨1, hc, iff_of_false ?_ (by rw [hy]; exact Ne.symm hm1)⟩
        show -((1 : AtPlace F (.inr q)) * 2) ∈ B → False
        rw [one_mul]
        exact hm2
      · refine ⟨-1, hc, iff_of_true ?_ hy⟩
        show -((-1 : AtPlace F (.inr q)) * 2) ∈ B
        rw [neg_one_mul, neg_neg]
        exact h2
    obtain ⟨g, -, h1, h2', h3⟩ := X.cut_translates D Q hT q hq hcut B' hB' z₀ hcy f
    exact ⟨g, h1, h2', h3⟩

/-! ### The translated unipotent forms of a cut -/

section Forms

variable [DecidableEq (Place F)] {S : Finset (Place F)} {T : GeometricTests ζ S}
  (D : DistributionBasis ζ S T) (C : CoefficientFamilies.{u,v,w,r} D) (Q : GlobalCentre G)
  (hT : Q.TranslationInvariant Z S T.space)

theorem endoscopicForm_cut (u : (empty D).tests) (f g : T.space) (z₀ y : Q.BoundedQuotient Z S)
    (hg : ∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) =
      if y = z₀ then D.invariant α (Q.classTranslate T hT y f) else 0) :
    (emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C u y g =
      if y = z₀ then (emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C u y f else 0 :=
  finsum_mem_mul_ite C.ΓEunip (fun α => (emptyIndexed D).aEndUnipS C u α)
    (fun α => D.invariant α (Q.classTranslate T hT y g))
    (fun α => D.invariant α (Q.classTranslate T hT y f)) (y = z₀) fun α hα => hg α hα.2

theorem unipotentForm_cut (u : (empty D).tests) (f g : T.space) (z₀ y : Q.BoundedQuotient Z S)
    (hg : ∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) =
      if y = z₀ then D.invariant α (Q.classTranslate T hT y f) else 0) :
    (emptyIndexed D).translateUnipotentForm C Q hT u y g =
      if y = z₀ then (emptyIndexed D).translateUnipotentForm C Q hT u y f else 0 :=
  finsum_mem_mul_ite D.ΓellUnip (fun α => (emptyIndexed D).aUnipS C u α)
    (fun α => D.invariant α (Q.classTranslate T hT y g))
    (fun α => D.invariant α (Q.classTranslate T hT y f)) (y = z₀) fun α hα => hg α hα.2

theorem stableForm_cut (h : G.toMultipleGroup.IsQuasiSplit) (u : (empty D).tests)
    (f g : T.space) (z₀ y : Q.BoundedQuotient Z S)
    (hg : ∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) =
      if y = z₀ then D.endoscopic β (Q.classTranslate T hT y f) else 0) :
    (emptyIndexed D).translateStableUnipotentForm C Q hT C h u y g =
      if y = z₀ then (emptyIndexed D).translateStableUnipotentForm C Q hT C h u y f else 0 :=
  finsum_mem_mul_ite C.ΔEunip (fun β => (emptyIndexed D).bUnipS C h u β)
    (fun β => D.endoscopic β (Q.classTranslate T hT y g))
    (fun β => D.endoscopic β (Q.classTranslate T hT y f)) (y = z₀) fun β hβ => hg β hβ.2

include X in
/-- The vanishing of the sum of the translates of `I^E_unip - I_unip` on admissible tests
gives the vanishing of each translate. -/
theorem endoscopic_vanish (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩)
    (hsum : ∀ f ∈ T.adm, (∑ᶠ z, ((emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C
      (emptyUnit D) z f - (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) z f)) = 0) :
    ∀ f ∈ T.adm, ∀ z, (emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C (emptyUnit D) z f -
      (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) z f = 0 := by
  refine vanish_of_isolate (T.adm : Set T.space) _ ?_ hsum
  intro f hf z₀
  obtain ⟨g, hsupp, -, hy⟩ := X.isolate D Q hT q hq hcut z₀ f
  refine ⟨g, Admissible.mono hf (Set.image_mono hsupp), fun y => ?_⟩
  rw [endoscopicForm_cut D C Q hT _ f g z₀ y (hy y).1, unipotentForm_cut D C Q hT _ f g z₀ y (hy y).1]
  split_ifs <;> simp

include X in
/-- The vanishing of the sum of the translates of `S^G_unip` on stably null admissible tests
gives the vanishing of each translate. -/
theorem stable_vanish (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩) (h : G.toMultipleGroup.IsQuasiSplit)
    (hk : D.StableOrbitalKernels ⟨Sum.inr q, hq⟩)
    (hsum : ∀ f ∈ T.adm ⊓ D.stablyNull,
      (∑ᶠ z, (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) z f) = 0) :
    ∀ f ∈ T.adm ⊓ D.stablyNull, ∀ z,
      (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) z f = 0 := by
  refine vanish_of_isolate ((T.adm ⊓ D.stablyNull : Submodule ℂ T.space) : Set T.space) _ ?_ hsum
  intro f hf z₀
  obtain ⟨hfa, hfn⟩ := Submodule.mem_inf.mp hf
  obtain ⟨g, hsupp, hnull, hy⟩ := X.isolate D Q hT q hq hcut z₀ f
  exact ⟨g, Submodule.mem_inf.mpr ⟨Admissible.mono hfa (Set.image_mono hsupp), hnull hk hfn⟩,
    fun y => stableForm_cut D C Q hT h _ f g z₀ y (hy y).2⟩

include X in
/-- Linear independence of the evaluations on `Γ^E_unip` turns the vanishing of
`I^E_unip - I_unip` at the identity translate into `a^{G,E}_ell = a^G_ell` there. -/
theorem coefficient_eq (v : S) (hEI : C.EllipticInputs)
    (hli : LinearIndependent ℂ (fun α : ↥C.ΓEunip => fun f : ↥T.adm => D.invariant α.val f.val))
    (h0 : ∀ f ∈ T.adm, (emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C (emptyUnit D) 1 f -
      (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) 1 f = 0) :
    ∀ α ∈ C.ΓEunip, C.aEndEll α = C.aEll α := by
  have hfin : ∀ c : ∀ p, D.gamma p →₀ ℂ,
      (C.ΓEunip ∩ Function.support fun α : D.Γ => c α.1 α.2).Finite := fun c =>
    (finite_unipotentPart_support c).subset fun α hα =>
      ⟨(D.mem_Γunip_iff_part α).mp hα.1.2, hα.2⟩
  have hsum : ∀ f : ↥T.adm,
      ∑ᶠ α ∈ C.ΓEunip, (C.aEndEll α - C.aEll α) * D.invariant α f.val = 0 := by
    intro f
    have h := h0 f.val f.2
    change ∑ᶠ α ∈ C.ΓEunip, (emptyIndexed D).aEndUnipS C (emptyUnit D) α *
        D.invariant α (Q.classTranslate T hT 1 f.val) -
      ∑ᶠ α ∈ D.ΓellUnip, (emptyIndexed D).aUnipS C (emptyUnit D) α *
        D.invariant α (Q.classTranslate T hT 1 f.val) = 0 at h
    rw [X.classTranslate_one Q S v T hT f.val] at h
    have e1 : ∑ᶠ α ∈ C.ΓEunip, (emptyIndexed D).aEndUnipS C (emptyUnit D) α *
        D.invariant α f.val = ∑ᶠ α ∈ C.ΓEunip, C.aEndEll α * D.invariant α f.val :=
      finsum_mem_congr rfl fun α hα => by rw [aEndUnipS_emptyUnit D C α hα]
    have e2 : ∑ᶠ α ∈ D.ΓellUnip, (emptyIndexed D).aUnipS C (emptyUnit D) α *
        D.invariant α f.val = ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α f.val :=
      finsum_mem_congr rfl fun α hα => by rw [aUnipS_emptyUnit D C α hα]
    have e3 : ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α f.val =
        ∑ᶠ α ∈ C.ΓEunip, C.aEll α * D.invariant α f.val :=
      finsum_mem_inter_support_eq' _ _ _ fun α hα =>
        ⟨fun h' => ⟨C.extended_of_elliptic h'.1, h'.2⟩,
          fun h' => ⟨(hEI.1 α (left_ne_zero_of_mul hα)).1, h'.2⟩⟩
    rw [e1, e2, e3] at h
    exact (finsum_mem_sub_mul_of_finite C.ΓEunip C.aEndEll C.aEll (fun α => D.invariant α f.val)
      (hfin (C.endoscopicCoordinates .elliptic)) (hfin (C.invariant .elliptic))).trans h
  intro α hα
  exact sub_eq_zero.mp (eq_zero_of_linearIndependent C.ΓEunip
    (fun α (f : ↥T.adm) => D.invariant α f.val) (fun α => C.aEndEll α - C.aEll α)
    ((hfin (C.endoscopicCoordinates .elliptic)).union (hfin (C.invariant .elliptic)) |>.subset
      fun β hβ => by
        by_cases h : C.aEndEll β = 0
        · refine Or.inr ⟨hβ.1, fun h' => hβ.2 ?_⟩
          change C.aEndEll β - C.aEll β = 0
          change C.aEll β = 0 at h'
          rw [h, h', sub_zero]
        · exact Or.inl ⟨hβ.1, h⟩)
    hli hsum α hα)

include X in
/-- Linear independence of the transfers on `Δ^E_unip \ Δ_unip` over stably null tests turns
the vanishing of `S^G_unip` at the identity translate into `b^G_ell = 0` there. -/
theorem stable_coefficient_eq_zero (v : S) (h : G.toMultipleGroup.IsQuasiSplit)
    (hli : LinearIndependent ℂ (fun β : ↥(C.ΔEunip \ C.Δunip) =>
      fun f : ↥(T.adm ⊓ D.stablyNull) => D.endoscopic β.val f.val))
    (h0 : ∀ f ∈ T.adm ⊓ D.stablyNull,
      (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) 1 f = 0) :
    ∀ β ∈ C.ΔEunip, β ∉ C.Δunip → C.bEll h β = 0 := by
  have hsum : ∀ f : ↥(T.adm ⊓ D.stablyNull),
      ∑ᶠ β ∈ C.ΔEunip \ C.Δunip, C.bEll h β * D.endoscopic β f.val = 0 := by
    intro f
    have h1 := h0 f.val f.2
    change ∑ᶠ β ∈ C.ΔEunip, (emptyIndexed D).bUnipS C h (emptyUnit D) β *
      D.endoscopic β (Q.classTranslate T hT 1 f.val) = 0 at h1
    rw [X.classTranslate_one Q S v T hT f.val] at h1
    have e1 : ∑ᶠ β ∈ C.ΔEunip, (emptyIndexed D).bUnipS C h (emptyUnit D) β *
        D.endoscopic β f.val = ∑ᶠ β ∈ C.ΔEunip, C.bEll h β * D.endoscopic β f.val :=
      finsum_mem_congr rfl fun β hβ => by rw [bUnipS_emptyUnit D C h β hβ]
    have e2 : ∑ᶠ β ∈ C.ΔEunip, C.bEll h β * D.endoscopic β f.val =
        ∑ᶠ β ∈ C.ΔEunip \ C.Δunip, C.bEll h β * D.endoscopic β f.val :=
      finsum_mem_inter_support_eq' _ _ _ fun β hβ => by
        refine ⟨fun hE => ⟨hE, fun hu => ?_⟩, fun hd => hd.1⟩
        apply right_ne_zero_of_mul hβ
        exact LinearMap.mem_ker.mp (hu.1.2 (Submodule.mem_inf.mp f.2).2)
    rw [← e2, ← e1]
    exact h1
  intro β hβ hnu
  have hfin : ((C.ΔEunip \ C.Δunip) ∩ Function.support fun β => C.bEll h β).Finite :=
    (finite_unipotentPart_support (C.residualCoordinates .elliptic)).subset fun β hβ =>
      ⟨hβ.1.1.2, hβ.2⟩
  exact eq_zero_of_linearIndependent (C.ΔEunip \ C.Δunip)
    (fun β (f : ↥(T.adm ⊓ D.stablyNull)) => D.endoscopic β f.val) (fun β => C.bEll h β)
    hfin hli hsum β ⟨hβ, hnu⟩

end Forms

end SplitSL2Data

/-- STF III §9, pp. 130–131, for split `SL₂` with trivial central data at `V = S`. -/
theorem sl2CentralSeparation (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)]
    (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character) (X : SplitSL2Data G Z ζ)
    (S : Finset (Place F)) (T : GeometricTests ζ S) (D : DistributionBasis ζ S T)
    (C : CoefficientFamilies.{u,v,w,r} D) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩) :
    SL2CentralSeparationStatement F G Z ζ X S T D C Q hT q hq hcut := by
  unfold SL2CentralSeparationStatement
  intro w τ I u₀ E cut
  have h4 := X.endoscopic_vanish D C Q hT q hq hcut
  exact ⟨X.boundedQuotient_eq Q S q hq, SplitSL2Data.exists_clopen q,
    fun B hB h2 hm2 => X.separation D Q hT q hq hcut B hB h2 hm2, h4,
    fun hEI hli hsum => X.coefficient_eq D C Q hT ⟨Sum.inr q, hq⟩ hEI hli
      fun f hf => h4 hsum f hf 1,
    fun h => ⟨fun hk => X.stable_vanish D C Q hT q hq hcut h hk,
      fun hk hli hsum => X.stable_coefficient_eq_zero D C Q hT ⟨Sum.inr q, hq⟩ h hli
        fun f hf => X.stable_vanish D C Q hT q hq hcut h hk hsum f hf 1⟩⟩

end Langlands.Stabilization.Geometric
