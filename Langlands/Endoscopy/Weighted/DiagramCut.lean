import Langlands.Endoscopy.Weighted.CutCharacters
import Langlands.Endoscopy.Weighted.DiagramCentersProof

/-! # The diagram quotient on two fixed Levi centers -/

noncomputable section
open Classical Module
namespace Langlands.Endoscopy.Weighted
open Nonstandard GMFamily LogGerm Unramified InvariantCut InvariantCut.Characters
open DiagramCentersProof

namespace DiagramTorusMaps
variable {D D' E A B : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)

/-- Transpose an integral cocharacter map through the two perfect pairings. -/
def weightPull {D D' : BasedDatum.{0,0,0}} (f : D.Y →ₗ[ℤ] D'.Y) : D'.X →ₗ[ℤ] D.X :=
  D.datum.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ D'.datum.toPerfPair.toLinearMap

theorem weightPull_pair {D D' : BasedDatum.{0,0,0}} (f : D.Y →ₗ[ℤ] D'.Y) (x : D'.X) (y : D.Y) :
    D.datum.toLinearMap (weightPull (D := D) (D' := D') f x) y = D'.datum.toLinearMap x (f y) := by
  have he : D.datum.toPerfPair (weightPull (D := D) (D' := D') f x) =
      f.dualMap (D'.datum.toPerfPair x) := LinearEquiv.apply_symm_apply _ _
  exact LinearMap.congr_fun he y

abbrev pull := weightPull (D := D) (D' := D') T.π.toIntLinearMap

/-- The transpose of the norm factored through the quotient. -/
def back : D.X →ₗ[ℤ] D'.X :=
  weightPull (D := D') (D' := D) (exists_normFactor T.quotient).choose

private theorem back_pair (x : D.X) (y : D.Y) :
    D'.datum.toLinearMap (T.back x) (T.π y) =
      D.datum.toLinearMap x (diagramNorm (D := D) T.θ T.n y) := by
  rw [back, weightPull_pair]
  have h : (exists_normFactor T.quotient).choose (T.π y) = normMap T.θ T.n y :=
    LinearMap.congr_fun (exists_normFactor T.quotient).choose_spec y
  rw [h, normMap_apply]

theorem back_pull (x : D'.X) : T.back (T.pull x) = T.n • x := by
  apply D'.datum.toPerfPair.injective
  ext y
  obtain ⟨z, rfl⟩ := T.quotient.onto y
  change D'.datum.toLinearMap (T.back (T.pull x)) (T.π z) =
    D'.datum.toLinearMap (T.n • x) (T.π z)
  rw [back_pair, pull, weightPull_pair]
  change D'.datum.toLinearMap x (T.π _) = _
  rw [pi_diagramNorm T.quotient, map_nsmul, map_nsmul, LinearMap.smul_apply]

/-- Partial sum of the contragredient orbit, evaluated by the forward twist. -/
def weightSum (d : ℕ) (x : D.X) : D.X :=
  ∑ l ∈ Finset.range d, (T.θ.weightEquiv.symm ^ l) x

private theorem iterate_pair (l : ℕ) (x : D.X) (y : D.Y) :
    D.datum.toLinearMap ((T.θ.weightEquiv.symm ^ l) x) y =
      D.datum.toLinearMap x ((diagramTwist (D := D) T.θ ^ l) y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ', LinearEquiv.mul_apply, pow_succ, LinearEquiv.mul_apply, ← ih]
    have h := T.θ.toLinearMap_weightEquiv
      (T.θ.weightEquiv.symm ((T.θ.weightEquiv.symm ^ l) x)) (T.θ.coweightEquiv.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm

theorem weightSum_pair (d : ℕ) (x : D.X) (y : D.Y) :
    D.datum.toLinearMap (T.weightSum d x) y =
      D.datum.toLinearMap x (diagramNorm (D := D) T.θ d y) := by
  simp only [weightSum, diagramNorm, map_sum, LinearMap.sum_apply, iterate_pair]

theorem pull_back (x : D.X) : T.pull (T.back x) = T.weightSum T.n x := by
  apply D.datum.toPerfPair.injective
  ext y
  change D.datum.toLinearMap (T.pull (T.back x)) y = D.datum.toLinearMap (T.weightSum T.n x) y
  rw [pull, weightPull_pair, weightSum_pair]
  exact T.back_pair x y

end DiagramTorusMaps

namespace InvariantCut.Diagram

section Matrix
variable {I J : Type} [Fintype I] [Fintype J] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (b : Basis I ℤ X) (c : Basis J ℤ Y) (f : Y →ₗ[ℤ] X)

/-- A row records the pullback of a basis character of the target. -/
def rows (j : J) : I → ℤ := b.repr (f (c j))

omit [Fintype I] in
theorem rows_apply (y : Y) : pullChar (rows b c f) (c.repr y) = b.repr (f y) := by
  funext i
  have he := congrArg ((b.coord i).comp f) (c.sum_repr y)
  simpa only [pullChar, rows, LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul,
    Basis.coord_apply, mul_comm] using he

omit [Fintype J] in
theorem rows_lifts (r : X →ₗ[ℤ] Y) {n : ℕ} (hn : 0 < n) (h : ∀ y, r (f y) = n • y) (j : J) :
    ∃ v : I → ℤ, (∑ i, rows b c f j i * v i) ≠ 0 ∧
      ∀ k, k ≠ j → (∑ i, rows b c f k i * v i) = 0 := by
  let v := fun i => rows c b r i j
  have he (k : J) : ∑ i, rows b c f k i * v i = (n : ℤ) * c.repr (c k) j := by
    have hh := congrFun (rows_apply c b r (f (c k))) j
    rw [h, map_nsmul] at hh
    simpa only [pullChar, v, rows, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
      mul_comm] using hh
  refine ⟨v, ?_, fun k hk => ?_⟩
  · simp [he, hn.ne']
  · simp [he, Ne.symm hk]

end Matrix

variable {D D' E A B : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
  {Γ Γ' : Type*} [Group Γ] [Group Γ'] {σ : Γ →* D.datum.Aut} {σ' : Γ' →* D'.datum.Aut}
  {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  (e : V ≃ₗ[ℝ] RealCocharacters D) (e' : V' ≃ₗ[ℝ] RealCocharacters D')
  {M : Set D.I} {M' : Set D'.I} (h : InvariantCut σ M) (h' : InvariantCut σ' M')
  {g : Γ} (hg : σ g = T.θ)
  (hk : ∀ x, image e' σ' M' x = 0 ↔ image e σ M (T.pull x) = 0)

include hg in
theorem image_sum (M : Set D.I) (d : ℕ) (x : D.X) :
    image e σ M (T.weightSum d x) = d • image e σ M x := by
  have hf (z : D.X) : image e σ M (T.θ.weightEquiv z) = image e σ M z := by
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro v
    rw [inner_image, inner_image, ← hg]
    exact v.val.property.2 g (ratMap D.X z)
  have hi (l : ℕ) : image e σ M ((T.θ.weightEquiv.symm ^ l) x) = image e σ M x := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ← hf (T.θ.weightEquiv.symm _),
        LinearEquiv.apply_symm_apply, ih]
  unfold DiagramTorusMaps.weightSum image
  rw [map_sum]
  calc
    _ = ∑ _l ∈ Finset.range d, image e σ M x := Finset.sum_congr rfl fun l _ => hi l
    _ = _ := by rw [Finset.sum_const, Finset.card_range]

/-- The induced map on the two image lattices. -/
def pull : lattice e' σ' M' →ₗ[ℤ] lattice e σ M :=
  (restrict e' σ' M').rangeRestrict.liftOfSurjective (restrict e' σ' M').surjective_rangeRestrict
    ⟨(restrict e σ M).rangeRestrict ∘ₗ T.pull, fun x hx => (hk x).mp hx⟩

theorem pull_image (x : D'.X) :
    pull T e e' hk (image e' σ' M' x) = image e σ M (T.pull x) :=
  LinearMap.equivOfSurjective_apply (g := (restrict e σ M).rangeRestrict ∘ₗ T.pull)
    (restrict e' σ' M').surjective_rangeRestrict (fun z hz => (hk z).mp hz) (m := x)

include hg hk in
private theorem back_zero (x : D.X) (hx : image e σ M x = 0) :
    image e' σ' M' (T.back x) = 0 := by
  rw [hk, T.pull_back, image_sum T e hg, hx, smul_zero]

private def back : lattice e σ M →ₗ[ℤ] lattice e' σ' M' :=
  (restrict e σ M).rangeRestrict.liftOfSurjective (restrict e σ M).surjective_rangeRestrict
    ⟨(restrict e' σ' M').rangeRestrict ∘ₗ T.back, fun x hx => back_zero T e e' hg hk x hx⟩

private theorem back_pull (y : lattice e' σ' M') :
    back T e e' hg hk (pull T e e' hk y) = T.n • y := by
  obtain ⟨x, rfl⟩ := (restrict e' σ' M').surjective_rangeRestrict y
  rw [show (restrict e' σ' M').rangeRestrict x = image e' σ' M' x from rfl, pull_image]
  trans image e' σ' M' (T.back (T.pull x))
  · exact LinearMap.equivOfSurjective_apply
      (g := (restrict e' σ' M').rangeRestrict ∘ₗ T.back)
      (restrict e σ M).surjective_rangeRestrict
      (fun z hz => back_zero T e e' hg hk z hz) (m := T.pull x)
  · unfold image
    rw [T.back_pull, map_nsmul]

variable {I J : Type} [Fintype I] [Fintype J] (b : Basis I ℤ (lattice e σ M))
  (c : Basis J ℤ (lattice e' σ' M'))

abbrev matrix := rows b c (pull T e e' hk)

include hg in
omit [Fintype J] in
theorem matrix_lifts (j : J) :
    ∃ v : I → ℤ, (∑ i, matrix T e e' hk b c j i * v i) ≠ 0 ∧
      ∀ k, k ≠ j → (∑ i, matrix T e e' hk b c k i * v i) = 0 :=
  rows_lifts b c _ (back T e e' hg hk) T.quotient.positive (back_pull T e e' hg hk) j

variable {T} {H G : BasedDatum.{0,0,0}} {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (period : ∀ i, Function.minimalPeriod T.θ.indexEquiv (P.ambient i) = P.d i)

theorem pull_root (i : A.I) :
    T.pull (D'.datum.root (C.firstIndex i)) =
      ((P.row i).secondRootFactor * (P.row i).normFactor) •
        T.weightSum (P.d i) (D.datum.root (P.ambient i)) := by
  apply D.datum.toPerfPair.injective
  ext y
  change D.datum.toLinearMap (T.pull _) y = D.datum.toLinearMap (_ • T.weightSum _ _) y
  rw [DiagramTorusMaps.pull, DiagramTorusMaps.weightPull_pair, map_nsmul,
    LinearMap.smul_apply, T.weightSum_pair, diagramNorm, map_sum]
  exact C.first i y

include hg period in
omit [Fintype I] in
theorem matrix_root (i : A.I) :
    pullChar (matrix T e e' hk b c) (rootLabel e' c (C.firstIndex i)) =
      ((P.row i).secondRootFactor * (P.row i).normFactor) •
        restrictedNorm (σ g).indexEquiv (rootLabel e b) (P.ambient i) := by
  rw [restrictedNorm_eq _ _ (rootLabel_action e b g), hg, period]
  rw [matrix, rootLabel, rows_apply, pull_image, pull_root C]
  have hs (n d : ℕ) (x : D.X) :
      image e σ M (n • T.weightSum d x) = n • d • image e σ M x :=
    (map_nsmul (restrict e σ M).rangeRestrict n _).trans
      (congrArg (n • ·) (image_sum T e hg M d x))
  rw [hs]
  funext k
  change b.coord k (_ • _ • image e σ M _) = _
  rw [map_nsmul, map_nsmul]
  rfl

variable (hr : IsRootSet (relativeRoots e σ Set.univ))
  (hr' : IsRootSet (relativeRoots e' σ' Set.univ))

attribute [-instance] Fintype.decidablePiFintype

include hg C period in
omit [Fintype I] in
theorem matrix_norms (α : J → ℤ) (ha : α ∈ (h'.rootCoordinates e' c hr').characters) :
    ∃ i, pullChar (matrix T e e' hk b c) α = restrictedNorm (σ g).indexEquiv (rootLabel e b) i ∨
      pullChar (matrix T e e' hk b c) α = 2 • restrictedNorm (σ g).indexEquiv (rootLabel e b) i := by
  let := Fintype.ofFinite D'.I
  rw [h'.characters_eq e' c hr', Finset.mem_erase, Finset.mem_image] at ha
  obtain ⟨-, k, _, rfl⟩ := ha
  obtain ⟨i, rfl⟩ := C.firstIndex.surjective k
  refine ⟨P.ambient i, ?_⟩
  rw [matrix_root e e' hg hk b c C period]
  cases P.row i <;> simp [DiagramRootCase.secondRootFactor, DiagramRootCase.normFactor]

/-- Character data on the two cuts, with the norm matrix induced by the torus quotient. -/
def restricted (hs : SmallRootCoordinates (h.rootCoordinates e b hr).characters) :
    RestrictedCharacters (h.rootCoordinates e b hr).characters
      (h'.rootCoordinates e' c hr').characters (matrix T e e' hk b c) :=
  h.restrictedCharacters e b hr g hs (Finset.notMem_erase _ _)
    (matrix_lifts T e e' hg hk b c) (matrix_norms e e' h' hg hk b c C period hr')

theorem restricted_card (hs : SmallRootCoordinates (h.rootCoordinates e b hr).characters) :
    Fintype.card (restricted e e' h h' hg hk b c C period hr hr' hs).B = Nat.card D.I := by
  let := Fintype.ofFinite D.I
  exact Nat.card_eq_fintype_card.symm

end InvariantCut.Diagram
end Langlands.Endoscopy.Weighted
