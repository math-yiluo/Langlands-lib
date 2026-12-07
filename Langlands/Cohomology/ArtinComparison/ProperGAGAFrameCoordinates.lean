import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.PointManifold.Analytic.PointIdentityTheorem
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Coordinates in holomorphic frames -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Matrix
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open scoped Kronecker

namespace Langlands.Cohomology.ArtinComparison

/-- On a smooth complex scheme, a regular function on an open is determined by its values at
the complex points of that open. -/
theorem complexAnalytification_injective (R : Over (Spec (.of ℂ))) [Smooth R.hom]
    (U : R.left.Opens) : Function.Injective (complexAnalytification R U) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : IsReduced R.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ R.left R.hom
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  have hdense := hasDenseRationalPoints_of_smooth_of_isSepClosed ℂ R
  obtain ⟨z, hz, hzS⟩ := dense_iff_inter_open.mp hdense _ (R.left.basicOpen a).isOpen
    ((Opens.ne_bot_iff_nonempty _).mp hne)
  obtain ⟨_, ⟨p, rfl⟩, w, rfl⟩ := hzS
  have hw : w = IsLocalRing.closedPoint ℂ :=
    PrimeSpectrum.ext ((@Ideal.eq_bot_of_prime ℂ _ (PrimeSpectrum.asIdeal (w : PrimeSpectrum ℂ))
      (PrimeSpectrum.isPrime (w : PrimeSpectrum ℂ))).trans (Ideal.eq_bot_of_prime _).symm)
  subst hw
  have hval := (mem_basicOpen_iff_localValue_ne_zero a p).mp hz
  have hU : rationalPointEquiv ℂ R p ∈ complexZariskiOpen R U := by
    change ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ R p)).left
      (IsLocalRing.closedPoint ℂ) ∈ U
    rw [Equiv.symm_apply_apply]
    exact R.left.basicOpen_le a hz
  have h0 := congrArg (fun f => f.1 ⟨_, hU⟩) ha
  change complexLocalValue R U a (rationalPointEquiv ℂ R p) = 0 at h0
  unfold complexLocalValue at h0
  rw [Equiv.symm_apply_apply] at h0
  exact hval h0

theorem complexAnalytification_restrict_of_le (R : Over (Spec (.of ℂ))) {U V : R.left.Opens}
    (h : V ≤ U) (i : complexZariskiOpen R V ⟶ complexZariskiOpen R U) (a : Γ(R.left, U)) :
    complexHolomorphicRestrict i (complexAnalytification R U a) =
      complexAnalytification R V (R.left.presheaf.map (homOfLE h).op a) :=
  Subtype.ext (funext fun y => (complexLocalValue_res h a y.2).symm)

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable (s : complexHolomorphicSheaf R ⟶ A)

theorem analyticAlgebra_scalar_restrict {W W' : Opens (complexPoints R)} (i : W' ⟶ W)
    (c : complexHolomorphicSections R W) :
    A.presheaf.map i.op (s.hom.app (op W) c) =
      s.hom.app (op W') (complexHolomorphicRestrict i c) :=
  (NatTrans.naturality_apply s.hom i.op c).symm

theorem analyticSectionLinearCombination_restrict {V W W' : Opens (complexPoints R)}
    (i : W ⟶ V) (i' : W' ⟶ W) {d : ℕ} (e : Fin d → A.presheaf.obj (op V))
    (c : Fin d → complexHolomorphicSections R W) :
    A.presheaf.map i'.op (analyticSectionLinearCombination s i e c) =
      analyticSectionLinearCombination s (i' ≫ i) e
        (fun k => complexHolomorphicRestrict i' (c k)) := by
  simp only [analyticSectionLinearCombination, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [analyticAlgebra_scalar_restrict]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp]
  rfl

/-- The structure map of an analytic algebra on sections over an open set. -/
def analyticScalar (W : Opens (complexPoints R)) :
    complexHolomorphicSections R W →+* A.presheaf.obj (op W) :=
  (s.hom.app (op W)).hom

theorem analyticScalar_apply (W : Opens (complexPoints R)) (c : complexHolomorphicSections R W) :
    analyticScalar s W c = s.hom.app (op W) c :=
  rfl

theorem analyticScalar_restrict {W W' : Opens (complexPoints R)} (i : W' ⟶ W)
    (c : complexHolomorphicSections R W) :
    A.presheaf.map i.op (analyticScalar s W c) =
      analyticScalar s W' (complexHolomorphicRestrict i c) :=
  analyticAlgebra_scalar_restrict s i c

theorem analyticSectionLinearCombination_eq {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) (c : Fin d → complexHolomorphicSections R W) :
    analyticSectionLinearCombination s i e c =
      ∑ k, analyticScalar s W (c k) * A.presheaf.map i.op (e k) :=
  rfl

theorem analyticSectionLinearCombination_add {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) (c c' : Fin d → complexHolomorphicSections R W) :
    analyticSectionLinearCombination s i e (c + c') =
      analyticSectionLinearCombination s i e c + analyticSectionLinearCombination s i e c' := by
  simp only [analyticSectionLinearCombination_eq, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

theorem analyticSectionLinearCombination_smul {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) (f : complexHolomorphicSections R W)
    (c : Fin d → complexHolomorphicSections R W) :
    analyticSectionLinearCombination s i e (fun k => f * c k) =
      analyticScalar s W f * analyticSectionLinearCombination s i e c := by
  simp only [analyticSectionLinearCombination_eq, map_mul, Finset.mul_sum, mul_assoc]

theorem analyticSectionLinearCombination_single {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) (k : Fin d) :
    analyticSectionLinearCombination s i e (Pi.single k 1) = A.presheaf.map i.op (e k) := by
  rw [analyticSectionLinearCombination_eq, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

theorem analyticSectionLinearCombination_sum {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) {κ : Type} (t : Finset κ)
    (c : κ → Fin d → complexHolomorphicSections R W) :
    analyticSectionLinearCombination s i e (∑ m ∈ t, c m) =
      ∑ m ∈ t, analyticSectionLinearCombination s i e (c m) := by
  simp only [analyticSectionLinearCombination_eq, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem IsAnalyticAlgebraFrame.ext {V W : Opens (complexPoints R)} {d : ℕ}
    {e : Fin d → A.presheaf.obj (op V)} (he : IsAnalyticAlgebraFrame s e) (i : W ⟶ V)
    {c c' : Fin d → complexHolomorphicSections R W}
    (h : analyticSectionLinearCombination s i e c = analyticSectionLinearCombination s i e c') :
    c = c' :=
  (he W i).1 h

/-- A combination of combinations of a frame is a combination of the frame. -/
theorem analyticSectionLinearCombination_comp {V V' W : Opens (complexPoints R)} (i : W ⟶ V)
    (i' : W ⟶ V') {d d' : ℕ} (e : Fin d → A.presheaf.obj (op V))
    (e' : Fin d' → A.presheaf.obj (op V')) (g : Fin d → Fin d' → complexHolomorphicSections R W)
    (he' : ∀ m, A.presheaf.map i'.op (e' m) = analyticSectionLinearCombination s i e (g · m))
    (x : Fin d' → complexHolomorphicSections R W) :
    analyticSectionLinearCombination s i' e' x =
      analyticSectionLinearCombination s i e (fun l => ∑ m, x m * g l m) := by
  have hx : (fun l => ∑ m, x m * g l m) = ∑ m, fun l => x m * g l m := by
    ext l; simp [Finset.sum_apply]
  rw [hx, analyticSectionLinearCombination_sum]
  simp only [analyticSectionLinearCombination_smul]
  rw [analyticSectionLinearCombination_eq]
  exact Finset.sum_congr rfl fun m _ => by rw [he']

/-- Products of combinations of a frame, given the products of the frame. -/
theorem analyticSectionLinearCombination_mul {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V))
    (cW : Fin d → Fin d → Fin d → complexHolomorphicSections R W)
    (he : ∀ l m, A.presheaf.map i.op (e l) * A.presheaf.map i.op (e m) =
      analyticSectionLinearCombination s i e (cW l m))
    (x y : Fin d → complexHolomorphicSections R W) :
    analyticSectionLinearCombination s i e x * analyticSectionLinearCombination s i e y =
      analyticSectionLinearCombination s i e (fun n => ∑ l, ∑ m, x l * y m * cW l m n) := by
  have hfun : (fun n => ∑ l, ∑ m, x l * y m * cW l m n) =
      ∑ l, ∑ m, fun n => (x l * y m) * cW l m n := by
    ext n; simp [Finset.sum_apply]
  rw [hfun, analyticSectionLinearCombination_sum]
  simp only [analyticSectionLinearCombination_sum, analyticSectionLinearCombination_smul, ← he]
  simp only [analyticSectionLinearCombination_eq, Finset.sum_mul_sum, map_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

namespace AlgebraicFrameAtlas

variable {s} (F : AlgebraicFrameAtlas s)

/-- The relation `frame_eq` of an algebraic frame atlas, restricted to the complex points of an
open `T` contained in `opens a ⊓ opens b`. -/
theorem frame_eq_of_le (a b : F.ι) {T : R.left.Opens} (hT : T ≤ F.opens a ⊓ F.opens b)
    (k : Fin (F.rank b)) :
    A.presheaf.map (homOfLE (complexZariskiOpen_mono R (hT.trans inf_le_right))).op
        (F.frame b k) =
      analyticSectionLinearCombination s
        (homOfLE (complexZariskiOpen_mono R (hT.trans inf_le_left))) (F.frame a)
        (fun l => complexAnalytification R T
          (R.left.presheaf.map (homOfLE hT).op (F.transition a b l k))) := by
  have h := congrArg (A.presheaf.map (homOfLE (complexZariskiOpen_mono R hT)).op)
    (F.frame_eq a b k)
  rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp,
    analyticSectionLinearCombination_restrict] at h
  simp only [complexAnalytification_restrict_of_le R hT] at h
  exact h

/-- On a smooth scheme, the transition matrices of an algebraic frame atlas form a cocycle. -/
theorem isRegularMatrixCocycle [Smooth R.hom] :
    IsRegularMatrixCocycle F.opens F.transition := by
  refine ⟨fun a => ?_, fun a b c => ?_⟩
  · ext l k
    apply complexAnalytification_injective R
    have h := F.frame_eq a a k
    rw [← analyticSectionLinearCombination_single s] at h
    have h' := congrFun ((F.isFrame a).ext s _ h) l
    rw [← h', Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp
  · ext l k
    apply complexAnalytification_injective R
    have hab : F.opens a ⊓ F.opens b ⊓ F.opens c ≤ F.opens a ⊓ F.opens b := inf_le_left
    have hbc : F.opens a ⊓ F.opens b ⊓ F.opens c ≤ F.opens b ⊓ F.opens c :=
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hac : F.opens a ⊓ F.opens b ⊓ F.opens c ≤ F.opens a ⊓ F.opens c :=
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have e1 := F.frame_eq_of_le b c hbc k
    have e3 := F.frame_eq_of_le a c hac k
    rw [analyticSectionLinearCombination_comp s _ _ (F.frame a) (F.frame b) _
      (fun m => F.frame_eq_of_le a b hab m)] at e1
    have h' := congrFun ((F.isFrame a).ext s _ (e1.symm.trans e3)) l
    simp only [regularMatrixRestrict, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
    refine Eq.trans ?_ h'
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- The holomorphic structure constants of the multiplication in the frame on `opens a`. -/
def mulHol (a : F.ι) (l m : Fin (F.rank a)) :
    Fin (F.rank a) → complexHolomorphicSections R (complexZariskiOpen R (F.opens a)) :=
  ((F.isFrame a _ (𝟙 _)).2 (F.frame a l * F.frame a m)).choose

theorem mulHol_spec (a : F.ι) (l m : Fin (F.rank a)) :
    analyticSectionLinearCombination s (𝟙 _) (F.frame a) (F.mulHol a l m) =
      F.frame a l * F.frame a m :=
  ((F.isFrame a _ (𝟙 _)).2 (F.frame a l * F.frame a m)).choose_spec

/-- The holomorphic coordinates of the unit in the frame on `opens a`. -/
def unitHol (a : F.ι) :
    Fin (F.rank a) → complexHolomorphicSections R (complexZariskiOpen R (F.opens a)) :=
  ((F.isFrame a _ (𝟙 _)).2 1).choose

theorem unitHol_spec (a : F.ι) :
    analyticSectionLinearCombination s (𝟙 _) (F.frame a) (F.unitHol a) = 1 :=
  ((F.isFrame a _ (𝟙 _)).2 1).choose_spec

/-- Restriction of a combination of the frame on `opens a` with respect to the identity. -/
theorem restrict_combination_id (a : F.ι) {W : Opens (complexPoints R)}
    (i : W ⟶ complexZariskiOpen R (F.opens a))
    (c : Fin (F.rank a) → complexHolomorphicSections R (complexZariskiOpen R (F.opens a))) :
    A.presheaf.map i.op (analyticSectionLinearCombination s (𝟙 _) (F.frame a) c) =
      analyticSectionLinearCombination s i (F.frame a) (fun k => complexHolomorphicRestrict i (c k)) := by
  rw [analyticSectionLinearCombination_restrict, Category.comp_id]

theorem mulHol_transform (a b : F.ι) (l m n : Fin (F.rank a)) :
    complexHolomorphicRestrict
        (homOfLE (complexZariskiOpen_mono R (inf_le_left : F.opens a ⊓ F.opens b ≤ F.opens a)))
        (F.mulHol a l m n) =
      ∑ p, (∑ i, ∑ j,
        complexAnalytification R _ (R.left.presheaf.map
          (homOfLE (inf_comm (F.opens a) (F.opens b)).le).op (F.transition b a i l)) *
        complexAnalytification R _ (R.left.presheaf.map
          (homOfLE (inf_comm (F.opens a) (F.opens b)).le).op (F.transition b a j m)) *
        complexHolomorphicRestrict
          (homOfLE (complexZariskiOpen_mono R (inf_le_right : F.opens a ⊓ F.opens b ≤ F.opens b)))
          (F.mulHol b i j p)) *
        complexAnalytification R _ (F.transition a b n p) := by
  have hba := fun l => F.frame_eq_of_le b a (inf_comm (F.opens a) (F.opens b)).le l
  have hprod : ∀ i j,
      A.presheaf.map (homOfLE (complexZariskiOpen_mono R
          (inf_le_right : F.opens a ⊓ F.opens b ≤ F.opens b))).op (F.frame b i) *
        A.presheaf.map (homOfLE (complexZariskiOpen_mono R
          (inf_le_right : F.opens a ⊓ F.opens b ≤ F.opens b))).op (F.frame b j) =
      analyticSectionLinearCombination s
        (homOfLE (complexZariskiOpen_mono R (inf_le_right : F.opens a ⊓ F.opens b ≤ F.opens b)))
        (F.frame b) (fun p => complexHolomorphicRestrict (homOfLE (complexZariskiOpen_mono R
          (inf_le_right : F.opens a ⊓ F.opens b ≤ F.opens b))) (F.mulHol b i j p)) := by
    intro i j
    rw [← map_mul, ← F.mulHol_spec b i j, restrict_combination_id]
  have key := congrArg (A.presheaf.map (homOfLE (complexZariskiOpen_mono R
    (inf_le_left : F.opens a ⊓ F.opens b ≤ F.opens a))).op) (F.mulHol_spec a l m)
  rw [restrict_combination_id, map_mul, hba l, hba m,
    analyticSectionLinearCombination_mul s _ _ _ hprod,
    analyticSectionLinearCombination_comp s _ _ (F.frame a) (F.frame b) _
      (fun k => F.frame_eq a b k)] at key
  exact congrFun ((F.isFrame a).ext s _ key) n

theorem unitHol_transform (a b : F.ι) (n : Fin (F.rank a)) :
    complexHolomorphicRestrict
        (homOfLE (complexZariskiOpen_mono R (inf_le_left : F.opens a ⊓ F.opens b ≤ F.opens a)))
        (F.unitHol a n) =
      ∑ p, complexHolomorphicRestrict
          (homOfLE (complexZariskiOpen_mono R (inf_le_right : F.opens a ⊓ F.opens b ≤ F.opens b)))
          (F.unitHol b p) *
        complexAnalytification R _ (F.transition a b n p) := by
  have key : A.presheaf.map (homOfLE (complexZariskiOpen_mono R
      (inf_le_left : F.opens a ⊓ F.opens b ≤ F.opens a))).op
        (analyticSectionLinearCombination s (𝟙 _) (F.frame a) (F.unitHol a)) =
      A.presheaf.map (homOfLE (complexZariskiOpen_mono R
      (inf_le_right : F.opens a ⊓ F.opens b ≤ F.opens b))).op
        (analyticSectionLinearCombination s (𝟙 _) (F.frame b) (F.unitHol b)) := by
    rw [F.unitHol_spec, F.unitHol_spec, map_one, map_one]
  rw [restrict_combination_id, restrict_combination_id,
    analyticSectionLinearCombination_comp s _ _ (F.frame a) (F.frame b) _
      (fun k => F.frame_eq a b k)] at key
  exact congrFun ((F.isFrame a).ext s _ key) n

end AlgebraicFrameAtlas

section Cocycles

variable {X : Scheme}

theorem regularMatrixRestrict_apply {U V : X.Opens} (h : V ≤ U) {m n : Type}
    (M : Matrix m n Γ(X, U)) (i : m) (j : n) :
    regularMatrixRestrict h M i j = X.presheaf.map (homOfLE h).op (M i j) :=
  rfl

theorem regularMatrixRestrict_restrict {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) {m n : Type}
    (M : Matrix m n Γ(X, U)) :
    regularMatrixRestrict h' (regularMatrixRestrict h M) = regularMatrixRestrict (h'.trans h) M := by
  ext i j
  simp only [regularMatrixRestrict_apply]
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

theorem regularMatrixRestrict_mul {U V : X.Opens} (h : V ≤ U) {l m n : Type} [Fintype m]
    (M : Matrix l m Γ(X, U)) (N : Matrix m n Γ(X, U)) :
    regularMatrixRestrict h (M * N) = regularMatrixRestrict h M * regularMatrixRestrict h N := by
  ext i j
  simp [regularMatrixRestrict_apply, Matrix.mul_apply, map_sum, map_mul]

theorem regularMatrixRestrict_one {U V : X.Opens} (h : V ≤ U) {m : Type} [DecidableEq m] :
    regularMatrixRestrict h (1 : Matrix m m Γ(X, U)) = 1 := by
  ext i j
  simp only [regularMatrixRestrict_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem regularMatrixRestrict_transpose {U V : X.Opens} (h : V ≤ U) {m n : Type}
    (M : Matrix m n Γ(X, U)) :
    regularMatrixRestrict h Mᵀ = (regularMatrixRestrict h M)ᵀ :=
  rfl

theorem regularMatrixRestrict_kronecker {U V : X.Opens} (h : V ≤ U) {m n m' n' : Type}
    (M : Matrix m n Γ(X, U)) (N : Matrix m' n' Γ(X, U)) :
    regularMatrixRestrict h (M ⊗ₖ N) = regularMatrixRestrict h M ⊗ₖ regularMatrixRestrict h N := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp [regularMatrixRestrict_apply, map_mul]

variable {ι : Type} {U : ι → X.Opens}

/-- The dual of a cocycle of matrices: the transposes of the matrices in the opposite
direction. -/
def dualCocycle (U : ι → X.Opens) {κ : ι → Type}
    (g : ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b)) :
    ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b) :=
  fun a b => (regularMatrixRestrict (inf_comm (U a) (U b)).le (g b a))ᵀ

theorem IsRegularMatrixCocycle.dual {κ : ι → Type} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] {g : ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b)}
    (hg : IsRegularMatrixCocycle U g) : IsRegularMatrixCocycle U (dualCocycle U g) := by
  refine ⟨fun a => ?_, fun a b c => ?_⟩
  · simp only [dualCocycle, hg.1 a, regularMatrixRestrict_one, Matrix.transpose_one]
  · have hT : U a ⊓ U b ⊓ U c ≤ U c ⊓ U b ⊓ U a :=
      le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_right))
        (inf_le_left.trans inf_le_left)
    have h := congrArg (regularMatrixRestrict hT) (hg.2 c b a)
    simp only [regularMatrixRestrict_mul, regularMatrixRestrict_restrict] at h
    simp only [dualCocycle, regularMatrixRestrict_transpose, regularMatrixRestrict_restrict]
    rw [← Matrix.transpose_mul]
    exact congrArg Matrix.transpose h

theorem IsRegularMatrixCocycle.kronecker {κ κ' : ι → Type} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] [∀ a, Fintype (κ' a)] [∀ a, DecidableEq (κ' a)]
    {g : ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b)}
    {h : ∀ a b, Matrix (κ' a) (κ' b) Γ(X, U a ⊓ U b)}
    (hg : IsRegularMatrixCocycle U g) (hh : IsRegularMatrixCocycle U h) :
    IsRegularMatrixCocycle U (fun a b => g a b ⊗ₖ h a b) := by
  refine ⟨fun a => ?_, fun a b c => ?_⟩
  · simp only [hg.1 a, hh.1 a, Matrix.one_kronecker_one]
  · simp only [regularMatrixRestrict_kronecker]
    rw [← Matrix.mul_kronecker_mul, hg.2, hh.2]

end Cocycles

namespace AlgebraicFrameAtlas

variable {s} (F : AlgebraicFrameAtlas s)

/-- The cocycle by which the structure constants of the multiplication transform: the
Kronecker product of two copies of the dual of the transition cocycle with the transition
cocycle. -/
def mulCocycle (a b : F.ι) :
    Matrix ((Fin (F.rank a) × Fin (F.rank a)) × Fin (F.rank a))
      ((Fin (F.rank b) × Fin (F.rank b)) × Fin (F.rank b)) Γ(R.left, F.opens a ⊓ F.opens b) :=
  (dualCocycle F.opens F.transition a b ⊗ₖ dualCocycle F.opens F.transition a b) ⊗ₖ
    F.transition a b

theorem isHolomorphicCocycleSection_mulHol :
    IsHolomorphicCocycleSection R F.opens F.mulCocycle
      (fun a k => F.mulHol a k.1.1 k.1.2 k.2) := by
  intro a b
  funext ⟨⟨l, m⟩, n⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply, mulCocycle,
    Matrix.kroneckerMap_apply, dualCocycle, Matrix.transpose_apply, regularMatrixRestrict_apply,
    map_mul]
  rw [mulHol_transform]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring

theorem isHolomorphicCocycleSection_unitHol :
    IsHolomorphicCocycleSection R F.opens F.transition F.unitHol := by
  intro a b
  funext n
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [unitHol_transform]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- The restriction of an algebraic frame atlas to a subfamily of opens that still covers. -/
def restrict {ι' : Type} (f : ι' → F.ι) (hf : ⨆ a, F.opens (f a) = ⊤) :
    AlgebraicFrameAtlas s where
  ι := ι'
  opens a := F.opens (f a)
  isAffineOpen a := F.isAffineOpen (f a)
  iSup_opens := hf
  rank a := F.rank (f a)
  frame a := F.frame (f a)
  isFrame a := F.isFrame (f a)
  transition a b := F.transition (f a) (f b)
  frame_eq a b k := F.frame_eq (f a) (f b) k

theorem exists_finite_subcover [IsProper R.hom] :
    ∃ t : Finset F.ι, ⨆ a : t, F.opens a.1 = ⊤ := by
  have : CompactSpace R.left := QuasiCompact.compactSpace_of_compactSpace R.hom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a => (F.opens a : Set R.left))
    (fun a => (F.opens a).isOpen) (by
      intro x _
      have hx : x ∈ (⊤ : R.left.Opens) := trivial
      rw [← F.iSup_opens, Opens.mem_iSup] at hx
      exact Set.mem_iUnion.mpr hx)
  refine ⟨t, eq_top_iff.mpr fun x _ => ?_⟩
  obtain ⟨a, hat, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨⟨a, hat⟩, hx⟩

end AlgebraicFrameAtlas

/-- An algebraic frame atlas with finitely many opens in which the multiplication and the unit
of the algebra have regular coordinates. -/
structure AlgebraicAlgebraAtlas (s : complexHolomorphicSheaf R ⟶ A) extends
    AlgebraicFrameAtlas s where
  finite : Finite ι
  /-- The regular structure constants of the multiplication. -/
  mulCoeff : ∀ a, Fin (rank a) → Fin (rank a) → Fin (rank a) → Γ(R.left, opens a)
  mul_eq : ∀ a l m, frame a l * frame a m = analyticSectionLinearCombination s (𝟙 _) (frame a)
    (fun n => complexAnalytification R (opens a) (mulCoeff a l m n))
  /-- The regular coordinates of the unit. -/
  unitCoeff : ∀ a, Fin (rank a) → Γ(R.left, opens a)
  one_eq : ∀ a, (1 : A.presheaf.obj (op (complexZariskiOpen R (opens a)))) =
    analyticSectionLinearCombination s (𝟙 _) (frame a)
      (fun n => complexAnalytification R (opens a) (unitCoeff a n))

/-- Given the comparison of global sections in proper GAGA, an algebraic frame atlas of an
analytic algebra on a smooth proper complex scheme yields an algebraic algebra atlas. -/
theorem AlgebraicFrameAtlas.nonempty_algebraicAlgebraAtlas
    (hH0 : ProperAlgebraicCocycleSectionsStatement) [Smooth R.hom] [IsProper R.hom]
    (F : AlgebraicFrameAtlas s) : Nonempty (AlgebraicAlgebraAtlas s) := by
  obtain ⟨t, ht⟩ := F.exists_finite_subcover
  let F' := F.restrict (Subtype.val : t → F.ι) ht
  have hg := F'.isRegularMatrixCocycle
  obtain ⟨c, hc⟩ := hH0 R F'.ι F'.opens F'.iSup_opens
    (fun a => (Fin (F'.rank a) × Fin (F'.rank a)) × Fin (F'.rank a)) F'.mulCocycle
    ((hg.dual.kronecker hg.dual).kronecker hg) _ F'.isHolomorphicCocycleSection_mulHol
  obtain ⟨u, hu⟩ := hH0 R F'.ι F'.opens F'.iSup_opens (fun a => Fin (F'.rank a)) F'.transition
    hg _ F'.isHolomorphicCocycleSection_unitHol
  refine ⟨{ F' with
    finite := Finite.of_fintype t
    mulCoeff := fun a l m n => c a ((l, m), n)
    mul_eq := fun a l m => ?_
    unitCoeff := u
    one_eq := fun a => ?_ }⟩
  · rw [← F'.mulHol_spec a l m]
    exact congrArg _ (funext fun n => (hc a ((l, m), n)).symm)
  · rw [← F'.unitHol_spec a]
    exact congrArg _ (funext fun n => (hu a n).symm)

end Langlands.Cohomology.ArtinComparison
