import Langlands.Cohomology.ArtinComparison.ProperGAGAFrameCoordinates
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! # Algebraic sections of an analytic algebra with an algebraic atlas -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable {s : complexHolomorphicSheaf R ⟶ A}

theorem isAffineHom_diagonal_terminal (R : Over (Spec (.of ℂ))) [IsProper R.hom] :
    IsAffineHom (pullback.diagonal (terminal.from R.left)) := by
  have : IsSeparated (terminal.from R.left) := by
    rw [show terminal.from R.left = R.hom ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  infer_instance

theorem mem_complexZariskiOpen_iff {V : R.left.Opens} {y : complexPoints R} :
    y ∈ complexZariskiOpen R V ↔
      ((rationalPointEquiv ℂ R).symm y).left (IsLocalRing.closedPoint ℂ) ∈ V :=
  Iff.rfl

/-- Elements of a basic open subset of an affine open admit numerators after multiplication by
any sufficiently large power of the defining function. -/
theorem exists_numerators {X : Scheme} {T : X.Opens} (hT : IsAffineOpen T) (g : Γ(X, T)) {r : ℕ}
    (z : Fin r → Γ(X, X.basicOpen g)) :
    ∃ n : ℕ, ∀ N, n ≤ N → ∃ h : Fin r → Γ(X, T), ∀ k,
      z k * X.presheaf.map (homOfLE (X.basicOpen_le g)).op g ^ N =
        X.presheaf.map (homOfLE (X.basicOpen_le g)).op (h k) := by
  have := hT.isLocalization_basicOpen g
  obtain ⟨⟨_, n, rfl⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples (Submonoid.powers g) Finset.univ z
  refine ⟨n, fun N hN => ?_⟩
  choose h0 hh0 using fun k => RingHom.mem_rangeS.mp (hb k (Finset.mem_univ k))
  refine ⟨fun k => g ^ (N - n) * h0 k, fun k => ?_⟩
  change z k * (algebraMap Γ(X, T) Γ(X, X.basicOpen g) g) ^ N =
    algebraMap Γ(X, T) Γ(X, X.basicOpen g) (g ^ (N - n) * h0 k)
  rw [map_mul, hh0 k, Algebra.smul_def, map_pow, map_pow, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hN, mul_comm]

theorem analyticSectionLinearCombination_zero {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) :
    analyticSectionLinearCombination s i e 0 = 0 := by
  simp [analyticSectionLinearCombination_eq]

theorem analyticSectionLinearCombination_neg {V W : Opens (complexPoints R)} (i : W ⟶ V)
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) (c : Fin d → complexHolomorphicSections R W) :
    analyticSectionLinearCombination s i e (-c) = -analyticSectionLinearCombination s i e c := by
  simp [analyticSectionLinearCombination_eq, Finset.sum_neg_distrib]

namespace AlgebraicAlgebraAtlas

variable (G : AlgebraicAlgebraAtlas s)

/-- A section of the analytic algebra over the complex locus of an algebraic open `U` is
algebraic when, for every open of the atlas, its coordinates in the frame on the complex locus
of `U ⊓ opens a` are analytifications of regular functions. -/
def IsAlgebraicSection (U : R.left.Opens) (σ : A.presheaf.obj (op (complexZariskiOpen R U))) :
    Prop :=
  ∀ a, ∃ w : Fin (G.rank a) → Γ(R.left, U ⊓ G.opens a),
    A.presheaf.map (homOfLE (complexZariskiOpen_mono R
        (inf_le_left : U ⊓ G.opens a ≤ U))).op σ =
      analyticSectionLinearCombination s
        (homOfLE (complexZariskiOpen_mono R (inf_le_right : U ⊓ G.opens a ≤ G.opens a)))
        (G.frame a) (fun k => complexAnalytification R _ (w k))

/-- The product of two frame sections, restricted to an open of the complex locus. -/
theorem frame_mul_restrict (a : G.ι) {T : R.left.Opens} (hT : T ≤ G.opens a)
    (l m : Fin (G.rank a)) :
    A.presheaf.map (homOfLE (complexZariskiOpen_mono R hT)).op (G.frame a l) *
        A.presheaf.map (homOfLE (complexZariskiOpen_mono R hT)).op (G.frame a m) =
      analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
        (fun n => complexAnalytification R T
          (R.left.presheaf.map (homOfLE hT).op (G.mulCoeff a l m n))) := by
  rw [← map_mul, G.mul_eq, AlgebraicFrameAtlas.restrict_combination_id]
  simp only [complexAnalytification_restrict_of_le R hT]

theorem one_restrict (a : G.ι) {T : R.left.Opens} (hT : T ≤ G.opens a) :
    (1 : A.presheaf.obj (op (complexZariskiOpen R T))) =
      analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
        (fun n => complexAnalytification R T
          (R.left.presheaf.map (homOfLE hT).op (G.unitCoeff a n))) := by
  rw [← map_one (A.presheaf.map (homOfLE (complexZariskiOpen_mono R hT)).op).hom]
  erw [G.one_eq a]
  rw [AlgebraicFrameAtlas.restrict_combination_id]
  simp only [complexAnalytification_restrict_of_le R hT]

/-- The algebraic sections over the complex locus of an algebraic open form a subring. -/
def algebraicSections (U : R.left.Opens) :
    Subring (A.presheaf.obj (op (complexZariskiOpen R U))) where
  carrier := {σ | G.IsAlgebraicSection U σ}
  zero_mem' a := ⟨0, by
    rw [map_zero]
    exact (analyticSectionLinearCombination_zero (s := s) _ _).symm.trans
      (congrArg _ (funext fun k => (map_zero _).symm))⟩
  one_mem' a := ⟨fun n => R.left.presheaf.map (homOfLE inf_le_right).op (G.unitCoeff a n), by
    rw [map_one]
    exact G.one_restrict a inf_le_right⟩
  add_mem' {σ τ} hσ hτ a := by
    obtain ⟨w, hw⟩ := hσ a
    obtain ⟨w', hw'⟩ := hτ a
    refine ⟨w + w', ?_⟩
    rw [map_add, hw, hw', ← analyticSectionLinearCombination_add]
    congr 1
    ext k
    simp
  neg_mem' {σ} hσ a := by
    obtain ⟨w, hw⟩ := hσ a
    refine ⟨-w, ?_⟩
    rw [map_neg, hw, ← analyticSectionLinearCombination_neg]
    congr 1
    ext k
    simp
  mul_mem' {σ τ} hσ hτ a := by
    obtain ⟨w, hw⟩ := hσ a
    obtain ⟨w', hw'⟩ := hτ a
    refine ⟨fun n => ∑ l, ∑ m, w l * w' m *
      R.left.presheaf.map (homOfLE inf_le_right).op (G.mulCoeff a l m n), ?_⟩
    rw [map_mul, hw, hw', analyticSectionLinearCombination_mul s _ _ _
      (fun l m => G.frame_mul_restrict a inf_le_right l m)]
    congr 1
    ext n
    simp [map_sum, map_mul]

theorem isAlgebraicSection_restrict {U V : R.left.Opens} (h : V ≤ U)
    {σ : A.presheaf.obj (op (complexZariskiOpen R U))} (hσ : G.IsAlgebraicSection U σ) :
    G.IsAlgebraicSection V
      (A.presheaf.map (homOfLE (complexZariskiOpen_mono R h)).op σ) := by
  intro a
  obtain ⟨w, hw⟩ := hσ a
  have hVU : V ⊓ G.opens a ≤ U ⊓ G.opens a := inf_le_inf_right _ h
  refine ⟨fun k => R.left.presheaf.map (homOfLE hVU).op (w k), ?_⟩
  have h' := congrArg (A.presheaf.map (homOfLE (complexZariskiOpen_mono R hVU)).op) hw
  rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp,
    analyticSectionLinearCombination_restrict] at h'
  rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp]
  simp only [complexAnalytification_restrict_of_le R hVU] at h'
  exact h'

/-- The presheaf of algebraic sections on the algebraic opens. -/
def algebraicSectionsPresheaf : R.left.Opensᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (G.algebraicSections U.unop)
  map {U V} i := CommRingCat.ofHom ((A.presheaf.map
    (homOfLE (complexZariskiOpen_mono R i.unop.le)).op).hom.restrict _ _
      (fun _ hσ => G.isAlgebraicSection_restrict i.unop.le hσ))
  map_id U := by
    ext ⟨σ, hσ⟩
    change A.presheaf.map (𝟙 _) σ = σ
    rw [A.presheaf.map_id]
    rfl
  map_comp {U V W} i j := by
    ext ⟨σ, hσ⟩
    change _ = A.presheaf.map _ (A.presheaf.map _ σ)
    rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp]
    rfl

theorem algebraicSectionsPresheaf_map_val {U V : R.left.Opensᵒᵖ} (i : U ⟶ V)
    (σ : G.algebraicSectionsPresheaf.obj U) :
    (G.algebraicSectionsPresheaf.map i σ).1 =
      A.presheaf.map (homOfLE (complexZariskiOpen_mono R i.unop.le)).op σ.1 :=
  rfl

theorem isAlgebraicSection_scalar (U : R.left.Opens) (f : Γ(R.left, U)) :
    G.IsAlgebraicSection U (analyticScalar s _ (complexAnalytification R U f)) := by
  intro a
  refine ⟨fun n => R.left.presheaf.map (homOfLE inf_le_left).op f *
    R.left.presheaf.map (homOfLE inf_le_right).op (G.unitCoeff a n), ?_⟩
  rw [analyticScalar_restrict, complexAnalytification_restrict_of_le R inf_le_left,
    ← mul_one (analyticScalar s _ _), G.one_restrict a inf_le_right,
    ← analyticSectionLinearCombination_smul]
  congr 1
  ext n
  simp [map_mul]

/-- The structure map from regular functions to algebraic sections. -/
def algebraicSectionsScalar : R.left.presheaf ⟶ G.algebraicSectionsPresheaf where
  app U := CommRingCat.ofHom (((analyticScalar s _).comp
    (complexAnalytification R U.unop)).codRestrict _ (fun f => G.isAlgebraicSection_scalar _ f))
  naturality {U V} i := by
    ext f
    apply Subtype.ext
    change analyticScalar s _ (complexAnalytification R V.unop (R.left.presheaf.map i f)) =
      A.presheaf.map _ (analyticScalar s _ (complexAnalytification R U.unop f))
    rw [analyticScalar_restrict, complexAnalytification_restrict_of_le R i.unop.le]
    rfl

theorem algebraicSectionsScalar_app_val (U : R.left.Opensᵒᵖ) (f : Γ(R.left, U.unop)) :
    (G.algebraicSectionsScalar.app U f).1 =
      analyticScalar s _ (complexAnalytification R U.unop f) :=
  rfl

/-! ### Coordinates in a frame of the atlas -/

theorem combination_restrict (a : G.ι) {T T' : R.left.Opens} (hT : T ≤ G.opens a) (h : T' ≤ T)
    (w : Fin (G.rank a) → Γ(R.left, T)) :
    A.presheaf.map (homOfLE (complexZariskiOpen_mono R h)).op
        (analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
          (fun k => complexAnalytification R T (w k))) =
      analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R (h.trans hT)))
        (G.frame a)
        (fun k => complexAnalytification R T' (R.left.presheaf.map (homOfLE h).op (w k))) := by
  rw [analyticSectionLinearCombination_restrict]
  simp only [complexAnalytification_restrict_of_le R h]
  rfl

theorem combination_regular_zero (a : G.ι) {T : R.left.Opens} (hT : T ≤ G.opens a) :
    analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
      (fun k => complexAnalytification R T ((0 : Fin (G.rank a) → Γ(R.left, T)) k)) = 0 := by
  rw [show (fun k => complexAnalytification R T ((0 : Fin (G.rank a) → Γ(R.left, T)) k)) = 0
    from funext fun k => map_zero _]
  exact analyticSectionLinearCombination_zero _ _

theorem combination_regular_mul (a : G.ι) {T : R.left.Opens} (hT : T ≤ G.opens a)
    (g : Γ(R.left, T)) (w : Fin (G.rank a) → Γ(R.left, T)) :
    analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
        (fun k => complexAnalytification R T (g * w k)) =
      analyticScalar s _ (complexAnalytification R T g) *
        analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
          (fun k => complexAnalytification R T (w k)) := by
  simp only [map_mul]
  exact analyticSectionLinearCombination_smul _ _ _ _ _

theorem combination_regular_sub (a : G.ι) {T : R.left.Opens} (hT : T ≤ G.opens a)
    (w w' : Fin (G.rank a) → Γ(R.left, T)) :
    analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
        (fun k => complexAnalytification R T (w k - w' k)) =
      analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
          (fun k => complexAnalytification R T (w k)) -
        analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
          (fun k => complexAnalytification R T (w' k)) := by
  rw [show (fun k => complexAnalytification R T (w k - w' k)) =
      (fun k => complexAnalytification R T (w k)) + -(fun k => complexAnalytification R T (w' k))
    from funext fun k => by simp [sub_eq_add_neg], analyticSectionLinearCombination_add,
    analyticSectionLinearCombination_neg, sub_eq_add_neg]

theorem combination_change_frame (a b : G.ι) {T : R.left.Opens}
    (hT : T ≤ G.opens a ⊓ G.opens b) (h : Fin (G.rank b) → Γ(R.left, T)) :
    analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R (hT.trans inf_le_right)))
        (G.frame b) (fun k => complexAnalytification R T (h k)) =
      analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R (hT.trans inf_le_left)))
        (G.frame a) (fun l => complexAnalytification R T
          (∑ k, h k * R.left.presheaf.map (homOfLE hT).op (G.transition a b l k))) := by
  rw [analyticSectionLinearCombination_comp s _ _ _ _ _
    (fun m => G.toAlgebraicFrameAtlas.frame_eq_of_le a b hT m)]
  simp only [map_sum, map_mul]

/-- A regular combination of a frame of the atlas is an algebraic section. -/
theorem isAlgebraicSection_combination (a : G.ι) {T : R.left.Opens} (hT : T ≤ G.opens a)
    (h : Fin (G.rank a) → Γ(R.left, T)) :
    G.IsAlgebraicSection T (analyticSectionLinearCombination s
      (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
        (fun k => complexAnalytification R T (h k))) := by
  intro b
  have hTb : T ⊓ G.opens b ≤ G.opens b ⊓ G.opens a := le_inf inf_le_right (inf_le_left.trans hT)
  refine ⟨fun l => ∑ k, R.left.presheaf.map (homOfLE inf_le_left).op (h k) *
    R.left.presheaf.map (homOfLE hTb).op (G.transition b a l k), ?_⟩
  rw [G.combination_restrict a hT inf_le_left]
  exact G.combination_change_frame b a hTb _

theorem complexZariskiOpen_le_iSup (U : R.left.Opens) :
    complexZariskiOpen R U ≤ ⨆ a, complexZariskiOpen R (U ⊓ G.opens a) := by
  intro y hy
  have hmem : ((rationalPointEquiv ℂ R).symm y).left (IsLocalRing.closedPoint ℂ) ∈
      ⨆ a, G.opens a := by
    rw [G.iSup_opens]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hmem
  exact Opens.mem_iSup.mpr ⟨a, mem_complexZariskiOpen_iff.mpr ⟨hy, ha⟩⟩

theorem eq_of_restrict_atlas {U : R.left.Opens} {σ τ : A.presheaf.obj (op (complexZariskiOpen R U))}
    (h : ∀ a, A.presheaf.map (homOfLE (complexZariskiOpen_mono R
        (inf_le_left : U ⊓ G.opens a ≤ U))).op σ =
      A.presheaf.map (homOfLE (complexZariskiOpen_mono R (inf_le_left : U ⊓ G.opens a ≤ U))).op τ) :
    σ = τ :=
  TopCat.Sheaf.eq_of_locally_eq' A (fun a => complexZariskiOpen R (U ⊓ G.opens a)) _
    (fun _ => homOfLE (complexZariskiOpen_mono R inf_le_left)) (G.complexZariskiOpen_le_iSup U)
    σ τ h

theorem exists_glue {U : R.left.Opens}
    (sf : ∀ a, A.presheaf.obj (op (complexZariskiOpen R (U ⊓ G.opens a))))
    (hsf : ∀ a b, A.presheaf.map (homOfLE (complexZariskiOpen_mono R
        (inf_le_left : (U ⊓ G.opens a) ⊓ (U ⊓ G.opens b) ≤ _))).op (sf a) =
      A.presheaf.map (homOfLE (complexZariskiOpen_mono R
        (inf_le_right : (U ⊓ G.opens a) ⊓ (U ⊓ G.opens b) ≤ _))).op (sf b)) :
    ∃ τ : A.presheaf.obj (op (complexZariskiOpen R U)), ∀ a,
      A.presheaf.map (homOfLE (complexZariskiOpen_mono R
        (inf_le_left : U ⊓ G.opens a ≤ U))).op τ = sf a := by
  obtain ⟨τ, hτ, -⟩ := TopCat.Sheaf.existsUnique_gluing' A
    (fun a => complexZariskiOpen R (U ⊓ G.opens a)) _
    (fun a => homOfLE (complexZariskiOpen_mono R inf_le_left)) (G.complexZariskiOpen_le_iSup U)
    sf (fun a b => by
      have hle : complexZariskiOpen R (U ⊓ G.opens a) ⊓ complexZariskiOpen R (U ⊓ G.opens b) ≤
          complexZariskiOpen R ((U ⊓ G.opens a) ⊓ (U ⊓ G.opens b)) :=
        fun y hy => mem_complexZariskiOpen_iff.mpr ⟨hy.1, hy.2⟩
      have := congrArg (A.presheaf.map (homOfLE hle).op) (hsf a b)
      rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp, ← ConcreteCategory.comp_apply,
        ← A.presheaf.map_comp] at this
      exact this)
  exact ⟨τ, hτ⟩

section Smooth

variable [Smooth R.hom]

theorem combination_injective (a : G.ι) {T : R.left.Opens} (hT : T ≤ G.opens a)
    {w w' : Fin (G.rank a) → Γ(R.left, T)}
    (h : analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
        (fun k => complexAnalytification R T (w k)) =
      analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
        (fun k => complexAnalytification R T (w' k))) : w = w' := by
  have := IsAnalyticAlgebraFrame.ext s (G.isFrame a) _ h
  funext k
  exact complexAnalytification_injective R T (congrFun this k)

/-- If a regular combination of a frame vanishes on a basic open of an affine open, then a
power of the defining function kills the coordinates. -/
theorem exists_pow_mul_eq_zero_of_combination (a : G.ι) {T : R.left.Opens}
    (hTa : IsAffineOpen T) (hT : T ≤ G.opens a) (g : Γ(R.left, T))
    (w : Fin (G.rank a) → Γ(R.left, T))
    (hw : A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le g))).op
        (analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R hT)) (G.frame a)
          (fun k => complexAnalytification R T (w k))) = 0) :
    ∃ N : ℕ, ∀ k, g ^ N * w k = 0 := by
  rw [G.combination_restrict a hT (R.left.basicOpen_le g), ← G.combination_regular_zero a
    ((R.left.basicOpen_le g).trans hT)] at hw
  have h0 := G.combination_injective a ((R.left.basicOpen_le g).trans hT) hw
  have hloc := hTa.isLocalization_basicOpen g
  have hk : ∀ k, ∃ n : ℕ, g ^ n * w k = 0 := by
    intro k
    have := congrFun h0 k
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers g) Γ(R.left, R.left.basicOpen g)
        (w k)).mp this
    exact ⟨n, hn⟩
  choose n hn using hk
  refine ⟨∑ k, n k, fun k => pow_mul_eq_zero_of_le ?_ (hn k)⟩
  exact Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

/-- On an affine open, an algebraic section vanishing on a basic open is killed by a power of
the defining function. -/
theorem exists_pow_scalar_mul_eq_zero [IsProper R.hom] {U : R.left.Opens} (hU : IsAffineOpen U)
    (f : Γ(R.left, U)) {σ : A.presheaf.obj (op (complexZariskiOpen R U))}
    (hσ : G.IsAlgebraicSection U σ)
    (h0 : A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le f))).op σ = 0) :
    ∃ N : ℕ, analyticScalar s _ (complexAnalytification R U f) ^ N * σ = 0 := by
  classical
  have : Finite G.ι := G.finite
  let := Fintype.ofFinite G.ι
  have := isAffineHom_diagonal_terminal R
  choose w hw using hσ
  have key : ∀ a, ∃ N : ℕ, ∀ k,
      R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f ^ N * w a k = 0 := by
    intro a
    refine G.exists_pow_mul_eq_zero_of_combination a (hU.inf (G.isAffineOpen a)) inf_le_right _
      (w a) ?_
    have hle : R.left.basicOpen (R.left.presheaf.map (homOfLE (inf_le_left :
        U ⊓ G.opens a ≤ U)).op f) ≤ R.left.basicOpen f := by
      rw [Scheme.basicOpen_res]; exact inf_le_right
    have h1 := congrArg (A.presheaf.map (homOfLE (complexZariskiOpen_mono R hle)).op) h0
    rw [← hw a, ← ConcreteCategory.comp_apply, ← A.presheaf.map_comp]
    rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp, map_zero] at h1
    exact h1
  choose N hN using key
  refine ⟨∑ a, N a, G.eq_of_restrict_atlas fun a => ?_⟩
  have hz : ∀ k, R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f ^
      (∑ a, N a) * w a k = 0 :=
    fun k => pow_mul_eq_zero_of_le
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (hN a k)
  rw [map_mul, map_pow, analyticScalar_restrict, complexAnalytification_restrict_of_le R inf_le_left,
    hw a, map_zero, ← map_pow, ← map_pow, ← G.combination_regular_mul a inf_le_right]
  simp only [hz]
  exact G.combination_regular_zero a inf_le_right

/-- On an affine open, every algebraic section over a basic open becomes, after multiplication by
a power of the defining function, the restriction of an algebraic section over the affine open. -/
theorem exists_pow_mul_eq_restrict [IsProper R.hom] {U : R.left.Opens} (hU : IsAffineOpen U)
    (f : Γ(R.left, U)) {σ : A.presheaf.obj (op (complexZariskiOpen R (R.left.basicOpen f)))}
    (hσ : G.IsAlgebraicSection (R.left.basicOpen f) σ) :
    ∃ (N : ℕ) (τ : A.presheaf.obj (op (complexZariskiOpen R U))), G.IsAlgebraicSection U τ ∧
      σ * analyticScalar s _ (complexAnalytification R _
          (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f)) ^ N =
        A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le f))).op τ := by
  classical
  have : Finite G.ι := G.finite
  let := Fintype.ofFinite G.ι
  have := isAffineHom_diagonal_terminal R
  have hD : ∀ a, R.left.basicOpen (R.left.presheaf.map (homOfLE (inf_le_left :
      U ⊓ G.opens a ≤ U)).op f) ≤ R.left.basicOpen f ⊓ G.opens a := by
    intro a x hx
    rw [Scheme.basicOpen_res] at hx
    exact ⟨hx.2, hx.1.2⟩
  choose w hw using hσ
  have hnum : ∀ a, ∃ n : ℕ, ∀ N, n ≤ N → ∃ h : Fin (G.rank a) → Γ(R.left, U ⊓ G.opens a), ∀ k,
      R.left.presheaf.map (homOfLE (hD a)).op (w a k) *
          R.left.presheaf.map (homOfLE (R.left.basicOpen_le _)).op
            (R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f) ^ N =
        R.left.presheaf.map (homOfLE (R.left.basicOpen_le _)).op (h k) :=
    fun a => exists_numerators (hU.inf (G.isAffineOpen a)) _ _
  choose n hn using hnum
  choose h hh using fun a => hn a (∑ b, n b)
    (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  -- the local algebraic sections
  have hA : ∀ a, A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le
        (R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f)))).op
        (analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R
          (inf_le_right : U ⊓ G.opens a ≤ G.opens a))) (G.frame a)
          (fun k => complexAnalytification R _ (h a k))) =
      A.presheaf.map (homOfLE (complexZariskiOpen_mono R ((hD a).trans inf_le_left))).op
        (σ * analyticScalar s _ (complexAnalytification R _
          (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f)) ^ (∑ b, n b)) := by
    intro a
    have hσa : A.presheaf.map (homOfLE (complexZariskiOpen_mono R
          ((hD a).trans inf_le_left))).op σ =
        analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R
          ((hD a).trans inf_le_right))) (G.frame a)
          (fun k => complexAnalytification R _
            (R.left.presheaf.map (homOfLE (hD a)).op (w a k))) := by
      rw [← G.combination_restrict a inf_le_right (hD a), ← hw a, ← ConcreteCategory.comp_apply,
        ← A.presheaf.map_comp]
      rfl
    have hgf : R.left.presheaf.map (homOfLE (R.left.basicOpen_le _)).op
          (R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f) =
        R.left.presheaf.map (homOfLE ((hD a).trans inf_le_left)).op
          (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp]
      rfl
    rw [G.combination_restrict a inf_le_right (R.left.basicOpen_le _)]
    rw [show (fun k => complexAnalytification R _ (R.left.presheaf.map
        (homOfLE (R.left.basicOpen_le (R.left.presheaf.map (homOfLE (inf_le_left :
          U ⊓ G.opens a ≤ U)).op f))).op (h a k))) =
      fun k => complexAnalytification R _ ((R.left.presheaf.map
          (homOfLE (R.left.basicOpen_le _)).op
          (R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f)) ^ (∑ b, n b) *
        R.left.presheaf.map (homOfLE (hD a)).op (w a k))
      from funext fun k => by rw [← hh a k, mul_comm]]
    rw [G.combination_regular_mul a ((R.left.basicOpen_le _).trans inf_le_right)]
    simp only [map_mul, map_pow]
    rw [analyticScalar_restrict, complexAnalytification_restrict_of_le R ((hD a).trans inf_le_left), hσa,
      hgf]
    exact mul_comm _ _
  -- the local sections agree after multiplication by a power of `f`
  have hker : ∀ a b, ∃ m : ℕ,
      analyticScalar s _ (complexAnalytification R _ (R.left.presheaf.map (homOfLE
          (inf_le_left.trans inf_le_left : (U ⊓ G.opens a) ⊓ (U ⊓ G.opens b) ≤ U)).op f)) ^ m *
        (A.presheaf.map (homOfLE (complexZariskiOpen_mono R
            (inf_le_left : (U ⊓ G.opens a) ⊓ (U ⊓ G.opens b) ≤ _))).op
            (analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R
              (inf_le_right : U ⊓ G.opens a ≤ G.opens a))) (G.frame a)
              (fun k => complexAnalytification R _ (h a k))) -
          A.presheaf.map (homOfLE (complexZariskiOpen_mono R
            (inf_le_right : (U ⊓ G.opens a) ⊓ (U ⊓ G.opens b) ≤ _))).op
            (analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R
              (inf_le_right : U ⊓ G.opens b ≤ G.opens b))) (G.frame b)
              (fun k => complexAnalytification R _ (h b k)))) = 0 := by
    intro a b
    refine G.exists_pow_scalar_mul_eq_zero ((hU.inf (G.isAffineOpen a)).inf
      (hU.inf (G.isAffineOpen b))) _ ?_ ?_
    · exact (G.algebraicSections _).sub_mem
        (G.isAlgebraicSection_restrict inf_le_left
          (G.isAlgebraicSection_combination a inf_le_right _))
        (G.isAlgebraicSection_restrict inf_le_right
          (G.isAlgebraicSection_combination b inf_le_right _))
    · have hla : R.left.basicOpen (R.left.presheaf.map (homOfLE (inf_le_left.trans
          inf_le_left : (U ⊓ G.opens a) ⊓ (U ⊓ G.opens b) ≤ U)).op f) ≤
          R.left.basicOpen (R.left.presheaf.map (homOfLE (inf_le_left :
            U ⊓ G.opens a ≤ U)).op f) := by
        rw [Scheme.basicOpen_res, Scheme.basicOpen_res]
        exact inf_le_inf_right _ inf_le_left
      have hlb : R.left.basicOpen (R.left.presheaf.map (homOfLE (inf_le_left.trans
          inf_le_left : (U ⊓ G.opens a) ⊓ (U ⊓ G.opens b) ≤ U)).op f) ≤
          R.left.basicOpen (R.left.presheaf.map (homOfLE (inf_le_left :
            U ⊓ G.opens b ≤ U)).op f) := by
        rw [Scheme.basicOpen_res, Scheme.basicOpen_res]
        exact inf_le_inf_right _ inf_le_right
      have ea := congrArg (A.presheaf.map (homOfLE (complexZariskiOpen_mono R hla)).op) (hA a)
      have eb := congrArg (A.presheaf.map (homOfLE (complexZariskiOpen_mono R hlb)).op) (hA b)
      rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp, ← ConcreteCategory.comp_apply,
        ← A.presheaf.map_comp] at ea eb
      rw [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, ← A.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← A.presheaf.map_comp]
      exact ea.trans eb.symm
  choose m hm using hker
  -- glue
  obtain ⟨τ, hτ⟩ := G.exists_glue (U := U) (fun a =>
      analyticScalar s _ (complexAnalytification R _ (R.left.presheaf.map (homOfLE
        (inf_le_left : U ⊓ G.opens a ≤ U)).op f)) ^ (∑ p : G.ι × G.ι, m p.1 p.2) *
      analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R
        (inf_le_right : U ⊓ G.opens a ≤ G.opens a))) (G.frame a)
        (fun k => complexAnalytification R _ (h a k))) (fun a b => by
    have hmab := pow_mul_eq_zero_of_le (Finset.single_le_sum
      (f := fun p : G.ι × G.ι => m p.1 p.2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (a, b))) (hm a b)
    simp only [map_mul, map_pow]
    rw [analyticScalar_restrict, analyticScalar_restrict, complexAnalytification_restrict_of_le R inf_le_left,
      complexAnalytification_restrict_of_le R inf_le_right, ← sub_eq_zero]
    rw [mul_sub] at hmab
    convert hmab using 3 <;>
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  refine ⟨∑ b, n b + ∑ p : G.ι × G.ι, m p.1 p.2, τ, fun b => ⟨fun k =>
    R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens b ≤ U)).op f ^
      (∑ p : G.ι × G.ι, m p.1 p.2) * h b k, ?_⟩, ?_⟩
  · rw [hτ b, G.combination_regular_mul b inf_le_right, map_pow, map_pow]
  · have hcover : complexZariskiOpen R (R.left.basicOpen f) ≤ ⨆ a, complexZariskiOpen R
        (R.left.basicOpen (R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f)) := by
      intro y hy
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (G.complexZariskiOpen_le_iSup _ hy)
      refine Opens.mem_iSup.mpr ⟨a, mem_complexZariskiOpen_iff.mpr ?_⟩
      rw [Scheme.basicOpen_res]
      exact ⟨⟨R.left.basicOpen_le f ha.1, ha.2⟩, ha.1⟩
    refine TopCat.Sheaf.eq_of_locally_eq' A _ _ (fun a => homOfLE (complexZariskiOpen_mono R
      ((hD a).trans inf_le_left))) hcover _ _ fun a => ?_
    change A.presheaf.map _ _ = A.presheaf.map _ _
    have hR : A.presheaf.map (homOfLE (complexZariskiOpen_mono R ((hD a).trans inf_le_left))).op
          (A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le f))).op τ) =
        A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le _))).op
          (A.presheaf.map (homOfLE (complexZariskiOpen_mono R
            (inf_le_left : U ⊓ G.opens a ≤ U))).op τ) := by
      rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp, ← ConcreteCategory.comp_apply,
        ← A.presheaf.map_comp]
      rfl
    have hgf : R.left.presheaf.map (homOfLE (R.left.basicOpen_le _)).op
          (R.left.presheaf.map (homOfLE (inf_le_left : U ⊓ G.opens a ≤ U)).op f) =
        R.left.presheaf.map (homOfLE ((hD a).trans inf_le_left)).op
          (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp]
      rfl
    rw [hR, hτ a, map_mul _ (_ ^ (∑ p : G.ι × G.ι, m p.1 p.2))
        (analyticSectionLinearCombination _ _ _ _), hA a, map_pow, analyticScalar_restrict,
      complexAnalytification_restrict_of_le R (R.left.basicOpen_le _), hgf, pow_add, ← mul_assoc,
      map_mul _ (σ * _ ^ (∑ b, n b)) _, map_pow, analyticScalar_restrict]
    conv_lhs => rw [complexAnalytification_restrict_of_le R ((hD a).trans inf_le_left)]
    exact mul_comm _ _

/-! ### The algebraic sections on the small affine Zariski site -/

/-- The algebraic sections on affine opens. -/
def affineSections : R.left.AffineZariskiSiteᵒᵖ ⥤ CommRingCat :=
  (Scheme.AffineZariskiSite.toOpensFunctor R.left).op ⋙ G.algebraicSectionsPresheaf

/-- The structure map from regular functions to algebraic sections on affine opens. -/
def affineScalar :
    (Scheme.AffineZariskiSite.toOpensFunctor R.left).op ⋙ R.left.presheaf ⟶ G.affineSections :=
  Functor.whiskerLeft _ G.algebraicSectionsScalar

/-- The algebraic sections over a basic open are the localization of the algebraic sections over
the affine open. -/
theorem coequifibered_affineScalar [IsProper R.hom] : G.affineScalar.Coequifibered := by
  rw [Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway]
  intro U f
  let := (G.affineSections.map (homOfLE (U.basicOpen_le f)).op).hom.toAlgebra
  have hmap : ∀ x : G.affineSections.obj (op U),
      (algebraMap (G.affineSections.obj (op U)) (G.affineSections.obj (op (U.basicOpen f))) x).1 =
        A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le f))).op x.1 :=
    fun _ => rfl
  have hscalar : (G.affineScalar.app (op U) f).1 =
      analyticScalar s _ (complexAnalytification R U.1 f) := rfl
  have hres : A.presheaf.map (homOfLE (complexZariskiOpen_mono R (R.left.basicOpen_le f))).op
      (analyticScalar s _ (complexAnalytification R U.1 f)) =
      analyticScalar s _ (complexAnalytification R _
        (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f)) := by
    rw [analyticScalar_restrict, complexAnalytification_restrict_of_le R (R.left.basicOpen_le f)]
  apply IsLocalization.Away.mk
  · have hu : IsUnit (G.affineScalar.app (op (U.basicOpen f))
        (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f)) :=
      (RingedSpace.isUnit_res_basicOpen _ f).map _
    convert hu using 1
    apply Subtype.ext
    rw [hmap, hscalar, hres]
    rfl
  · rintro ⟨σ, hσ⟩
    obtain ⟨N, τ, hτ, e⟩ := G.exists_pow_mul_eq_restrict U.2 f hσ
    refine ⟨N, ⟨τ, hτ⟩, Subtype.ext ?_⟩
    have h1 : (algebraMap (G.affineSections.obj (op U))
        (G.affineSections.obj (op (U.basicOpen f))) (G.affineScalar.app (op U) f)).1 =
        analyticScalar s _ (complexAnalytification R _
          (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f)) := by
      rw [hmap, hscalar, hres]
    exact (congrArg (σ * · ^ N) h1).trans e
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨N, hN⟩ := G.exists_pow_scalar_mul_eq_zero (σ := a - b) U.2 f
      ((G.algebraicSections _).sub_mem ha hb)
      ((map_sub _ a b).trans (sub_eq_zero.mpr (congrArg Subtype.val hab)))
    exact ⟨N, Subtype.ext (sub_eq_zero.mp ((mul_sub _ _ _).symm.trans hN))⟩

end Smooth

end AlgebraicAlgebraAtlas

end Langlands.Cohomology.ArtinComparison
