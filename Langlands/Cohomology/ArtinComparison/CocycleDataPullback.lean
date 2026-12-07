import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames

/-!
# Pulling back cocycle data along morphisms of complex schemes

The data of `ProperAlgebraicCocycleSectionsStatement` are a Zariski cover `U` of a complex
scheme `R`, a regular matrix cocycle `g` on it, and holomorphic coordinate vectors `v`
satisfying the transition rule `IsHolomorphicCocycleSection`. This module pulls such data back
along a morphism `p : X ⟶ R` of schemes over `Spec ℂ`: the cover becomes the preimage cover,
the matrices are mapped by the ring maps of `p`, and the coordinate functions are composed with
the induced map on complex points. The pulled-back data again form a regular matrix cocycle
and a holomorphic cocycle section.

It also shows that two members of the cover of a regular matrix cocycle that meet carry the
same number of coordinates, since the cocycle gives mutually inverse matrices over a nonzero
ring of regular functions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology Matrix

namespace Langlands.Cohomology.ArtinComparison

local notation "CSpec" => Spec (CommRingCat.of ℂ)

section Rank

variable {X : Scheme} {ι : Type} {U : ι → X.Opens}
  {κ : ι → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
  {g : ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b)}

/-- Two members of the cover of a regular matrix cocycle that meet carry at most as many
coordinates on the first as on the second. -/
theorem card_le_card_of_isRegularMatrixCocycle (hg : IsRegularMatrixCocycle U g) {a b : ι}
    (h : ((U a ⊓ U b : X.Opens) : Set X).Nonempty) :
    Fintype.card (κ a) ≤ Fintype.card (κ b) := by
  obtain ⟨x, hx⟩ := h
  have hW : x ∈ U a ⊓ U b ⊓ U a := ⟨hx, hx.1⟩
  have : Nonempty (U a ⊓ U b ⊓ U a : X.Opens) := ⟨⟨x, hW⟩⟩
  have := X.component_nontrivial (U a ⊓ U b ⊓ U a)
  have hc := hg.2 a b a
  rw [hg.1 a, show regularMatrixRestrict _ (1 : Matrix (κ a) (κ a) _) = 1 from
    Matrix.map_one _ (map_zero _) (map_one _)] at hc
  refine card_le_of_surjective Γ(X, U a ⊓ U b ⊓ U a) (Matrix.mulVecLin
    (regularMatrixRestrict (inf_le_left : U a ⊓ U b ⊓ U a ≤ U a ⊓ U b) (g a b))) ?_
  intro y
  refine ⟨regularMatrixRestrict
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U a ⊓ U b ⊓ U a ≤ U b ⊓ U a)
    (g b a) *ᵥ y, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc, Matrix.one_mulVec]

/-- Two members of the cover of a regular matrix cocycle that meet carry the same number of
coordinates. -/
theorem card_eq_card_of_isRegularMatrixCocycle (hg : IsRegularMatrixCocycle U g) {a b : ι}
    (h : ((U a ⊓ U b : X.Opens) : Set X).Nonempty) :
    Nat.card (κ a) = Nat.card (κ b) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine le_antisymm (card_le_card_of_isRegularMatrixCocycle hg h)
    (card_le_card_of_isRegularMatrixCocycle hg ?_)
  rwa [inf_comm]

end Rank

namespace CocyclePullback

variable {X R : Over CSpec} (p : X ⟶ R) {ι : Type} {U : ι → R.left.Opens}
  {κ : ι → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]

/-- The preimage of a family of Zariski opens. -/
def cover (U : ι → R.left.Opens) : ι → X.left.Opens := fun a => p.left ⁻¹ᵁ U a

/-- The preimage of a Zariski cover is a Zariski cover. -/
theorem iSup_cover (hU : ⨆ a, U a = ⊤) : ⨆ a, cover p U a = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hU.symm ▸ (show p.left x ∈ (⊤ : R.left.Opens) from trivial))
  exact Opens.mem_iSup.2 ⟨a, ha⟩

/-- The pulled-back matrices of regular functions. -/
def matrix (g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)) :
    ∀ a b, Matrix (κ a) (κ b) Γ(X.left, cover p U a ⊓ cover p U b) :=
  fun a b => (g a b).map (p.left.app (U a ⊓ U b)).hom

omit [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] in
private theorem app_map_apply {V W : R.left.Opens} (h : W ≤ V) (x : Γ(R.left, V)) :
    p.left.app W (R.left.presheaf.map (homOfLE h).op x) =
      X.left.presheaf.map (homOfLE (p.left.preimage_mono h)).op (p.left.app V x) :=
  ConcreteCategory.congr_hom (p.left.naturality (homOfLE h).op) x

omit [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] in
private theorem regularMatrixRestrict_map {V W : R.left.Opens} (h : W ≤ V) {m n : Type}
    (M : Matrix m n Γ(R.left, V)) :
    regularMatrixRestrict (p.left.preimage_mono h) (M.map (p.left.app V).hom) =
      (regularMatrixRestrict h M).map (p.left.app W).hom := by
  ext i j
  exact (app_map_apply p h (M i j)).symm

/-- The pulled-back matrices of a regular matrix cocycle form a regular matrix cocycle on the
preimage cover. -/
theorem isRegularMatrixCocycle_matrix {g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)}
    (hg : IsRegularMatrixCocycle U g) : IsRegularMatrixCocycle (cover p U) (matrix p g) := by
  refine ⟨fun a => ?_, fun a b c => ?_⟩
  · change (g a a).map _ = 1
    rw [hg.1 a]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · have h := congrArg (fun M => M.map (p.left.app (U a ⊓ U b ⊓ U c)).hom) (hg.2 a b c)
    simp only [Matrix.map_mul] at h
    exact (congrArg₂ (· * ·) (regularMatrixRestrict_map p _ (g a b))
      (regularMatrixRestrict_map p _ (g b c))).trans
      (h.trans (regularMatrixRestrict_map p _ (g a c)).symm)

/-- The pullback of scalar holomorphic sections on the complex points of a Zariski open. -/
def sectionPullback (W : R.left.Opens) (f : complexHolomorphicSections R (complexZariskiOpen R W)) :
    complexHolomorphicSections X (complexZariskiOpen X (p.left ⁻¹ᵁ W)) :=
  ⟨fun y => f.1 ⟨(schemePointTopCatFunctor ℂ ℂ).map p y.1, (complexZariskiOpen_mem_map p).2 y.2⟩,
    fun y => by
      obtain ⟨G, hG, he⟩ := f.2 ⟨_, (complexZariskiOpen_mem_map p).2 y.2⟩
      refine ⟨G ∘ (schemePointTopCatFunctor ℂ ℂ).map p, hG.pullback p, ?_⟩
      have hc := ((schemePointTopCatFunctor ℂ ℂ).map p).hom.continuous.continuousAt (x := y.1)
      filter_upwards [hc.tendsto.eventually he] with z hz hzV
      exact hz ((complexZariskiOpen_mem_map p).2 hzV)⟩

theorem sectionPullback_apply (W : R.left.Opens)
    (f : complexHolomorphicSections R (complexZariskiOpen R W))
    (y : complexZariskiOpen X (p.left ⁻¹ᵁ W)) :
    (sectionPullback p W f).1 y =
      f.1 ⟨(schemePointTopCatFunctor ℂ ℂ).map p y.1, (complexZariskiOpen_mem_map p).2 y.2⟩ :=
  rfl

/-- The pulled-back holomorphic coordinate vectors. -/
def vector (v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a))) :
    ∀ a, κ a → complexHolomorphicSections X (complexZariskiOpen X (cover p U a)) :=
  fun a k => sectionPullback p (U a) (v a k)

/-- Evaluation of scalar holomorphic sections at a point. -/
def evalAt {Y : Over CSpec} {V : Opens (complexPoints Y)} (y : V) :
    complexHolomorphicSections Y V →+* ℂ :=
  (Pi.evalRingHom (fun _ : V => ℂ) y).comp (complexHolomorphicSections Y V).val.toRingHom

omit [∀ a, DecidableEq (κ a)] in
/-- The pulled-back holomorphic coordinate vectors of a holomorphic cocycle section satisfy the
transition rule for the pulled-back matrices. -/
theorem isHolomorphicCocycleSection_vector {g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)}
    {v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a))}
    (hv : IsHolomorphicCocycleSection R U g v) :
    IsHolomorphicCocycleSection X (cover p U) (matrix p g) (vector p v) := by
  intro a b
  funext k
  apply Subtype.ext
  funext y
  let yR : complexZariskiOpen R (U a ⊓ U b) :=
    ⟨(schemePointTopCatFunctor ℂ ℂ).map p y.1, (complexZariskiOpen_mem_map p).2 y.2⟩
  have h := congrArg (fun w => evalAt yR (w k)) (hv a b)
  simp only [RingHom.map_mulVec] at h
  have goal : evalAt y (complexHolomorphicRestrict (homOfLE (complexZariskiOpen_mono X
      (inf_le_left : cover p U a ⊓ cover p U b ≤ cover p U a))) (vector p v a k)) =
      evalAt y (((matrix p g a b).map (complexAnalytification X (cover p U a ⊓ cover p U b)) *ᵥ
        fun k => complexHolomorphicRestrict (homOfLE (complexZariskiOpen_mono X
          (inf_le_right : cover p U a ⊓ cover p U b ≤ cover p U b))) (vector p v b k)) k) := by
    rw [RingHom.map_mulVec]
    refine h.trans (congrArg (fun w => w k) (congrArg₂ Matrix.mulVec ?_ rfl))
    ext l m
    exact complexLocalValue_map p (U a ⊓ U b) (g a b l m) y.1
  exact goal

end CocyclePullback

end Langlands.Cohomology.ArtinComparison
