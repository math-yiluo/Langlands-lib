import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveCocycleSections
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraization
import Langlands.Cohomology.ArtinComparison.ProperGAGAFrameCoordinates
import Langlands.AlgebraicGeometry.Modules.BasisHomGluing
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Algebraization of vector bundle morphisms on reduced projective complex schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SheafOfModules Matrix
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open scoped Kronecker

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On a reduced complex scheme locally of finite type, a regular function on an open is
determined by its values at the complex points of that open. -/
theorem complexAnalytification_injective_of_isReduced (R : Over (Spec (.of ℂ)))
    [IsReduced R.left] [LocallyOfFiniteType R.hom] (U : R.left.Opens) :
    Function.Injective (complexAnalytification R U) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  have : JacobsonSpace R.left := LocallyOfFiniteType.jacobsonSpace R.hom
  obtain ⟨x, hxa, hx⟩ := nonempty_inter_closedPoints ((Opens.ne_bot_iff_nonempty _).mp hne)
    (R.left.basicOpen a).isOpen.isLocallyClosed
  let p : RationalPoint ℂ R :=
    Over.homMk (pointOfClosedPoint R.hom x hx) (by simp)
  have hz : p.left (IsLocalRing.closedPoint ℂ) ∈ R.left.basicOpen a := by
    change pointOfClosedPoint R.hom x hx (IsLocalRing.closedPoint ℂ) ∈ R.left.basicOpen a
    rw [pointOfClosedPoint_apply]
    exact hxa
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

open private ArtinComparison.homChange_restrict ArtinComparison.regularHomCocycle from
  Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationReduction

namespace HomAlgebraization

open LocalFrame

section HomCocycle

variable {R : Over (Spec (.of ℂ))} {E E' : R.left.Modules} {A : Type}
  {U : A → R.left.Opens} {I J : A → Type} [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]
  (b : ∀ a, free (I a) ≅ E.over (U a)) (c : ∀ a, free (J a) ≅ E'.over (U a))

theorem homChange_restrict (a d : A) {V W : R.left.Opens}
    (ha : V ≤ U a) (hd : V ≤ U d) (h : W ≤ V) :
    regularMatrixRestrict h (regularHomFrameChange b c a d ha hd) =
      regularHomFrameChange b c a d (h.trans ha) (h.trans hd) :=
  ArtinComparison.homChange_restrict b c a d ha hd h

theorem regularHomCocycle [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)] :
    IsRegularMatrixCocycle U (fun a d ↦ regularHomFrameChange b c a d inf_le_left inf_le_right) :=
  ArtinComparison.regularHomCocycle b c

variable (ψ : (complexModuleAnalytification R).obj E ⟶ (complexModuleAnalytification R).obj E')

/-- The matrix of an analytic morphism in the analytic frames of chart `a`. -/
def analyticHomMatrix [∀ a, DecidableEq (I a)] (a : A)
    {W : Opens (complexPoints R)} (h : W ≤ complexZariskiOpen R (U a)) :
    Matrix (J a) (I a) (complexHolomorphicSections R W) :=
  LinearMap.toMatrix (R := complexHolomorphicSections R W)
    (frameBasis (analyticFrame (b a)) h) (frameBasis (analyticFrame (c a)) h)
    (ψ.val.app (op W)).hom

set_option maxRecDepth 1024 in
theorem analyticHomMatrix_restrict [∀ a, DecidableEq (I a)] (a : A)
    {V W : Opens (complexPoints R)} (h : V ≤ complexZariskiOpen R (U a)) (k : W ≤ V) :
    (analyticHomMatrix b c ψ a h).map (complexHolomorphicRestrict (homOfLE k)) =
      analyticHomMatrix b c ψ a (k.trans h) := by
  apply Matrix.ext
  intro i j
  let x := frameBasis (analyticFrame (b a)) h j
  have hn := PresheafOfModules.naturality_apply ψ.val (homOfLE k).op x
  dsimp only [Matrix.map_apply, analyticHomMatrix]
  erw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change (complexHolomorphicRings R).obj.map (homOfLE k).op
      ((frameBasis (analyticFrame (c a)) h).repr (ψ.val.app (op V) x) i) =
    (frameBasis (analyticFrame (c a)) (k.trans h)).repr
      (ψ.val.app (op W) (frameBasis (analyticFrame (b a)) (k.trans h) j)) i
  erw [← frameBasis_repr_restrict (analyticFrame (c a)) h k, ← hn]
  dsimp only [x]
  erw [frameBasis_restrict (analyticFrame (b a)) h k]

theorem holomorphicHomCocycle [∀ a, DecidableEq (I a)] :
    IsHolomorphicCocycleSection R U (fun a d ↦ regularHomFrameChange b c a d inf_le_left inf_le_right)
      (fun a ↦ (analyticHomMatrix b c ψ a le_rfl).vec) := by
  classical
  intro a d
  let W := U a ⊓ U d
  let ha : W ≤ U a := inf_le_left
  let hd : W ≤ U d := inf_le_right
  let ka := complexZariskiOpen_mono R ha
  let kd := complexZariskiOpen_mono R hd
  change ((analyticHomMatrix b c ψ a le_rfl).map (complexHolomorphicRestrict (homOfLE ka))).vec =
    (regularHomFrameChange b c a d ha hd).map (complexAnalytification R W) *ᵥ
      ((analyticHomMatrix b c ψ d le_rfl).map (complexHolomorphicRestrict (homOfLE kd))).vec
  erw [analyticHomMatrix_restrict b c ψ a le_rfl ka,
    analyticHomMatrix_restrict b c ψ d le_rfl kd]
  unfold regularHomFrameChange
  erw [map_kronecker, transpose_map, frameChange_analytic (b d) (b a) hd ha,
    frameChange_analytic (c a) (c d) ha hd, kronecker_mulVec_vec, transpose_transpose]
  apply congrArg Matrix.vec
  unfold analyticHomMatrix frameChange
  symm
  apply basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix

end HomCocycle

section CommonFrames

variable {X : Scheme.{0}} {E E' : X.Modules}

/-- Opens on which both modules are trivial. -/
def CommonTrivializingOpen (E E' : X.Modules) (U : X.Opens) : Prop :=
  ∃ (m n : ℕ), Nonempty (free (Fin m) ≅ E.over U) ∧ Nonempty (free (Fin n) ≅ E'.over U)

theorem commonTrivializingOpen_basis (hE : IsFiniteLocallyFreeModule E)
    (hE' : IsFiniteLocallyFreeModule E') (x : X) (O : X.Opens) (hxO : x ∈ O) :
    ∃ W, CommonTrivializingOpen E E' W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨U, hxU, m, ⟨b⟩⟩ := hE x
  obtain ⟨V, hxV, n, ⟨c⟩⟩ := hE' x
  let W := O ⊓ U ⊓ V
  exact ⟨W, ⟨m, n, ⟨restrictFreeIso (inf_le_left.trans inf_le_right) b⟩,
    ⟨restrictFreeIso inf_le_right c⟩⟩, ⟨⟨hxO, hxU⟩, hxV⟩, inf_le_left.trans inf_le_left⟩

end CommonFrames

section LocalLifts

variable {R : Over (Spec (.of ℂ))} {E E' : R.left.Modules} {U : R.left.Opens}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem unit_injective_of_frame [IsReduced R.left] [LocallyOfFiniteType R.hom]
    (b : free ι ≅ E.over U) :
    Function.Injective (((complexModuleAnalytificationAdjunction R).unit.app E).val.app (op U)) := by
  intro x y heq
  apply (frameBasis b le_rfl).ext_elem_iff.mpr
  intro j
  apply complexAnalytification_injective_of_isReduced R U
  erw [← unit_frameBasis_repr b le_rfl x j, ← unit_frameBasis_repr b le_rfl y j, heq]

/-- The algebraic morphism on `U` with matrix `w` in the frames `b` and `c`. -/
def algebraicHomMap [DecidableEq ι] (b : free ι ≅ E.over U) (c : free κ ≅ E'.over U)
    (w : ι × κ → Γ(R.left, U)) : Γ(E, U) →ₗ[Γ(R.left, U)] Γ(E', U) :=
  Matrix.toLin (R := Γ(R.left, U)) (frameBasis b le_rfl) (frameBasis c le_rfl)
    (fun i j ↦ w (j, i))

set_option maxRecDepth 1024 in
theorem unit_algebraicHomMap [DecidableEq ι] (b : free ι ≅ E.over U)
    (c : free κ ≅ E'.over U)
    (ψ : (complexModuleAnalytification R).obj E ⟶ (complexModuleAnalytification R).obj E')
    (w : ι × κ → Γ(R.left, U))
    (hw : ∀ (i : κ) (j : ι), complexAnalytification R U (w (j, i)) =
      (frameBasis (analyticFrame c) le_rfl).repr
        (ψ.val.app (op (complexZariskiOpen R U)) (frameBasis (analyticFrame b) le_rfl j)) i)
    (x : Γ(E, U)) :
    ((complexModuleAnalytificationAdjunction R).unit.app E').val.app (op U)
        (algebraicHomMap b c w x) =
      ((complexModuleAnalytificationAdjunction R).homEquiv _ _ ψ).val.app (op U) x := by
  let adj := complexModuleAnalytificationAdjunction R
  let f := ((adj.unit.app E').val.app (op U)).hom.comp (algebraicHomMap b c w)
  let g := ((adj.homEquiv _ _ ψ).val.app (op U)).hom
  have hfg : f = g := by
    apply (frameBasis b le_rfl).ext
    intro j
    have hψ : g (frameBasis b le_rfl j) =
        ψ.val.app (op (complexZariskiOpen R U)) (frameBasis (analyticFrame b) le_rfl j) := by
      dsimp only [g]
      rw [Adjunction.homEquiv_apply]
      exact congrArg (fun y ↦ ψ.val.app (op (complexZariskiOpen R U)) y)
        (unit_frameBasis b le_rfl j)
    apply (frameBasis (analyticFrame c) le_rfl).ext_elem_iff.mpr
    intro i
    erw [hψ, ← hw i j]
    change (frameBasis (analyticFrame c) le_rfl).repr
        ((adj.unit.app E').val.app (op U) (algebraicHomMap b c w (frameBasis b le_rfl j))) i = _
    erw [unit_frameBasis_repr c le_rfl]
    have hm := LinearMap.toMatrix_toLin (R := Γ(R.left, U)) (frameBasis b le_rfl)
      (frameBasis c le_rfl) (fun i j ↦ w (j, i))
    have hij := congrArg (fun M : Matrix κ ι Γ(R.left, U) ↦ M i j) hm
    erw [LinearMap.toMatrix_apply] at hij
    exact congrArg (complexAnalytification R U) hij
  exact DFunLike.congr_fun hfg x

end LocalLifts

end HomAlgebraization

open HomAlgebraization LocalFrame in
set_option maxRecDepth 1024 in
/-- **Algebraicity of morphisms from algebraicity of holomorphic cocycle sections.** On a
reduced projective complex scheme, if holomorphic sections of algebraic vector bundles given by
matrix cocycles are algebraic, then every morphism between analytified finite locally free
modules is the analytification of an algebraic morphism. -/
theorem projectiveAnalyticLocallyFreeHomAlgebraization_of_cocycleSections
    (hH0 : ProjectiveAlgebraicCocycleSectionsStatement) :
    ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement := by
  classical
  intro R _ hR E E' hE hE' ψ
  have : IsProper R.hom := isProper_of_isProjectiveMorphism _ hR
  let P := CommonTrivializingOpen E E'
  let A := {V : R.left.Opens // P V}
  let U : A → R.left.Opens := Subtype.val
  have hP := commonTrivializingOpen_basis hE hE'
  have hCov : ⨆ a, U a = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨V, hV, hxV, _⟩ := hP x ⊤ trivial
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  have hFrame (a : A) : ∃ (m n : ℕ),
      Nonempty (free (Fin m) ≅ E.over (U a)) ∧ Nonempty (free (Fin n) ≅ E'.over (U a)) := a.2
  choose m n hb hc using hFrame
  let b (a : A) := (hb a).some
  let c (a : A) := (hc a).some
  let g (a d : A) := regularHomFrameChange b c a d inf_le_left inf_le_right
  let v (a : A) := (analyticHomMatrix b c ψ a le_rfl).vec
  obtain ⟨w, hw⟩ := hH0 R hR A U hCov (fun a ↦ Fin (m a) × Fin (n a)) g
    (regularHomCocycle b c) v (holomorphicHomCocycle b c ψ)
  let θ (V : R.left.Opens) (hV : P V) : Γ(E, V) →ₗ[Γ(R.left, V)] Γ(E', V) :=
    algebraicHomMap (b ⟨V, hV⟩) (c ⟨V, hV⟩) (w ⟨V, hV⟩)
  let adj := complexModuleAnalytificationAdjunction R
  let ψ' := adj.homEquiv _ _ ψ
  have hθ (V : R.left.Opens) (hV : P V) (x : Γ(E, V)) :
      (adj.unit.app E').val.app (op V) (θ V hV x) = ψ'.val.app (op V) x := by
    let a : A := ⟨V, hV⟩
    refine unit_algebraicHomMap (b a) (c a) ψ (w a) ?_ x
    intro i j
    have hij := hw a (j, i)
    change complexAnalytification R V (w a (j, i)) =
      analyticHomMatrix b c ψ a le_rfl i j at hij
    unfold analyticHomMatrix at hij
    erw [LinearMap.toMatrix_apply] at hij
    exact hij
  have hCompat (V W : R.left.Opens) (hV : P V) (hW : P W) (h : W ≤ V) (x : Γ(E, V)) :
      E'.presheaf.map (homOfLE h).op (θ V hV x) =
        θ W hW (E.presheaf.map (homOfLE h).op x) := by
    apply unit_injective_of_frame (c ⟨W, hW⟩)
    let i := (homOfLE h).op
    change (adj.unit.app E').val.app (op W) (E'.val.map i (θ V hV x)) =
      (adj.unit.app E').val.app (op W) (θ W hW (E.val.map i x))
    erw [PresheafOfModules.naturality_apply (adj.unit.app E').val i (θ V hV x),
      hθ V hV x, hθ W hW (E.val.map i x), PresheafOfModules.naturality_apply ψ'.val i x]
    rfl
  obtain ⟨φ, hφ⟩ := Langlands.Scheme.Modules.BasisHomGluing.exists_hom_of_basis hP θ hCompat
  have hcomp : φ ≫ adj.unit.app E' = ψ' := by
    apply Langlands.Scheme.Modules.BasisHomGluing.hom_ext_of_basis hP
    intro V hV
    ext x
    change (adj.unit.app E').val.app (op V) (φ.app V x) = ψ'.val.app (op V) x
    erw [hφ V hV x, hθ V hV x]
  refine ⟨φ, (adj.homEquiv _ _).injective ?_⟩
  rw [Adjunction.homEquiv_apply]
  exact (adj.unit.naturality φ).symm.trans hcomp

/-- **Algebraicity of morphisms between analytified vector bundles on reduced projective
complex schemes, from the comparison of direct images.** The degree-zero comparison of direct
images along projective morphisms of reduced complex schemes implies that every morphism
between the analytifications of two finite locally free modules on a reduced projective
complex scheme is the analytification of an algebraic morphism. -/
def ProjectiveAnalyticLocallyFreeHomAlgebraizationReductionStatement : Prop :=
  ProjectiveModuleDirectImageComparisonStatement →
    ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement

theorem projectiveAnalyticLocallyFreeHomAlgebraizationReduction :
    ProjectiveAnalyticLocallyFreeHomAlgebraizationReductionStatement := fun h ↦
  projectiveAnalyticLocallyFreeHomAlgebraization_of_cocycleSections
    (projectiveAlgebraicCocycleSections_of_globalSections
      (projectiveCoherentGlobalSections_of_directImageComparison h))

end Langlands.Cohomology.ArtinComparison
