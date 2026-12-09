import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistEpi
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytificationMono
import Langlands.Cohomology.ArtinComparison.ComplexAffineSectionLifting
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistCechExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian

/-! # Reduction of the analytic twist epimorphism statement to Theorem B inputs -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.AmpleProjectiveImmersion Stacks.AlgebraicGeometry.RelativeSerreVanishing

namespace Langlands.Cohomology.ArtinComparison

/-! ### Sections of a short exact sequence of sheaves of modules -/

section Sections

variable {T : TopCat.{0}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{0}}

/-- On every open, the sections of an exact sequence `0 → A → B → C` of sheaves of modules form
an exact sequence of abelian groups. -/
theorem sheafOfModules_sections_exact (S : ShortComplex (SheafOfModules.{0} R)) (hS : S.Exact)
    (hf : Mono S.f) (W : (Opens T)ᵒᵖ) :
    Function.Injective (((PresheafOfModules.toPresheaf _).map S.f.val).app W).hom ∧
      ∀ y, (((PresheafOfModules.toPresheaf _).map S.g.val).app W).hom y = 0 →
        ∃ x, (((PresheafOfModules.toPresheaf _).map S.f.val).app W).hom x = y := by
  let F : SheafOfModules.{0} R ⥤ AddCommGrpCat.{0} :=
    SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf _ ⋙ (evaluation _ _).obj W
  have h := hS.map_of_mono_of_preservesKernel F hf inferInstance
  have hm : Mono (F.map S.f) := inferInstance
  rw [ShortComplex.ab_exact_iff] at h
  exact ⟨(AddCommGrpCat.mono_iff_injective _).1 hm, fun y hy => h y hy⟩

end Sections

/-! ### Analytification -/

section Analytification

variable (X : Over (Spec (.of ℂ)))

/-- The presheaf of abelian groups underlying the analytification of a module. -/
abbrev analyticSections : X.left.Modules ⥤ (Opens (complexPoints X))ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  complexModuleAnalytification X ⋙ SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _

instance isLeftAdjoint_complexModuleAnalytification :
    (complexModuleAnalytification X).IsLeftAdjoint :=
  (complexModuleAnalytificationAdjunction X).isLeftAdjoint

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Analytification of modules is additive, being a left adjoint between preadditive
categories. -/
instance additive_complexModuleAnalytification : (complexModuleAnalytification X).Additive := by
  have : (complexModuleAnalytificationRightAdjoint X).Additive := ⟨by intros; ext; rfl⟩
  exact (complexModuleAnalytificationAdjunction X).left_adjoint_additive

/-- If analytification preserves monomorphisms, it carries a short exact sequence of modules to
a left exact sequence of analytic sheaves of modules, and hence to a sequence that is left
exact on the sections over every open. -/
theorem analyticSections_exact
    (hmono : (complexModuleAnalytification X).PreservesMonomorphisms)
    {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (W : (Opens (complexPoints X))ᵒᵖ) :
    Function.Injective (((analyticSections X).map S.f).app W).hom ∧
      ∀ y, (((analyticSections X).map S.g).app W).hom y = 0 →
        ∃ x, (((analyticSections X).map S.f).app W).hom x = y := by
  have := hS.mono_f
  have := hS.epi_g
  have hex : (S.map (complexModuleAnalytification X)).Exact :=
    hS.exact.map_of_epi_of_preservesCokernel _ hS.epi_g inferInstance
  have hm : Mono (S.map (complexModuleAnalytification X)).f :=
    (complexModuleAnalytification X).map_mono S.f
  exact sheafOfModules_sections_exact _ hex hm W

end Analytification

/-! ### Twists on relative projective space -/

/-- A twist of a coherent module by a power of an invertible module is coherent. -/
theorem isCoherent_twistFunctor_obj {X : Scheme.{0}} (L : X.Modules) [IsInvertibleModule X L]
    (k : ℤ) (M : X.Modules) (hM : M.IsCoherent) : ((twistFunctor L k).obj M).IsCoherent := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (tensorPowModule X L k) := isInvertibleModule_tensorPowModule X L k
  exact AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X M _

section ProjectiveSpace

variable (Y : Over (Spec (.of ℂ))) (n : ℕ)

/-- Relative projective space over a reduced affine base is reduced. -/
theorem isReduced_complexProjectiveSpace [IsAffine Y.left] [IsReduced Y.left] :
    IsReduced (complexProjectiveSpace n Y).left :=
  (isReduced_of_smooth_of_isAffine (projectiveSpaceOver n Y.left ↘ Y.left) :
    IsReduced (projectiveSpaceOver n Y.left))

/-- Relative projective space over a complex scheme locally of finite type is locally of finite
type. -/
theorem locallyOfFiniteType_complexProjectiveSpace [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType (complexProjectiveSpace n Y).hom := by
  change LocallyOfFiniteType ((projectiveSpaceOver n Y.left ↘ Y.left) ≫ Y.hom)
  infer_instance

/-- Relative projective space over a complex scheme locally of finite type is locally
Noetherian. -/
theorem isLocallyNoetherian_complexProjectiveSpace [LocallyOfFiniteType Y.hom] :
    IsLocallyNoetherian (complexProjectiveSpace n Y).left := by
  have := locallyOfFiniteType_complexProjectiveSpace Y n
  exact LocallyOfFiniteType.isLocallyNoetherian (complexProjectiveSpace n Y).hom

/-- The twisting sheaf `𝒪(1)` of `ℙⁿ_Y` is invertible. -/
instance isInvertibleModule_complexProjectiveSpace :
    IsInvertibleModule (complexProjectiveSpace n Y).left (projectiveSpaceTwistingSheaf n Y.left) :=
  (inferInstance :
    IsInvertibleModule (projectiveSpaceOver n Y.left) (projectiveSpaceTwistingSheaf n Y.left))

/-- The twist `M ↦ M(k) = M ⊗ 𝒪(k)` on `ℙⁿ_Y`. -/
def projectiveSpaceTwist (k : ℤ) :
    (complexProjectiveSpace n Y).left.Modules ⥤ (complexProjectiveSpace n Y).left.Modules :=
  twistFunctor (X := (complexProjectiveSpace n Y).left) (projectiveSpaceTwistingSheaf n Y.left) k

instance additive_projectiveSpaceTwist (k : ℤ) : (projectiveSpaceTwist Y n k).Additive :=
  additive_twistFunctor (X := (complexProjectiveSpace n Y).left) _ k

/-- Twisting preserves short exact sequences. -/
theorem shortExact_map_projectiveSpaceTwist
    {S : ShortComplex (complexProjectiveSpace n Y).left.Modules} (hS : S.ShortExact) (k : ℤ) :
    (S.map (projectiveSpaceTwist Y n k)).ShortExact := by
  have := isInvertibleModule_tensorPowModule (complexProjectiveSpace n Y).left
    (projectiveSpaceTwistingSheaf n Y.left) k
  exact Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight _ _ hS

/-- Twisting preserves coherence. -/
theorem isCoherent_projectiveSpaceTwist_obj [LocallyOfFiniteType Y.hom] (k : ℤ)
    (M : (complexProjectiveSpace n Y).left.Modules) (hM : M.IsCoherent) :
    ((projectiveSpaceTwist Y n k).obj M).IsCoherent :=
  isCoherent_twistFunctor_obj (X := (complexProjectiveSpace n Y).left) _ k M hM

/-- Local Čech exactness with parameter `q`, that is in Čech degree `q + 1`, relative to the
projection `ℙⁿ_Y(ℂ) ⟶ Yᵃⁿ` and the cover by the complex points of the standard opens, of the
analytification of a module on `ℙⁿ_Y`. -/
abbrev IsAnalyticCechExact (M : (complexProjectiveSpace n Y).left.Modules) (q : ℕ) : Prop :=
  IsLocallyCechExact ((analyticSections (complexProjectiveSpace n Y)).obj M)
    (complexPointMap (complexProjectiveSpaceProjection n Y))
    (complexProjectiveSpaceStandardOpen n Y) q

/-- The twist by `𝒪(k)` followed by the sections of the analytification. -/
abbrev analyticTwistSections (k : ℤ) :
    (complexProjectiveSpace n Y).left.Modules ⥤
      (Opens (complexPoints (complexProjectiveSpace n Y)))ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  projectiveSpaceTwist Y n k ⋙ analyticSections (complexProjectiveSpace n Y)

/-- The twist followed by the sections of the analytification is additive. -/
instance additive_analyticTwistSections (k : ℤ) : (analyticTwistSections Y n k).Additive where
  map_add {A B f g} := by
    have e1 := (projectiveSpaceTwist Y n k).map_add (f := f) (g := g)
    exact (congrArg (analyticSections (complexProjectiveSpace n Y)).map e1).trans
      ((analyticSections (complexProjectiveSpace n Y)).map_add)

/-- Local Čech exactness of the twists passes to a retract of a finite family. -/
theorem isAnalyticCechExact_of_sum {M : (complexProjectiveSpace n Y).left.Modules} {J : Type}
    [Fintype J] {N : J → (complexProjectiveSpace n Y).left.Modules} (π : ∀ j, M ⟶ N j)
    (ι : ∀ j, N j ⟶ M) (h : ∑ j, π j ≫ ι j = 𝟙 M) (k : ℤ) (q : ℕ)
    (hN : ∀ j, IsAnalyticCechExact Y n ((projectiveSpaceTwist Y n k).obj (N j)) q) :
    IsAnalyticCechExact Y n ((projectiveSpaceTwist Y n k).obj M) q := by
  refine isLocallyCechExact_of_retract (fun j => (analyticTwistSections Y n k).map (π j))
    (fun j => (analyticTwistSections Y n k).map (ι j)) ?_ _ _ q hN
  simp only [← Functor.map_comp]
  calc ∑ j, (analyticTwistSections Y n k).map (π j ≫ ι j)
      = (analyticTwistSections Y n k).map (∑ j, π j ≫ ι j) :=
        ((analyticTwistSections Y n k).map_sum _ _).symm
    _ = 𝟙 _ := by rw [h, CategoryTheory.Functor.map_id]

/-- The analytification of `𝒪(d)(k)` is locally Čech exact in positive degrees (for every
parameter `q`) when `0 ≤ d + k`. -/
theorem isAnalyticCechExact_twist_tensorPowModule (h3 : ProjectiveSpaceTwistCechExactStatement)
    [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom] (d k : ℤ) (hdk : 0 ≤ d + k)
    (q : ℕ) :
    IsAnalyticCechExact Y n ((projectiveSpaceTwist Y n k).obj
      (tensorPowModule (complexProjectiveSpace n Y).left (projectiveSpaceTwistingSheaf n Y.left) d))
      q :=
  isLocallyCechExact_of_iso
    ((analyticSections (complexProjectiveSpace n Y)).mapIso
      (tensorPowModuleAddIso (complexProjectiveSpace n Y).left
        (projectiveSpaceTwistingSheaf n Y.left) d k)).symm _ _ q (h3 Y n q (d + k) hdk)

/-- Theorem B on the affine finite intersections of the standard opens gives local lifting of
Čech cochains along the analytification of an epimorphism of coherent modules. -/
theorem cechLiftsLocally_analyticSections (h2 : ComplexAffineSectionLiftingStatement)
    [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    {G F : (complexProjectiveSpace n Y).left.Modules} (p : G ⟶ F) (hG : G.IsCoherent)
    (hF : F.IsCoherent) (hp : Epi p) (q : ℕ) :
    CechLiftsLocally ((analyticSections (complexProjectiveSpace n Y)).map p)
      (complexPointMap (complexProjectiveSpaceProjection n Y))
      (complexProjectiveSpaceStandardOpen n Y) q := by
  have := isReduced_complexProjectiveSpace Y n
  have := locallyOfFiniteType_complexProjectiveSpace Y n
  refine cechLiftsLocally_of_isLocallySurjective _ _ _ q fun σ => ?_
  have hU := isAffineOpen_iInf_projectiveSpaceStandardOpen n Y.left (fun t => σ t)
  have e : (⨅ t, complexProjectiveSpaceStandardOpen n Y (σ t)) =
      complexZariskiOpen (complexProjectiveSpace n Y)
        (⨅ t, projectiveSpaceStandardOpen n Y.left (σ t)) :=
    (complexZariskiOpen_iInf _ _).symm
  rw [e]
  exact h2 (complexProjectiveSpace n Y) Y (complexProjectiveSpaceProjection n Y) _ hU p hG hF hp

/-- The twisted analytic sections of a short exact sequence of modules on `ℙⁿ_Y` are left exact
on every open. -/
theorem analyticTwistSections_exact (h1 : ComplexModuleAnalytificationPreservesMonoStatement)
    [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    {S : ShortComplex (complexProjectiveSpace n Y).left.Modules} (hS : S.ShortExact) (k : ℤ)
    (W : (Opens (complexPoints (complexProjectiveSpace n Y)))ᵒᵖ) :
    Function.Injective (((analyticTwistSections Y n k).map S.f).app W).hom ∧
      ∀ y, (((analyticTwistSections Y n k).map S.g).app W).hom y = 0 →
        ∃ x, (((analyticTwistSections Y n k).map S.f).app W).hom x = y := by
  have := isReduced_complexProjectiveSpace Y n
  have := locallyOfFiniteType_complexProjectiveSpace Y n
  have hS' := shortExact_map_projectiveSpaceTwist Y n hS k
  exact analyticSections_exact (complexProjectiveSpace n Y) (h1 (complexProjectiveSpace n Y)) hS' W

/-- For `m ≥ n`, the local Čech exactness predicate with parameter `m` holds for every module on
`ℙⁿ_Y`, because Čech degree `m + 1` is above `n`: there are no strictly increasing tuples of
length `m + 2` in `{0, …, n}`. -/
theorem isAnalyticCechExact_of_le {m : ℕ} (hm : n ≤ m)
    (M : (complexProjectiveSpace n Y).left.Modules) : IsAnalyticCechExact Y n M m := by
  have := isEmpty_orderEmbedding_fin hm
  exact isLocallyCechExact_of_isEmpty _ _ m

/-- **The dévissage step.** If the analytifications of all sufficiently high twists of every
coherent module are locally Čech exact with parameter `m + 1` (Čech degree `m + 2`), the same
holds with parameter `m` (Čech degree `m + 1`). -/
theorem exists_isAnalyticCechExact_step
    (h1 : ComplexModuleAnalytificationPreservesMonoStatement)
    (h2 : ComplexAffineSectionLiftingStatement) (h3 : ProjectiveSpaceTwistCechExactStatement)
    [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom] (m : ℕ)
    (ih : ∀ K : (complexProjectiveSpace n Y).left.Modules, K.IsCoherent → ∃ k₀ : ℤ, ∀ k : ℤ,
      k₀ ≤ k → IsAnalyticCechExact Y n ((projectiveSpaceTwist Y n k).obj K) (m + 1))
    (K : (complexProjectiveSpace n Y).left.Modules) (hK : K.IsCoherent) :
    ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → IsAnalyticCechExact Y n ((projectiveSpaceTwist Y n k).obj K) m := by
  have := isLocallyNoetherian_complexProjectiveSpace Y n
  have hL : IsAmple (complexProjectiveSpace n Y).left (projectiveSpaceTwistingSheaf n Y.left) :=
    Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n Y.left
  obtain ⟨S, r, d, b, hb, e, hse, hX₃, -, hd⟩ :=
    Stacks.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple
      (X := (complexProjectiveSpace n Y).left) (projectiveSpaceTwistingSheaf n Y.left) hL 0 K
      (_root_.isQuasicoherent_of_isCoherent K) hK.isFiniteType
  subst hX₃
  have hX₂ : S.X₂.IsCoherent :=
    isCoherent_of_iso e.symm (isCoherent_bicone hb fun j => isCoherent_tensorPowModule _ (-d j))
  have hX₁ : S.X₁.IsCoherent := isCoherent_X₁ hse hX₂ hK
  obtain ⟨k₁, hk₁⟩ := ih S.X₁ hX₁
  refine ⟨max k₁ (∑ j, d j), fun k hk => ?_⟩
  have hkd : ∀ j, d j ≤ k := fun j =>
    (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans hk)
  have hsec := analyticTwistSections_exact Y n h1 hse k
  have hse' := shortExact_map_projectiveSpaceTwist Y n hse k
  refine isLocallyCechExact_of_exact ((analyticTwistSections Y n k).map S.f)
    ((analyticTwistSections Y n k).map S.g)
    (by rw [← Functor.map_comp, S.zero, Functor.map_zero]) (fun W => (hsec W).1)
    (fun W => (hsec W).2) _ _ m
    (cechLiftsLocally_analyticSections Y n h2 _
      (isCoherent_projectiveSpaceTwist_obj Y n k _ hX₂)
      (isCoherent_projectiveSpaceTwist_obj Y n k _ hK)
      hse'.epi_g (m + 1))
    (hk₁ k ((le_max_left _ _).trans hk)) ?_
  refine isAnalyticCechExact_of_sum Y n (fun j => e.hom ≫ b.π j) (fun j => b.ι j ≫ e.inv) ?_ k m
    fun j => isAnalyticCechExact_twist_tensorPowModule Y n h3 (-d j) k (by linarith [hkd j]) m
  have hsum : ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) =
      e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  rw [hsum, Limits.IsBilimit.total hb, Category.id_comp, e.hom_inv_id]

/-- For every `m`, the analytifications of all sufficiently high twists of a coherent module on
`ℙⁿ_Y` are locally Čech exact with parameter `m`, that is in Čech degree `m + 1`. -/
theorem exists_isAnalyticCechExact
    (h1 : ComplexModuleAnalytificationPreservesMonoStatement)
    (h2 : ComplexAffineSectionLiftingStatement) (h3 : ProjectiveSpaceTwistCechExactStatement)
    [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom] (m : ℕ)
    (K : (complexProjectiveSpace n Y).left.Modules) (hK : K.IsCoherent) :
    ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → IsAnalyticCechExact Y n ((projectiveSpaceTwist Y n k).obj K) m := by
  suffices h : ∀ i m : ℕ, n ≤ m + i → ∀ K : (complexProjectiveSpace n Y).left.Modules,
      K.IsCoherent → ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k →
        IsAnalyticCechExact Y n ((projectiveSpaceTwist Y n k).obj K) m from
    h n m (by omega) K hK
  intro i
  induction i with
  | zero => exact fun m hm K _ => ⟨0, fun k _ => isAnalyticCechExact_of_le Y n (by omega) _⟩
  | succ i ih =>
    exact fun m hm => exists_isAnalyticCechExact_step Y n h1 h2 h3 m (ih (m + 1) (by omega))

end ProjectiveSpace

/-- **Reduction.** Analytification preserving monomorphisms, Theorem B lifting over affine
opens and the local Čech exactness of the analytic twisting sheaves together give the analytic
twist epimorphism statement. -/
theorem projectiveSpaceAnalyticTwistEpi_of_cech
    (h1 : ComplexModuleAnalytificationPreservesMonoStatement)
    (h2 : ComplexAffineSectionLiftingStatement) (h3 : ProjectiveSpaceTwistCechExactStatement) :
    ProjectiveSpaceAnalyticTwistEpiStatement := by
  intro Y _ _ _ n G F p hG hF hp
  have := isLocallyNoetherian_complexProjectiveSpace Y n
  let S := ShortComplex.kernelSequence p
  have hS : S.ShortExact :=
    { exact := ShortComplex.kernelSequence_exact p
      mono_f := inferInstanceAs (Mono (kernel.ι p))
      epi_g := hp }
  have hK : (kernel p).IsCoherent := by
    have := hG
    have := hF
    exact AlgebraicGeometry.isCoherent_kernel p
  obtain ⟨k₀, hk₀⟩ := exists_isAnalyticCechExact Y n h1 h2 h3 0 (kernel p) hK
  refine ⟨k₀, fun k hk => ?_⟩
  have hsec := analyticTwistSections_exact Y n h1 hS k
  have hse' := shortExact_map_projectiveSpaceTwist Y n hS k
  have hsurj := isLocallySurjective_of_isLocallyCechExact
    ((analyticTwistSections Y n k).map S.f) ((analyticTwistSections Y n k).map S.g)
    (by rw [← Functor.map_comp, S.zero, Functor.map_zero]) (fun W => (hsec W).1)
    (fun W => (hsec W).2)
    ((complexModuleAnalytification (complexProjectiveSpace n Y)).obj _).isSheaf
    ((complexModuleAnalytification (complexProjectiveSpace n Y)).obj _).isSheaf
    (iSup_complexProjectiveSpaceStandardOpen n Y)
    (complexPointMap (complexProjectiveSpaceProjection n Y))
    (cechLiftsLocally_analyticSections Y n h2 _
      (isCoherent_projectiveSpaceTwist_obj Y n k _ hG)
      (isCoherent_projectiveSpaceTwist_obj Y n k _ hF) hse'.epi_g 0)
    (hk₀ k hk)
  exact Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ hsurj

end Langlands.Cohomology.ArtinComparison
