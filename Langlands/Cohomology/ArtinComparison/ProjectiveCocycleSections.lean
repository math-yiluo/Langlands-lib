import Langlands.Cohomology.ArtinComparison.ProjectiveCoherentGlobalSections
import Langlands.Cohomology.ArtinComparison.MatrixCocycleModules
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic

/-! # Holomorphic sections of algebraic vector bundles on projective complex schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Matrix

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- **Holomorphic sections of algebraic vector bundles on reduced projective complex schemes
are algebraic.** For a regular matrix cocycle `g` on an open cover `U` of a reduced projective
complex scheme, every family of holomorphic coordinate vectors `v a` on the complex points of
the charts that is compatible with `g` is the analytification of a family of regular
coordinate vectors. -/
def ProjectiveAlgebraicCocycleSectionsStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [IsReduced R.left], IsProjectiveMorphism R.hom → ∀ (ι : Type)
    (U : ι → R.left.Opens), ⨆ a, U a = ⊤ →
    ∀ (κ : ι → Type) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
      (g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)), IsRegularMatrixCocycle U g →
      ∀ v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a)),
        IsHolomorphicCocycleSection R U g v →
        ∃ w : ∀ a, κ a → Γ(R.left, U a), ∀ a k, complexAnalytification R (U a) (w a k) = v a k

namespace MatrixCocycle

variable {R : Over (Spec (.of ℂ))} {ι : Type} {U : ι → R.left.Opens} {κ : ι → Type}
  [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
  (g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)) (hg : IsRegularMatrixCocycle U g)

/-- The analytic frame of the analytified glued sheaf on the complex points of a chart. -/
abbrev anFrame (a : ι) :
    SheafOfModules.free (κ a) ≅ ((complexModuleAnalytification R).obj (sheaf g)).over
      (complexZariskiOpen R (U a)) :=
  LocalFrame.analyticFrame (frame g hg a)

/-- The frame changes of the analytic frames are the analytifications of the matrices `g`. -/
theorem anFrameChange {a b : ι} {V : R.left.Opens} (ha : V ≤ U a) (hb : V ≤ U b) :
    LocalFrame.frameChange (S := complexHolomorphicSheaf R) (anFrame g hg a) (anFrame g hg b)
        (complexZariskiOpen_mono R ha) (complexZariskiOpen_mono R hb) =
      ((g a b).map (res (le_inf ha hb))).map (complexAnalytification R V) := by
  rw [← LocalFrame.frameChange_analytic (frame g hg a) (frame g hg b) ha hb,
    frameChange_frame g hg (a := b) (b := a) ha hb]

end MatrixCocycle

theorem basis_repr_equivFun_symm_apply {A M ι : Type} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι] (e : Module.Basis ι A M) (x : ι → A) (k : ι) :
    e.repr (e.equivFun.symm x) k = x k := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self]

open MatrixCocycle LocalFrame in
/-- **Algebraicity of holomorphic cocycle sections from algebraicity of global sections.**
The holomorphic coordinate vectors glue to a global section of the analytification of the
vector bundle `sheaf g` glued from `g`; that section comes from an algebraic global section,
whose coordinates in the local frames are the required regular functions. -/
theorem projectiveAlgebraicCocycleSections_of_globalSections
    (hS : ProjectiveCoherentGlobalSectionsStatement) :
    ProjectiveAlgebraicCocycleSectionsStatement := by
  intro R _ hR ι U hU κ _ _ g hg v hv
  have : IsProper R.hom := isProper_of_isProjectiveMorphism _ hR
  have : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
  let G := sheaf g
  have hG : IsFiniteLocallyFreeModule G := isFiniteLocallyFreeModule_sheaf g hU hg
  have hqf := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation
    G hG.isFinitePresentation
  have hcoh : G.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isQuasicoherent_isFiniteType _ G _
      hqf.1 hqf.2
  let Gan := (complexModuleAnalytification R).obj G
  let unitG := (complexModuleAnalytificationAdjunction R).unit.app G
  let F : TopCat.Sheaf AddCommGrpCat.{0} (complexPoints R) := ⟨Gan.val.presheaf, Gan.isSheaf⟩
  let e (a : ι) := frameBasis (anFrame g hg a) (complexZariskiOpen_mono R (le_refl (U a)))
  let σ (a : ι) : Gan.val.obj (op (complexZariskiOpen R (U a))) := (e a).equivFun.symm (v a)
  have hσ (a : ι) {V : R.left.Opens} (hV : V ≤ U a) (k : κ a) :
      (frameBasis (anFrame g hg a) (complexZariskiOpen_mono R hV)).repr
          (Gan.val.map (homOfLE (complexZariskiOpen_mono R hV)).op (σ a)) k =
        complexHolomorphicRestrict (homOfLE (complexZariskiOpen_mono R hV)) (v a k) := by
    erw [frameBasis_repr_restrict (anFrame g hg a) (complexZariskiOpen_mono R (le_refl (U a)))
      (complexZariskiOpen_mono R hV) (σ a) k, basis_repr_equivFun_symm_apply]
    rfl
  have hcompat : TopCat.Presheaf.IsCompatible F.1 (fun a ↦ complexZariskiOpen R (U a)) σ := by
    intro a b
    change Gan.val.map (homOfLE (complexZariskiOpen_mono R (inf_le_left : U a ⊓ U b ≤ U a))).op
        (σ a) =
      Gan.val.map (homOfLE (complexZariskiOpen_mono R (inf_le_right : U a ⊓ U b ≤ U b))).op (σ b)
    let ea : Module.Basis (κ a)
        ((complexHolomorphicSheaf R).obj.obj (op (complexZariskiOpen R (U a ⊓ U b))))
        (Gan.val.obj (op (complexZariskiOpen R (U a ⊓ U b)))) :=
      frameBasis (anFrame g hg a) (complexZariskiOpen_mono R (inf_le_left : U a ⊓ U b ≤ U a))
    let eb : Module.Basis (κ b)
        ((complexHolomorphicSheaf R).obj.obj (op (complexZariskiOpen R (U a ⊓ U b))))
        (Gan.val.obj (op (complexZariskiOpen R (U a ⊓ U b)))) :=
      frameBasis (anFrame g hg b) (complexZariskiOpen_mono R (inf_le_right : U a ⊓ U b ≤ U b))
    let mb : Gan.val.obj (op (complexZariskiOpen R (U a ⊓ U b))) :=
      Gan.val.map (homOfLE (complexZariskiOpen_mono R (inf_le_right : U a ⊓ U b ≤ U b))).op (σ b)
    refine ea.ext_elem fun k ↦ ?_
    change _ = ea.repr mb k
    have hb := congrFun (Module.Basis.toMatrix_mulVec_repr (b := eb) (b' := ea) mb) k
    have hgab : (g a b).map (res (le_inf (inf_le_left : U a ⊓ U b ≤ U a) inf_le_right)) =
        g a b := Matrix.ext fun i j ↦ res_self' _ _
    have hchange : ea.toMatrix eb = (g a b).map (complexAnalytification R (U a ⊓ U b)) := by
      have h := anFrameChange g hg (inf_le_left : U a ⊓ U b ≤ U a) inf_le_right
      rw [hgab] at h
      exact h
    rw [← hb, hchange]
    have hrb : ⇑(eb.repr mb) =
        fun j ↦ complexHolomorphicRestrict
          (homOfLE (complexZariskiOpen_mono R (inf_le_right : U a ⊓ U b ≤ U b))) (v b j) :=
      funext fun j ↦ hσ b inf_le_right j
    erw [hσ a inf_le_left k, hrb]
    exact congrFun (hv a b) k
  have hcover : complexZariskiOpen R ⊤ ≤ ⨆ a, complexZariskiOpen R (U a) := by
    intro y _
    have hy : complexPointToScheme R y ∈ ⨆ a, U a := by
      rw [hU]
      trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' (fun a ↦ complexZariskiOpen R (U a))
    (complexZariskiOpen R ⊤) (fun a ↦ homOfLE (complexZariskiOpen_mono R le_top)) hcover σ
    hcompat
  obtain ⟨s, hs⟩ := (hS R hR G hcoh).2 t
  refine ⟨fun a k ↦ (frameBasis (frame g hg a) (le_refl (U a))).repr
    (G.val.map (homOfLE (le_top : U a ≤ ⊤)).op s) k, fun a k ↦ ?_⟩
  have hnat := PresheafOfModules.naturality_apply unitG.val (homOfLE (le_top : U a ≤ ⊤)).op s
  have hres : unitG.val.app (op (U a)) (G.val.map (homOfLE (le_top : U a ≤ ⊤)).op s) = σ a := by
    refine hnat.trans ?_
    erw [hs]
    exact ht a
  rw [← unit_frameBasis_repr (frame g hg a) (le_refl (U a))]
  erw [hres, basis_repr_equivFun_symm_apply]

end Langlands.Cohomology.ArtinComparison
