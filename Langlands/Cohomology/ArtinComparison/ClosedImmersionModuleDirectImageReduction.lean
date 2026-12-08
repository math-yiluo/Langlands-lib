import Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescentProof
import Langlands.Cohomology.ArtinComparison.ClosedImmersionModuleDirectImageComparison
import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGerms
import Langlands.Cohomology.ArtinComparison.ComplexClosedQuotient
import Langlands.Cohomology.ArtinComparison.ComplexModuleDirectImageUnit
import Langlands.Cohomology.ArtinComparison.PullbackOverOpens
import Langlands.Cohomology.ArtinComparison.SheafOfModulesSmulEnd

/-! # The closed-immersion comparison from the analytic Nullstellensatz -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Opposite Topology
open TopologicalSpace SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency.types false in
/-- If a regular function `b` on `U` annihilates every section of `N` over every open inside `U`,
then its analytification annihilates every section of the analytification of `N` over every
classical open inside the complex points of `U`. -/
theorem complexAnalytification_smul_eq_zero (P : Over (Spec (.of ℂ))) (N : P.left.Modules)
    (U : P.left.Opens) (b : Γ(P.left, U))
    (hN : ∀ (W : P.left.Opens) (hW : W ≤ U) (n : Γ(N, W)),
      P.left.presheaf.map (homOfLE hW).op b • n = 0)
    (V : Opens (complexPoints P)) (hV : V ≤ complexZariskiOpen P U)
    (m : ((complexModuleAnalytification P).obj N).val.obj (op V)) :
    (complexHolomorphicRings P).obj.map (homOfLE hV).op (complexAnalytification P U b) • m = 0 := by
  let φ := complexAnalytificationRingMap P
  let ψ := ringMapOverOpens φ U
  let Uan : Opens (complexPoints P) := complexZariskiOpen P U
  have := isRightAdjoint_pushforward_ringMapOverOpens φ U
  let hT := (Over.mkIdTerminal (X := U)).op
  let hT' := (Over.mkIdTerminal (X := Uan)).op
  have hS : ∀ (Y : (Over U)ᵒᵖ) (r s : (P.left.ringCatSheaf.over U).obj.obj Y), r * s = s * r :=
    fun Y r s => @mul_comm Γ(P.left, Y.unop.left) _ r s
  have hR : ∀ (Y : (Over Uan)ᵒᵖ) (r s : ((complexHolomorphicRings P).over Uan).obj.obj Y),
      r * s = s * r :=
    fun Y r s => @mul_comm (complexHolomorphicSections P Y.unop.left) _ r s
  have h0 : smulEnd hT hS (N.over U) b = 0 := by
    rw [smulEnd_eq_zero_iff]
    intro Y n
    exact hN Y.unop.left (leOfHom Y.unop.hom) n
  have h1 := pullback_smulEnd_eq_zero ψ hT hT' hS hR b (complexAnalytification P U b)
    (fun Y => by
      apply Subtype.ext
      funext z
      exact (complexLocalValue_res (leOfHom Y.unop.hom) b z.2).symm) (N.over U) h0
  have h2 := smulEnd_eq_zero_of_iso hT' hR ((pullbackOverOpensIso φ U).app N).symm _ h1
  exact (smulEnd_eq_zero_iff hT' hR _ _).mp h2 (op (Over.mk (homOfLE hV))) m

/-- A section of a sheaf of modules on a space that vanishes near every point is zero. -/
theorem sheafOfModules_eq_zero_of_locally {Z : TopCat.{0}} {R : Z.Sheaf RingCat.{0}}
    (M : SheafOfModules.{0} R) {V : Opens Z} (s : M.val.obj (op V))
    (h : ∀ y ∈ V, ∃ (W : Opens Z) (hWV : W ≤ V), y ∈ W ∧ M.val.map (homOfLE hWV).op s = 0) :
    s = 0 := by
  choose W hWV hyW hW using h
  let F : TopCat.Sheaf AddCommGrpCat.{0} Z := ⟨M.val.presheaf, M.isSheaf⟩
  refine TopCat.Sheaf.eq_of_locally_eq' F (fun y : V => W y.1 y.2) V
    (fun y => homOfLE (hWV y.1 y.2)) (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyW y hy⟩) s 0
    fun y => ?_
  refine (hW y.1 y.2).trans ?_
  exact (map_zero (F.1.map (homOfLE (hWV y.1 y.2)).op).hom).symm

/-- Assuming the analytic Nullstellensatz, a holomorphic function vanishing on the complex points
of a reduced closed subscheme annihilates the analytification of every module annihilated by
the ideal of that subscheme. -/
theorem complexAnalytification_smul_eq_zero_of_vanishingGerms
    (hNS : ClosedImmersionVanishingGermsStatement) {X P : Over (Spec (.of ℂ))} [IsReduced X.left]
    [LocallyOfFiniteType P.hom] (i : X ⟶ P) [IsClosedImmersion i.left] (N : P.left.Modules)
    (hN : ∀ (U : P.left.Opens) (a : Γ(P.left, U)), i.left.app U a = 0 →
      ∀ n : Γ(N, U), a • n = 0)
    (V : Opens (complexPoints P)) (a : (complexHolomorphicRings P).obj.obj (op V))
    (ha : complexHolomorphicSectionsPullback i V a = 0)
    (m : ((complexModuleAnalytification P).obj N).val.obj (op V)) : a • m = 0 := by
  let a' : complexHolomorphicSections P V := a
  apply sheafOfModules_eq_zero_of_locally
  intro y hy
  obtain ⟨g, hg, hga⟩ := a'.2 ⟨y, hy⟩
  have hvan : ∀ᶠ z in 𝓝 y, z ∈ Set.range (complexPointMap i) → g z = 0 := by
    filter_upwards [hga, V.isOpen.mem_nhds hy] with z hz hzV
    rintro ⟨x, rfl⟩
    rw [← hz hzV]
    exact congrFun (congrArg Subtype.val ha) ⟨x, hzV⟩
  obtain ⟨U, hyU, n, b, gs, hb, hgs, hsum⟩ := hNS X P i inferInstance g y hg hvan
  have hev : ∀ᶠ z in 𝓝 y, ((∀ hz : z ∈ V, a'.1 ⟨z, hz⟩ = g z) ∧
      g z = ∑ k, gs k z * complexLocalValue P U (b k) z) ∧ ∀ k, IsComplexAnalyticAt (gs k) z := by
    filter_upwards [hga, hsum, Filter.eventually_all.mpr fun k => (hgs k).eventually]
      with z h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨W₀, hW₀sub, hW₀o, hyW₀⟩ := mem_nhds_iff.mp (Filter.inter_mem
    (Filter.inter_mem hev (V.isOpen.mem_nhds hy))
    ((complexZariskiOpen P U).isOpen.mem_nhds hyU))
  let W : Opens (complexPoints P) := ⟨W₀, hW₀o⟩
  have hWV : W ≤ V := fun z hz => (hW₀sub hz).1.2
  have hWU : W ≤ complexZariskiOpen P U := fun z hz => (hW₀sub hz).2
  refine ⟨W, hWV, hyW₀, ?_⟩
  let ĝ : Fin n → (complexHolomorphicRings P).obj.obj (op W) := fun k =>
    (⟨fun z => gs k z.1, fun z => ⟨gs k, (hW₀sub z.2).1.1.2 k,
      Eventually.of_forall fun _ _ => rfl⟩⟩ : complexHolomorphicSections P W)
  let c : Fin n → (complexHolomorphicRings P).obj.obj (op W) := fun k =>
    (complexHolomorphicRings P).obj.map (homOfLE hWU).op (complexAnalytification P U (b k))
  have ha' : (complexHolomorphicRings P).obj.map (homOfLE hWV).op a = ∑ k, ĝ k * c k := by
    apply Subtype.ext
    funext z
    let ev : (complexHolomorphicRings P).obj.obj (op W) →+* ℂ :=
      { toFun := fun f => (show complexHolomorphicSections P W from f).1 z
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev ((complexHolomorphicRings P).obj.map (homOfLE hWV).op a) = ev (∑ k, ĝ k * c k)
    rw [map_sum]
    simp only [map_mul]
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := hW₀sub z.2
    exact (h1 (hWV z.2)).trans h2
  have hm : ∀ k, c k • ((complexModuleAnalytification P).obj N).val.map (homOfLE hWV).op m = 0 :=
    fun k => complexAnalytification_smul_eq_zero P N U (b k) (fun W' hW' n' => by
      refine hN W' _ ?_ n'
      have h := ConcreteCategory.congr_hom (i.left.naturality (homOfLE hW').op) (b k)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
      rw [h, hb k, map_zero]) W hWU _
  rw [PresheafOfModules.map_smul, ha', Finset.sum_smul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mul_smul]
  exact (congrArg (ĝ k • ·) (hm k)).trans (smul_zero _)

set_option backward.isDefEq.respectTransparency.types false in
/-- **The closed-immersion comparison from the analytic Nullstellensatz.** If holomorphic germs
vanishing on a reduced closed subscheme are generated by its ideal, then the direct-image
comparison is an isomorphism for every closed immersion `X ⟶ P` of complex schemes with `X`
reduced and `P` locally of finite type over `ℂ`. The proof uses no coherence hypothesis on the
module `F`; the theorem concludes the published statement, which is stated for coherent `F`. -/
theorem closedImmersionModuleDirectImageComparison_of_vanishingGerms
    (hNS : ClosedImmersionVanishingGermsStatement) :
    ClosedImmersionModuleDirectImageComparisonStatement := by
  intro X P _ _ i hi F _
  have := Stacks.ClosedImmersion.full_pushforward i.left
  have := Stacks.ClosedImmersion.faithful_pushforward i.left
  have := (fullyFaithfulComplexModulePushforward i).full
  have := (fullyFaithfulComplexModulePushforward i).faithful
  let N := (Scheme.Modules.pushforward i.left).obj F
  have hN : ∀ (U : P.left.Opens) (a : Γ(P.left, U)), i.left.app U a = 0 →
      ∀ n : Γ(N, U), a • n = 0 :=
    (Stacks.ClosedImmersion.pushforward_essImage_iff i.left N).mp
      ((Scheme.Modules.pushforward i.left).obj_mem_essImage F)
  have hess : (complexModulePushforward i).essImage ((complexModuleAnalytification P).obj N) :=
    ((complexClosedQuotient i).modulePushforward_essImage_iff _).mpr fun V a ha m =>
      complexAnalytification_smul_eq_zero_of_vanishingGerms hNS i N hN V a ha m
  have : IsIso ((complexModulePullbackPushforwardAdjunction i).unit.app
      ((complexModuleAnalytification P).obj N)) :=
    ((complexModulePullbackPushforwardAdjunction i).isIso_unit_app_iff_mem_essImage).mpr hess
  exact isIso_complexModuleDirectImageComparison_app i F

end Langlands.Cohomology.ArtinComparison
