import Langlands.Analysis.SeveralComplex.CartanCube.HolChart
import Langlands.Analysis.SeveralComplex.CartanCube.LiftStep
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective

/-! # Transport of sheaves of modules along a holomorphic chart

For a holomorphic chart `c : HolChart P σ` and a sheaf of modules `M` over the sheaf of scalar
holomorphic functions on the complex points of `P`, `HolChart.T c M` is the sheaf of modules over
the holomorphic functions on `ℂ^σ` whose sections over `V` are the sections of `M` over the
corresponding open set `c.Φ V`, with scalars acting through `c.ρ V`.

* `HolChart.homT`: the transport of a morphism of sheaves of modules.
* `HolChart.locSurj_homT`: an epimorphism of sheaves of modules transports to a morphism which is
  locally surjective on sections over the chart domain. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace CategoryTheory Opposite
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry

/-- The sheaf of scalar holomorphic functions `complexHolomorphicRings P`, typed as a sheaf of
rings on the site of open sets of the complex points. -/
def holR (P : Over (Spec (.of ℂ))) :
    Sheaf (Opens.grothendieckTopology (complexPoints P)) RingCat.{0} :=
  complexHolomorphicRings P

namespace HolChart

variable {P : Over (Spec (.of ℂ))} {σ : Type} [Fintype σ] (c : HolChart P σ)

/-- `c.ρ V` as a ring morphism into the sections of the sheaf of rings
`holR P` over `c.Φ V`. -/
def ρR (V : Opens (σ → ℂ)) :
    (stdHol (σ → ℂ)).sec V →+* (holR P).obj.obj (op (c.Φ V)) :=
  (c.ρ V).toRingHom

lemma ρR_apply (V : Opens (σ → ℂ)) (f : (stdHol (σ → ℂ)).sec V) : c.ρR V f = c.ρ V f := rfl

variable (M : SheafOfModules.{0} (holR P))

/-- The sections of the transported sheaf over `V`: the sections of `M` over `c.Φ V`. -/
def TM (V : Opens (σ → ℂ)) : Type := M.val.obj (op (c.Φ V))

instance (V : Opens (σ → ℂ)) : AddCommGroup (c.TM M V) :=
  inferInstanceAs (AddCommGroup (M.val.obj (op (c.Φ V))))

instance (V : Opens (σ → ℂ)) : Module ((holR P).obj.obj (op (c.Φ V)))
    (c.TM M V) :=
  inferInstanceAs (Module _ (M.val.obj (op (c.Φ V))))

instance (V : Opens (σ → ℂ)) : Module ((stdHol (σ → ℂ)).sec V) (c.TM M V) :=
  Module.compHom _ (c.ρR V)

lemma smul_def {V : Opens (σ → ℂ)} (a : (stdHol (σ → ℂ)).sec V) (s : c.TM M V) :
    a • s = c.ρR V a • s := rfl

/-- The sheaf `M` as an abelian sheaf on the complex points. -/
def abSheaf : TopCat.Sheaf AddCommGrpCat.{0} (complexPoints P) := ⟨M.val.presheaf, M.isSheaf⟩

/-- Restriction of transported sections. -/
def resT {U V : Opens (σ → ℂ)} (h : V ≤ U) : c.TM M U →+ c.TM M V :=
  (M.val.restrictₛₗ (homOfLE (c.Φ_mono h)).op).toAddMonoidHom

lemma resT_apply {U V : Opens (σ → ℂ)} (h : V ≤ U) (s : c.TM M U) :
    c.resT M h s = M.val.map (homOfLE (c.Φ_mono h)).op s := rfl


/-- The transport of `M` to a sheaf of modules over the holomorphic functions on `ℂ^σ`. -/
def T : CSheaf (stdHol (σ → ℂ)) where
  M := c.TM M
  res h := c.resT M h
  res_smul h a s := M.val.map_smul (homOfLE (c.Φ_mono h)).op (c.ρR _ a) s
  res_self {U} h s := by
    have e : (homOfLE (c.Φ_mono h)).op = 𝟙 (op (c.Φ U)) := Subsingleton.elim _ _
    have e' := congrArg (fun φ => φ.hom s) (M.val.presheaf.map_id (op (c.Φ U)))
    exact (M.val.congr_map_apply e s).trans e'
  res_res h₁ h₂ s :=
    (M.val.map_comp_apply (homOfLE (c.Φ_mono h₁)).op (homOfLE (c.Φ_mono h₂)).op s).symm
  eq_zero_of_local := by
    intro U s hs
    choose V hVU hxV hV using hs
    let W : c.Φ U → Opens (complexPoints P) := fun y => c.Φ (V (c.invFun y.1) y.2.2)
    refine TopCat.Sheaf.eq_of_locally_eq' (abSheaf M) W (c.Φ U)
      (fun y => homOfLE (c.Φ_mono (hVU _ _))) (fun y hy => ?_) s 0 fun y => ?_
    · exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hy.1, hxV _ _⟩
    · change M.val.map _ s = M.val.map _ 0
      exact (hV (c.invFun y.1) y.2.2).trans
        (map_zero (M.val.map (homOfLE (c.Φ_mono (hVU (c.invFun y.1) y.2.2))).op).hom).symm
  glue := by
    intro U ι 𝒰 h𝒰 hcov s hs
    let W : ι → Opens (complexPoints P) := fun i => c.Φ (𝒰 i)
    have hcover : c.Φ U ≤ iSup W := fun y hy => by
      obtain ⟨i, hi⟩ := hcov _ hy.2
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hy.1, hi⟩
    have hcompat : TopCat.Presheaf.IsCompatible (abSheaf M).1 W s := by
      intro i j
      let fi := homOfLE (c.Φ_mono (inf_le_left : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 i))
      let fj := homOfLE (c.Φ_mono (inf_le_right : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 j))
      let g := homOfLE (c.Φ_inf_le (𝒰 i) (𝒰 j))
      have h : M.val.map g.op (M.val.map fi.op (s i)) = M.val.map g.op (M.val.map fj.op (s j)) :=
        congrArg (fun z => M.val.map g.op z) (hs i j)
      exact (M.val.map_comp_apply fi.op g.op (s i)).trans
        (h.trans (M.val.map_comp_apply fj.op g.op (s j)).symm)
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' (abSheaf M) W (c.Φ U)
      (fun i => homOfLE (c.Φ_mono (h𝒰 i))) hcover s hcompat
    exact ⟨t, ht⟩

lemma T_M (V : Opens (σ → ℂ)) : (c.T M).M V = M.val.obj (op (c.Φ V)) := rfl

lemma T_res_apply {U V : Opens (σ → ℂ)} (h : V ≤ U) (s : (c.T M).M U) :
    (c.T M).res h s = M.val.map (homOfLE (c.Φ_mono h)).op s := rfl

variable {M} {N : SheafOfModules.{0} (holR P)}

/-- The transport of a morphism of sheaves of modules. -/
def homT (p : M ⟶ N) : (c.T M).Hom (c.T N) where
  app V :=
    { toFun := fun s => (p.val.app (op (c.Φ V))).hom s
      map_add' := fun s t => (p.val.app (op (c.Φ V))).hom.map_add s t
      map_smul' := fun a s => by
        change (p.val.app (op (c.Φ V))).hom (c.ρR V a • (show c.TM M V from s)) =
          c.ρR V a • (p.val.app (op (c.Φ V))).hom s
        exact (p.val.app (op (c.Φ V))).hom.map_smul (c.ρR V a) s }
  naturality h s := (PresheafOfModules.naturality_apply p.val (homOfLE (c.Φ_mono h)).op s).symm

lemma homT_app (p : M ⟶ N) (V : Opens (σ → ℂ)) (s : (c.T M).M V) :
    (c.homT p).app V s = (p.val.app (op (c.Φ V))).hom s := rfl

/-- An epimorphism of sheaves of modules transports to a morphism which is locally surjective on
sections over open subsets of the chart domain. -/
theorem locSurj_homT (p : M ⟶ N) [Epi p] : LocSurj (c.homT p) c.Y := by
  intro V hV f x hx
  obtain ⟨S, hS, hSf⟩ :=
    Stacks.SheafOfModules.EpiMono.exists_covering_of_epi p (V := c.Φ V) f
  obtain ⟨W, g, hSg, hyW⟩ := hS (c.toFun x) (c.toFun_mem_Φ hx (hV hx))
  obtain ⟨t, ht⟩ := hSf g hSg
  have hle : c.Φ (V ⊓ c.Ψ W) ≤ W := (c.Φ_inf_Ψ_le V W).trans inf_le_left
  refine ⟨V ⊓ c.Ψ W, inf_le_left, ⟨hx, hV hx, hyW⟩, M.val.map (homOfLE hle).op t, ?_⟩
  have ht' : (p.val.app (op W)).hom t = N.val.map g.op f := ht
  have h1 := PresheafOfModules.naturality_apply p.val (homOfLE hle).op t
  have h2 := N.val.map_comp_apply g.op (homOfLE hle).op f
  exact h1.trans ((congrArg (fun z => N.val.map (homOfLE hle).op z) ht').trans h2.symm)

end HolChart

end Langlands.Analysis.SeveralComplex.CartanCube
