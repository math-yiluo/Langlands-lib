/-
The proof of `AlgebraicGeometry.Scheme.GaloisCover.isIso_sigmaDesc_graphOver` is adapted from the
proof of `AlgebraicGeometry.Scheme.GaloisCover.graphEvaluation_injective` in weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/ConstructibleSheaf/TorsorGraphEvaluation.lean`,
Copyright (c) 2026 Bin Wu, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 1 December 2026: the decomposition of `W ×_V c.P` into the translates
of the graph of a morphism `W.left ⟶ c.P` over `V`, which that proof establishes inside an
injectivity statement, is extracted as a lemma on its own, for a morphism of schemes instead of a
morphism of étale `V`-schemes.

The proofs of `AlgebraicGeometry.Scheme.GaloisCover.exists_eq_comp_smul` and
`AlgebraicGeometry.Scheme.GaloisCover.eq_of_comp_smul_eq` are adapted from the proofs of
`AlgebraicGeometry.Scheme.GaloisCover.exists_fiber_map_smulHom` and
`AlgebraicGeometry.Scheme.GaloisCover.eq_of_fiber_map_smulHom_eq` in weil-conjectures at the same
commit, file `WeilConjectures/AlgebraicGeometry/FundamentalGroup/GaloisCoverConnected.lean`,
Copyright (c) 2026 Claude, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 1 December 2026: the points of the fibre functor of the Galois category
of finite étale schemes at a geometric point `Spec Ω ⟶ Y`, `Ω` separably closed, are replaced by
morphisms `T ⟶ c.P` from an arbitrary scheme `T` (with exactly one point for the existence,
nonempty for the uniqueness), and the group `G : Type (u + 1)` of the cover is `ULift P` for a
group `P : Type u`.
-/
import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.GaloisCoverModuleFiber
import Langlands.Correspondence.Laumon.TorsionCyclicGaloisCoverSteps
import Langlands.Correspondence.Laumon.TorsionBoundaryConjugation
import Langlands.Correspondence.Laumon.GaloisCoverEquivariantSheaf
import WeilConjectures.Mathlib.CategoryTheory.Extensive

/-!
# The local Galois module of the sheaf attached to a representation through a Galois cover

Let `c` be a finite étale Galois cover of a scheme `V` with finite group `P`, `N` a
representation of `P` over a commutative ring `R`, and `F_N` the étale sheaf of `R`-modules on `V`
attached to `N` by `c` (`Scheme.GaloisCover.associatedModuleFunctorOver`): the sheafification of
the presheaf `c.equivariantModulePresheafOver R N` of `P`-equivariant locally constant maps
`W ×_V c.P → N`, which is already a sheaf (`associatedModuleFunctorOverObjIso`). This module
computes the stalks of `F_N` at geometric points and the action of the automorphisms of a
geometric point on them, and proves `Langlands.Henniart.Laumon.GaloisCoverBoundaryModuleStatement`.

* `isIso_sigmaDesc_graphOver`: for a morphism `f : W → c.P` over `V`, the translates `g • Γ_f`,
  `g ∈ P`, of the graph of `f` decompose `W ×_V c.P` as a disjoint union of copies of `W`
  (`exists_sectionAction_graphOver_apply_eq`, `eq_of_sectionAction_graphOver_apply_eq`,
  `isOpen_range_graphOver_sectionAction`).
* By `exists_eq_comp_smul` and `eq_of_comp_smul_eq`, any two lifts of `Spec Ω → V` to `c.P`
  differ by a unique deck transformation. The action is simply transitive when a lift exists.
  For separably closed `Ω`, surjectivity and étaleness of `c.π` give a lift.
* `fiberEval`: for a separably closed field `Ω`, a geometric point `s : Spec Ω → V` and a point
  `x : Spec Ω → c.P` above it, evaluation at the points `(v, x)` of `W ×_V c.P` is a map from the
  stalk at `s` of the presheaf of equivariant sections to `N`; it is bijective
  (`fiberEval_injective`, `fiberEval_surjective`).
* `fiberEval_presheafFiber_pointSmallEtalePrecompHom`: if an endomorphism `a` of `Spec Ω` over
  `s` and `g ∈ P` satisfy `a ≫ x ≫ g = x`, the map of stalks given by `a` corresponds under
  `fiberEval` to the action of `g` on `N`.
* `Langlands.Henniart.Laumon.galoisCoverBoundaryModule`: the proof of
  `GaloisCoverBoundaryModuleStatement`. For a point `x : Spec K(C)^sep → c.P` above the geometric
  point `Spec K(C)^sep → Spec K_𝔮 → U`, `ψ(σ)` is the element `g ∈ Q` with
  `Spec σ⁻¹ ≫ x = x ≫ c.smul g`; in terms of the left actions `σ · x = Spec σ ≫ x` and
  `g · x = x ≫ c.smul g` on the fibre, if `σ · x = g_σ · x` then `ψ(σ) = g_σ⁻¹`.

These are the facts on the sheaves attached to a Galois cover that Raynaud uses to compute
Swan conductors from the ramification of the cover (Raynaud 1965, §4, pp. 134–137).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.GaloisCover

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)

section Graph

variable (W : V.Etale) {f : W.left ⟶ c.P} (hf : f ≫ c.π = W.hom)

/-- The graph `W → W ×_V c.P` of a morphism `f : W → c.P` over `V`. -/
def graphOver : W.left ⟶ c.sectionSpace W :=
  pullback.lift (𝟙 W.left) f (by rw [Category.id_comp, hf])

/-- The first component of the graph of `f` is the identity of `W`. -/
@[reassoc (attr := simp)]
lemma graphOver_fst : c.graphOver W hf ≫ pullback.fst W.hom c.π = 𝟙 W.left :=
  pullback.lift_fst _ _ _

/-- The second component of the graph of `f` is `f`. -/
@[reassoc (attr := simp)]
lemma graphOver_snd : c.graphOver W hf ≫ pullback.snd W.hom c.π = f :=
  pullback.lift_snd _ _ _

/-- The translates `g • Γ_f` of the graph of `f`, `g ∈ P`, decompose `W ×_V c.P`: the morphism
`∐_{g ∈ P} W → W ×_V c.P` whose `g`-th component is the graph followed by the action of `g` is an
isomorphism. -/
lemma isIso_sigmaDesc_graphOver :
    IsIso (Sigma.desc fun g : ULift.{u + 1} P ↦ c.graphOver W hf ≫ c.sectionAction W g.down) := by
  let D := Sigma.desc fun g : ULift.{u + 1} P ↦
    pullback.lift (f := c.π) (g := c.π) (c.smul g) (𝟙 c.P) (by simp [c.smul_π])
  have : IsIso D := c.isIso_sigmaDesc
  let E := Sigma.desc fun g : ULift.{u + 1} P ↦
    pullback.lift (f := c.π) (g := c.π) (𝟙 c.P) (c.smul g) (by simp [c.smul_π])
  have hE : E = D ≫ (pullbackSymmetry c.π c.π).hom := by
    apply Sigma.hom_ext
    intro g
    apply pullback.hom_ext <;> simp [E, D]
  have : IsIso E := by rw [hE]; infer_instance
  have : IsIso (Sigma.desc fun g : ULift.{u + 1} P ↦
      pullback.lift (f := f ≫ c.π) (g := c.π) (𝟙 W.left) (f ≫ c.smul g)
        (by simp [c.smul_π])) :=
    FinitaryPreExtensive.isIso_sigmaDesc_lift_comp c.π c.smul c.smul_π f
  have hST : (Sigma.desc fun g : ULift.{u + 1} P ↦ c.graphOver W hf ≫ c.sectionAction W g.down) =
      (Sigma.desc fun g : ULift.{u + 1} P ↦
        pullback.lift (f := f ≫ c.π) (g := c.π) (𝟙 W.left) (f ≫ c.smul g)
          (by simp [c.smul_π])) ≫ (pullback.congrHom hf rfl).hom := by
    apply Sigma.hom_ext
    intro g
    apply pullback.hom_ext <;> simp [graphOver, sectionAction, pullback.congrHom]
  rw [hST]
  infer_instance

/-- Every point of `W ×_V c.P` lies on a translate `g • Γ_f` of the graph of `f`. -/
lemma exists_sectionAction_graphOver_apply_eq (p : c.sectionSpace W) :
    ∃ (g : P) (w : W.left), c.sectionAction W g (c.graphOver W hf w) = p := by
  let S := Sigma.desc fun g : ULift.{u + 1} P ↦ c.graphOver W hf ≫ c.sectionAction W g.down
  have : IsIso S := c.isIso_sigmaDesc_graphOver W hf
  have hs : Function.Surjective S := Surjective.surj (f := S)
  obtain ⟨z, hz⟩ := hs p
  obtain ⟨g, w, hwz⟩ := (sigmaOpenCover fun _ : ULift.{u + 1} P ↦ W.left).exists_eq z
  refine ⟨g.down, w, ?_⟩
  have ht := congrArg (fun k ↦ S k) hwz
  have hi : Sigma.ι (fun _ : ULift.{u + 1} P ↦ W.left) g ≫ S =
      c.graphOver W hf ≫ c.sectionAction W g.down := by simp [S]
  rw [← Scheme.Hom.comp_apply, ← hi, Scheme.Hom.comp_apply]
  exact ht.trans hz

/-- The translates `g • Γ_f` of the graph of `f` are disjoint. -/
lemma eq_of_sectionAction_graphOver_apply_eq {g g' : P} {w w' : W.left}
    (h : c.sectionAction W g (c.graphOver W hf w) = c.sectionAction W g' (c.graphOver W hf w')) :
    g = g' := by
  let S := Sigma.desc fun g : ULift.{u + 1} P ↦ c.graphOver W hf ≫ c.sectionAction W g.down
  have : IsIso S := c.isIso_sigmaDesc_graphOver W hf
  have hS (g : ULift.{u + 1} P) (w : W.left) :
      S (Sigma.ι (fun _ : ULift.{u + 1} P ↦ W.left) g w) =
        c.sectionAction W g.down (c.graphOver W hf w) := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, Scheme.Hom.comp_apply]
  have h1 : Sigma.ι (fun _ : ULift.{u + 1} P ↦ W.left) ⟨g⟩ w =
      Sigma.ι (fun _ : ULift.{u + 1} P ↦ W.left) ⟨g'⟩ w' := by
    apply S.homeomorph.injective
    rw [Scheme.Hom.homeomorph_apply, Scheme.Hom.homeomorph_apply, hS, hS]
    exact h
  have := (sigmaι_eq_iff (fun _ : ULift.{u + 1} P ↦ W.left) _ _ _ _).mp h1
  exact congrArg ULift.down (congrArg Sigma.fst this)

/-- Each translate `g • Γ_f` of the graph of `f` is open in `W ×_V c.P`. -/
lemma isOpen_range_graphOver_sectionAction (g : P) :
    IsOpen (Set.range (c.graphOver W hf ≫ c.sectionAction W g)) := by
  let S := Sigma.desc fun g : ULift.{u + 1} P ↦ c.graphOver W hf ≫ c.sectionAction W g.down
  have : IsIso S := c.isIso_sigmaDesc_graphOver W hf
  have : IsOpenImmersion (Sigma.ι (fun _ : ULift.{u + 1} P ↦ W.left) ⟨g⟩) :=
    (sigmaOpenCover fun _ : ULift.{u + 1} P ↦ W.left).map_prop
      ((⟨g⟩ : ULift.{u + 1} P) : (sigmaOpenCover fun _ : ULift.{u + 1} P ↦ W.left).I₀)
  have h : c.graphOver W hf ≫ c.sectionAction W g =
      Sigma.ι (fun _ : ULift.{u + 1} P ↦ W.left) ⟨g⟩ ≫ S := by
    simp [S]
  rw [h]
  exact (Sigma.ι (fun _ : ULift.{u + 1} P ↦ W.left) ⟨g⟩ ≫ S).isOpenEmbedding.isOpen_range

end Graph

section Torsor

variable {T : Scheme.{u}}

/-- Two morphisms `x, y : T → c.P` from a scheme with exactly one point that agree after
the projection differ by the action of an element of `P`. -/
lemma exists_eq_comp_smul [Subsingleton T] [Nonempty T] (x y : T ⟶ c.P) (h : y ≫ c.π = x ≫ c.π) :
    ∃ g : P, y = x ≫ c.smul ⟨g⟩ := by
  have := c.isIso_sigmaDesc
  let D := Sigma.desc fun g : ULift.{u + 1} P ↦
    pullback.lift (f := c.π) (g := c.π) (c.smul g) (𝟙 c.P)
      (by rw [c.smul_π, Category.id_comp])
  let z : T ⟶ Limits.pullback c.π c.π := pullback.lift y x h
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  let w := z ≫ inv D
  obtain ⟨g, p, hp⟩ : ∃ (g : ULift.{u + 1} P) (p : c.P),
      Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) g p = w t :=
    (sigmaOpenCover fun _ : ULift.{u + 1} P ↦ c.P).exists_eq (w t)
  have hrange : Set.range w ⊆ Set.range (Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) g) := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a t]
    exact ⟨p, hp⟩
  have : IsOpenImmersion (Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) g) :=
    (sigmaOpenCover fun _ : ULift.{u + 1} P ↦ c.P).map_prop
      (g : (sigmaOpenCover fun _ : ULift.{u + 1} P ↦ c.P).I₀)
  obtain ⟨l, hl⟩ : ∃ l, l ≫ Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) g = w :=
    ⟨_, IsOpenImmersion.lift_fac _ _ hrange⟩
  have h1 : l ≫ pullback.lift (f := c.π) (g := c.π) (c.smul g) (𝟙 c.P)
      (by rw [c.smul_π, Category.id_comp]) = z := by
    rw [← Sigma.ι_comp_desc (fun g : ULift.{u + 1} P ↦
      pullback.lift (f := c.π) (g := c.π) (c.smul g) (𝟙 c.P)
        (by rw [c.smul_π, Category.id_comp])) g, ← Category.assoc, hl]
    simp [w, D]
  have hfst := congrArg (· ≫ pullback.fst c.π c.π) h1
  have hsnd := congrArg (· ≫ pullback.snd c.π c.π) h1
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id, z]
    at hfst hsnd
  exact ⟨g.down, by rw [← hsnd]; exact hfst.symm⟩

/-- `P` acts freely on the points of `c.P`: if `x ≫ g = x ≫ h` for a morphism `x : T → c.P` from
a nonempty scheme, then `g = h`. -/
lemma eq_of_comp_smul_eq [Nonempty T] (x : T ⟶ c.P) {g h : P}
    (hgh : x ≫ c.smul ⟨g⟩ = x ≫ c.smul ⟨h⟩) : g = h := by
  have := c.isIso_sigmaDesc
  have h2 : x ≫ Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) ⟨g⟩ =
      x ≫ Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) ⟨h⟩ := by
    rw [← cancel_mono (Sigma.desc fun g : ULift.{u + 1} P ↦
      pullback.lift (f := c.π) (g := c.π) (c.smul g) (𝟙 c.P)
      (by rw [c.smul_π, Category.id_comp]))]
    apply pullback.hom_ext <;>
      simp only [Category.assoc, Sigma.ι_comp_desc_assoc, pullback.lift_fst, pullback.lift_snd,
        Category.comp_id, hgh]
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  have h3 := congrArg (fun f ↦ f t) h2
  simp only [Scheme.Hom.comp_apply] at h3
  have := (sigmaι_eq_iff (fun _ : ULift.{u + 1} P ↦ c.P) _ _ _ _).mp h3
  exact congrArg ULift.down (congrArg Sigma.fst this)

end Torsor

section Fiber

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ V}
  {x : Spec (.of Ω) ⟶ c.P} (hx : x ≫ c.π = s)

/-- The points `sectionPoint x hx W v` are compatible with the maps `W ×_V c.P → W' ×_V c.P` induced by
morphisms `W → W'` of étale `V`-schemes. -/
lemma fiberPoint_sectionRestriction {W W' : V.Etale} (f : W ⟶ W')
    (v : (pointSmallEtale s).fiber.obj W) :
    c.sectionPoint x hx W v ≫ c.sectionRestriction f =
      c.sectionPoint x hx W' ((pointSmallEtale s).fiber.map f v) := by
  apply pullback.hom_ext
  · simp [sectionPoint, sectionRestriction]
  · simp [sectionPoint, sectionRestriction]

variable (R : Type (u + 1)) [CommRing R] (N : Rep.{u + 1} R P)

omit [IsSepClosed Ω] in
/-- Equivariance of a section of the presheaf of equivariant sections, in terms of
`sectionAction`. -/
lemma val_sectionAction {W : V.Etale} (z : c.equivariantSectionsOver R N W) (g : P)
    (p : c.sectionSpace W) : z.val (c.sectionAction W g p) = N.ρ g (z.val p) :=
  z.property g p

/-- `fiberEval` sends the germ at `v` of an equivariant section `z` over `W` to the value of `z`
at `sectionPoint x hx W v`. -/
lemma fiberEval_toPresheafFiber_apply (W : V.Etale) (v : (pointSmallEtale s).fiber.obj W)
    (z : c.equivariantSectionsOver R N W) :
    (c.fiberEval x hx R N).hom
        ((pointSmallEtale s).toPresheafFiber W v (c.equivariantModulePresheafOver R N) z) =
      z.val (c.sectionPoint x hx W v default) := by
  change ((pointSmallEtale s).toPresheafFiber W v _ ≫ c.fiberEval x hx R N) z = _
  rw [toPresheafFiber_fiberEval]
  rfl

/-- **The stalk evaluation is injective.** If `z ∈ F_N(W)` vanishes at `sectionPoint x hx W v`, it
vanishes on the open subscheme `O ⊆ W ×_V c.P` where it is zero; `O` is an étale `V`-scheme
through `O → W`, containing a point over `v`, and the restriction of `z` to `O ×_V c.P` is zero:
every point of `O ×_V c.P` is a translate `g • (o, o)` of a point of the graph of the
projection `O → c.P`, and `z (g • (o, o)) = g • z (o) = 0`. -/
lemma fiberEval_injective : Function.Injective (c.fiberEval x hx R N).hom := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨W, v, z, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective q
  rw [fiberEval_toPresheafFiber_apply] at hq
  have hW : Etale W.hom := W.prop
  let O : (c.sectionSpace W).Opens :=
    ⟨{p | z.val p = 0}, z.val.isLocallyConstant.isOpen_fiber 0⟩
  let Y : V.Etale := Etale.mk (O.ι ≫ pullback.fst W.hom c.π ≫ W.hom)
  let f : Y ⟶ W := MorphismProperty.Over.homMk (O.ι ≫ pullback.fst W.hom c.π) (by
    simp [Y]) trivial
  have hrange : Set.range (c.sectionPoint x hx W v) ⊆ Set.range O.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim a default]
    exact hq
  let y : (pointSmallEtale s).fiber.obj Y :=
    Over.homMk (IsOpenImmersion.lift O.ι (c.sectionPoint x hx W v) hrange) (by
      change IsOpenImmersion.lift O.ι (c.sectionPoint x hx W v) hrange ≫
        O.ι ≫ pullback.fst W.hom c.π ≫ W.hom = s
      rw [IsOpenImmersion.lift_fac_assoc, sectionPoint_fst_assoc]
      exact Over.w v)
  have hy : (pointSmallEtale s).fiber.map f y = v := by
    apply Over.OverMorphism.ext
    change IsOpenImmersion.lift O.ι (c.sectionPoint x hx W v) hrange ≫ O.ι ≫ pullback.fst W.hom c.π =
      v.left
    rw [IsOpenImmersion.lift_fac_assoc, sectionPoint_fst]
  have hF : (O.ι ≫ pullback.snd W.hom c.π) ≫ c.π = Y.hom := by
    change (O.ι ≫ pullback.snd W.hom c.π) ≫ c.π = O.ι ≫ pullback.fst W.hom c.π ≫ W.hom
    rw [Category.assoc, ← pullback.condition]
  have hgraph : c.graphOver Y hF ≫ c.sectionRestriction f = O.ι := by
    apply pullback.hom_ext
    · simp [sectionRestriction, f]
    · simp [sectionRestriction]
  have hzero : (c.equivariantModulePresheafOver R N).map f.op z = 0 := by
    apply Subtype.ext
    ext p
    obtain ⟨g, o, rfl⟩ := c.exists_sectionAction_graphOver_apply_eq Y hF p
    change z.val (c.sectionRestriction f (c.sectionAction Y g (c.graphOver Y hF o))) = 0
    rw [← Scheme.Hom.comp_apply, sectionAction_comp_sectionRestriction,
      Scheme.Hom.comp_apply, c.val_sectionAction R N z g, ← Scheme.Hom.comp_apply, hgraph]
    have ho : z.val (O.ι o) = 0 := (O.ι_apply o).symm ▸ o.2
    exact (congrArg (N.ρ g) ho).trans (map_zero _)
  rw [← map_zero ((pointSmallEtale s).toPresheafFiber W v
    (c.equivariantModulePresheafOver R N)).hom]
  rw [(pointSmallEtale s).toPresheafFiber_eq_iff']
  exact ⟨Y, f, y, hy, by rw [hzero, map_zero]⟩

/-- **The action of an automorphism of the geometric point on the stalk.** Let `a` be an
endomorphism of `Spec Ω` over `s` and `g ∈ P` with `a ≫ x ≫ g = x`. The map of stalks given by
`a` becomes, after evaluation at the points `sectionPoint x hx W v`, the action of `g` on `N`. -/
lemma fiberEval_presheafFiber_pointSmallEtalePrecompHom (a : Spec (.of Ω) ⟶ Spec (.of Ω))
    (ha : a ≫ s = s) (g : P) (hg : a ≫ x ≫ c.smul ⟨g⟩ = x)
    (q : ToType ((pointSmallEtale s).presheafFiber.obj (c.equivariantModulePresheafOver R N))) :
    (c.fiberEval x hx R N).hom ((GrothendieckTopology.Point.Hom.presheafFiber
        (pointSmallEtalePrecompHom a ha)).app (c.equivariantModulePresheafOver R N) q) =
      N.ρ g ((c.fiberEval x hx R N).hom q) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨W, v, z, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective q
  rw [presheafFiber_pointSmallEtalePrecompHom_apply, fiberEval_toPresheafFiber_apply,
    fiberEval_toPresheafFiber_apply]
  have hpt : c.sectionPoint x hx W ((pointSmallEtalePrecompHom a ha).hom.app W v) =
      a ≫ c.sectionPoint x hx W v ≫ c.sectionAction W g := by
    apply pullback.hom_ext
    · simp [sectionPoint, sectionAction]
    · simp only [sectionPoint, sectionAction, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      exact hg.symm
  rw [hpt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Subsingleton.elim (a default) default]
  exact c.val_sectionAction R N z g _

end Fiber

end AlgebraicGeometry.Scheme.GaloisCover

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry Scheme

set_option synthInstance.maxHeartbeats 400000 in
/-- **The local Galois module of the sheaf attached to a representation.** Let `C` be an integral
scheme, `U`, `W` nonempty opens of `C`, `𝔮` an ideal of the integral closure of `Γ(C, W)` in
`K(C)^sep`, `K_𝔮 = placeDecompositionField C W 𝔮` the fixed field of the stabilizer of `𝔮`, and
`c` a finite étale Galois cover of `U` with finite group `Q`. Choose a point
`x : Spec K(C)^sep → c.P` above the geometric point `s : Spec K(C)^sep → Spec K_𝔮 → U`.
Such a lift exists by separable closedness of `K(C)^sep` and because `c.π` is étale and
surjective. Let `ψ(σ)`, for `σ ∈ Gal(K(C)^sep / K_𝔮)`, be the
unique `g ∈ Q` with `Spec σ⁻¹ ≫ x = x ≫ c.smul g`; `ψ` is a homomorphism. For every field `Λ` and
representation `N` of `Q` over `Λ`, the local Galois module of the sheaf `F_N` attached to `N` is
the stalk of `F_N` at `s` (`galoisFiberUpperStarIso`). For pointed étale neighbourhoods `(T, v)`
of `s` over `U`, evaluation at `(v, x)` in `T ×_U c.P` identifies that stalk with `N` (`fiberEval`).
The element `σ` acts on the stalk through the automorphism
`Spec σ` of `s` (`galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom`), hence on `N` as
`N.ρ (ψ σ)` (`fiberEval_presheafFiber_pointSmallEtalePrecompHom`). Nothing is used about `𝔮`
or `K_𝔮` beyond the definition of the geometric point `s`. -/
theorem galoisCoverBoundaryModule : GaloisCoverBoundaryModuleStatement.{u} := by
  intro C _ U _ W _ 𝔮 Q _ _ c
  let Ω := SeparableClosure C.functionField
  let L := placeDecompositionField C W 𝔮
  let h : Spec (.of L) ⟶ U := henselianPoint C U W 𝔮
  let s : Spec (.of Ω) ⟶ U := specAlgebraMap L Ω ≫ h
  have : Etale c.π := c.etale
  obtain ⟨y, hy⟩ := c.surjective.surj (s default)
  obtain ⟨x, hx, -⟩ := exists_fac_of_etale_of_isSepClosed c.π s y (by simpa using hy)
  have hex (σ : Gal(Ω/L)) : ∃ g : Q, (galoisOverHom σ⁻¹).left ≫ x = x ≫ c.smul ⟨g⟩ :=
    c.exists_eq_comp_smul x _ (by
      rw [Category.assoc, hx]
      exact galoisOverHom_left_comp h σ⁻¹)
  choose γ hγ using hex
  have hone : c.smul ⟨1⟩ = 𝟙 c.P := c.one_smul
  have hmul (g g' : Q) : c.smul ⟨g * g'⟩ = c.smul ⟨g'⟩ ≫ c.smul ⟨g⟩ := c.mul_smul ⟨g⟩ ⟨g'⟩
  let ψ : Gal(Ω/L) →* Q :=
    { toFun := γ
      map_one' := by
        apply c.eq_of_comp_smul_eq x
        rw [← hγ, inv_one, galoisOverHom_one, Over.id_left, Category.id_comp, hone,
          Category.comp_id]
      map_mul' := fun σ τ ↦ by
        apply c.eq_of_comp_smul_eq x
        rw [← hγ, mul_inv_rev, galoisOverHom_mul, Over.comp_left, Category.assoc, hγ,
          ← Category.assoc, hγ, Category.assoc, hmul] }
  refine ⟨ψ, fun Λ _ N ↦ ?_⟩
  let F := (c.associatedModuleFunctorOver Λ).obj N
  let E := galoisFiberUpperStarIso Λ Ω h F
  let I := (pointSmallEtale s).sheafFiber.mapIso (c.associatedModuleFunctorOverObjIso Λ N).symm
  let S := c.fiberEval x hx Λ N
  have hbij : Function.Bijective S.hom :=
    ⟨c.fiberEval_injective hx Λ N, c.fiberEval_surjective x hx Λ N⟩
  let e : (torsionBoundaryModule Λ F 𝔮).V ≃+ N.V :=
    E.addCommGroupIsoToAddEquiv.trans
      (I.toLinearEquiv.trans (LinearEquiv.ofBijective S.hom hbij)).toAddEquiv
  have he (p : ToType ((pointSmallEtale s).presheafFiber.obj F.obj)) :
      e (E.inv p) = S.hom (((pointSmallEtale s).presheafFiber.map
        (c.associatedModuleFunctorOverObjIso Λ N).inv.hom).hom p) := by
    change S.hom (I.hom (E.hom (E.inv p))) = _
    rw [Iso.inv_hom_id_apply]
    rfl
  refine ⟨e, fun σ m ↦ ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, E.inv p = m := ⟨E.hom m, Iso.hom_inv_id_apply _ _⟩
  have hact : ((torsionBoundaryModule Λ F 𝔮).ρ σ).asHom.hom (E.inv p) =
      E.inv ((GrothendieckTopology.Point.Hom.presheafFiber
        (pointSmallEtalePrecompHom _ (galoisOverHom_left_comp h σ))).app F.obj p) :=
    (galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom Λ Ω h F σ p).symm
  have hnat := ConcreteCategory.congr_hom ((GrothendieckTopology.Point.Hom.presheafFiber
    (pointSmallEtalePrecompHom _ (galoisOverHom_left_comp h σ))).naturality
      (c.associatedModuleFunctorOverObjIso Λ N).inv.hom) p
  simp only [ConcreteCategory.comp_apply] at hnat
  have hg : (galoisOverHom σ).left ≫ x ≫ c.smul ⟨ψ σ⟩ = x := by
    change (galoisOverHom σ).left ≫ x ≫ c.smul ⟨γ σ⟩ = x
    rw [← hγ σ, ← Category.assoc, ← Over.comp_left, ← galoisOverHom_mul, mul_inv_cancel,
      galoisOverHom_one, Over.id_left, Category.id_comp]
  rw [hact, he, he, ← hnat]
  exact c.fiberEval_presheafFiber_pointSmallEtalePrecompHom hx Λ N _ _ (ψ σ) hg _

end Langlands.Henniart.Laumon
