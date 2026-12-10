import Langlands.Analysis.SeveralComplex.CartanCube.StdHol
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification

/-! # Holomorphic charts on the complex points of a complex scheme

A `HolChart P σ` identifies an open set `Y ⊆ ℂ^σ` with an open set `range` of the complex points
of `P` by mutually inverse continuous maps, such that holomorphy on `range` (in the sense of
`IsComplexAnalyticAt`) corresponds to complex analyticity on `Y`.

* `HolChart.Φ V`: the open set of complex points corresponding to `V ∩ Y`.
* `HolChart.Ψ W`: the open set of `Y` corresponding to `W ∩ range`.
* `HolChart.ρ V`: transport of holomorphic functions on `V` to holomorphic functions on `Φ V`, a
  morphism of `ℂ`-algebras; `HolChart.ρInv V hV` is its inverse when `V ⊆ Y`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace Set Filter _root_.Topology
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry CategoryTheory

/-- A holomorphic chart: an open set `Y ⊆ ℂ^σ` and an open set `range` of complex points of `P`,
identified by mutually inverse continuous maps that preserve holomorphy in both directions. -/
structure HolChart (P : Over (Spec (.of ℂ))) (σ : Type) [Fintype σ] where
  /-- The open set of `ℂ^σ`. -/
  Y : Opens (σ → ℂ)
  /-- The open set of complex points. -/
  range : Opens (complexPoints P)
  /-- The chart map from `ℂ^σ` to the complex points. -/
  toFun : (σ → ℂ) → complexPoints P
  /-- The coordinate map from the complex points to `ℂ^σ`. -/
  invFun : complexPoints P → (σ → ℂ)
  toFun_mem : ∀ x ∈ Y, toFun x ∈ range
  invFun_mem : ∀ y ∈ range, invFun y ∈ Y
  left_inv : ∀ x ∈ Y, invFun (toFun x) = x
  right_inv : ∀ y ∈ range, toFun (invFun y) = y
  continuousOn_toFun : ContinuousOn toFun Y
  continuousOn_invFun : ContinuousOn invFun range
  /-- A function analytic in the coordinates is holomorphic on the complex points. -/
  isComplexAnalyticAt_comp : ∀ y ∈ range, ∀ f : (σ → ℂ) → ℂ, AnalyticAt ℂ f (invFun y) →
    IsComplexAnalyticAt (f ∘ invFun) y
  /-- A holomorphic function on the complex points is analytic in the coordinates. -/
  analyticAt_comp : ∀ x ∈ Y, ∀ g : complexPoints P → ℂ, IsComplexAnalyticAt g (toFun x) →
    AnalyticAt ℂ (g ∘ toFun) x

namespace HolChart

variable {P : Over (Spec (.of ℂ))} {σ : Type} [Fintype σ] (c : HolChart P σ)

/-- The open set of complex points corresponding to `V ∩ Y`. -/
def Φ (V : Opens (σ → ℂ)) : Opens (complexPoints P) :=
  ⟨c.range ∩ c.invFun ⁻¹' V, c.continuousOn_invFun.isOpen_inter_preimage c.range.isOpen V.isOpen⟩

lemma mem_Φ {V : Opens (σ → ℂ)} {y : complexPoints P} :
    y ∈ c.Φ V ↔ y ∈ c.range ∧ c.invFun y ∈ V := Iff.rfl

lemma Φ_mono {V W : Opens (σ → ℂ)} (h : V ≤ W) : c.Φ V ≤ c.Φ W :=
  fun _ hy => ⟨hy.1, h hy.2⟩

lemma Φ_le_range (V : Opens (σ → ℂ)) : c.Φ V ≤ c.range := fun _ hy => hy.1

lemma toFun_mem_Φ {V : Opens (σ → ℂ)} {x : σ → ℂ} (hxV : x ∈ V) (hxY : x ∈ c.Y) :
    c.toFun x ∈ c.Φ V :=
  ⟨c.toFun_mem x hxY, by show c.invFun (c.toFun x) ∈ V; rw [c.left_inv x hxY]; exact hxV⟩

lemma invFun_mem_of_mem_Φ {V : Opens (σ → ℂ)} {y : complexPoints P} (hy : y ∈ c.Φ V) :
    c.invFun y ∈ V ⊓ c.Y :=
  ⟨hy.2, c.invFun_mem y hy.1⟩

lemma Φ_inf_le (V W : Opens (σ → ℂ)) : c.Φ V ⊓ c.Φ W ≤ c.Φ (V ⊓ W) :=
  fun _ hy => ⟨hy.1.1, hy.1.2, hy.2.2⟩

/-- The open set of `Y` corresponding to `W ∩ range`. -/
def Ψ (W : Opens (complexPoints P)) : Opens (σ → ℂ) :=
  ⟨c.Y ∩ c.toFun ⁻¹' W, c.continuousOn_toFun.isOpen_inter_preimage c.Y.isOpen W.isOpen⟩

lemma mem_Ψ {W : Opens (complexPoints P)} {x : σ → ℂ} :
    x ∈ c.Ψ W ↔ x ∈ c.Y ∧ c.toFun x ∈ W := Iff.rfl

lemma Ψ_le_Y (W : Opens (complexPoints P)) : c.Ψ W ≤ c.Y := fun _ hx => hx.1

lemma Φ_Ψ_le (W : Opens (complexPoints P)) : c.Φ (c.Ψ W) ≤ W := by
  intro y hy
  have h : c.toFun (c.invFun y) ∈ W := hy.2.2
  rwa [c.right_inv y hy.1] at h

lemma le_Φ_Ψ {W : Opens (complexPoints P)} (hW : W ≤ c.range) : W ≤ c.Φ (c.Ψ W) := by
  intro y hy
  refine ⟨hW hy, c.invFun_mem y (hW hy), ?_⟩
  show c.toFun (c.invFun y) ∈ W
  rwa [c.right_inv y (hW hy)]

lemma Φ_inf_Ψ_le (V : Opens (σ → ℂ)) (W : Opens (complexPoints P)) :
    c.Φ (V ⊓ c.Ψ W) ≤ W ⊓ c.Φ V :=
  fun _ hy => ⟨c.Φ_Ψ_le W ⟨hy.1, hy.2.2⟩, hy.1, hy.2.1⟩

lemma continuousAt_toFun {x : σ → ℂ} (hx : x ∈ c.Y) : ContinuousAt c.toFun x :=
  c.continuousOn_toFun.continuousAt (c.Y.isOpen.mem_nhds hx)

lemma continuousAt_invFun {y : complexPoints P} (hy : y ∈ c.range) : ContinuousAt c.invFun y :=
  c.continuousOn_invFun.continuousAt (c.range.isOpen.mem_nhds hy)

/-! ### Transport of holomorphic functions -/

/-- The transport of a holomorphic function on `V` to the corresponding open set of complex
points. -/
def ρ (V : Opens (σ → ℂ)) :
    (stdHol (σ → ℂ)).sec V →ₐ[ℂ] complexHolomorphicSections P (c.Φ V) where
  toFun f := ⟨fun y => (f : V → ℂ) ⟨c.invFun y.1, y.2.2⟩, fun y => by
    refine ⟨extFun V f ∘ c.invFun, c.isComplexAnalyticAt_comp y.1 y.2.1 _
      (analyticAt_of_differentiableOn V.isOpen (differentiableOn_extFun f) y.2.2),
      Eventually.of_forall fun z hz => ?_⟩
    simp only [Function.comp_apply, extFun_of_mem _ hz.2]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma ρ_apply (V : Opens (σ → ℂ)) (f : (stdHol (σ → ℂ)).sec V) (y : c.Φ V) :
    ((c.ρ V f : complexHolomorphicSections P (c.Φ V)) : c.Φ V → ℂ) y =
      (f : V → ℂ) ⟨c.invFun y.1, y.2.2⟩ := rfl

lemma ρ_resAlg {V V' : Opens (σ → ℂ)} (h : V' ≤ V) (f : (stdHol (σ → ℂ)).sec V) :
    complexHolomorphicRestrict (homOfLE (c.Φ_mono h)) (c.ρ V f) =
      c.ρ V' ((stdHol (σ → ℂ)).resAlg h f) := rfl

/-- The function on `V ⊆ Y` corresponding to a function on `Φ V`. -/
def pullFun {V : Opens (σ → ℂ)} (hV : V ≤ c.Y) (g : c.Φ V → ℂ) : V → ℂ :=
  fun x => g ⟨c.toFun x.1, c.toFun_mem_Φ x.2 (hV x.2)⟩

lemma pullFun_mem {V : Opens (σ → ℂ)} (hV : V ≤ c.Y) (g : complexHolomorphicSections P (c.Φ V)) :
    c.pullFun hV g ∈ (stdHol (σ → ℂ)).sec V := by
  show DifferentiableOn ℂ (extFun V (c.pullFun hV g)) V
  intro x hx
  obtain ⟨G, hG, hGe⟩ := g.2 ⟨c.toFun x, c.toFun_mem_Φ hx (hV hx)⟩
  have hA : AnalyticAt ℂ (G ∘ c.toFun) x := c.analyticAt_comp x (hV hx) G hG
  have hev : extFun V (c.pullFun hV g) =ᶠ[𝓝 x] G ∘ c.toFun := by
    have h1 : ∀ᶠ z in 𝓝 x, ∀ hz : c.toFun z ∈ c.Φ V,
        (g : c.Φ V → ℂ) ⟨c.toFun z, hz⟩ = G (c.toFun z) :=
      (c.continuousAt_toFun (hV hx)).eventually hGe
    filter_upwards [h1, V.isOpen.mem_nhds hx] with z hz hzV
    rw [extFun_of_mem _ hzV]
    exact hz _
  exact (hA.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

/-- The inverse of `ρ V` for `V ⊆ Y`. -/
def ρInv {V : Opens (σ → ℂ)} (hV : V ≤ c.Y) :
    complexHolomorphicSections P (c.Φ V) → (stdHol (σ → ℂ)).sec V :=
  fun g => ⟨c.pullFun hV g, c.pullFun_mem hV g⟩

lemma ρ_ρInv {V : Opens (σ → ℂ)} (hV : V ≤ c.Y) (g : complexHolomorphicSections P (c.Φ V)) :
    c.ρ V (c.ρInv hV g) = g := by
  apply Subtype.ext
  funext y
  rcases y with ⟨y, hy⟩
  show (g : c.Φ V → ℂ) ⟨c.toFun (c.invFun y), _⟩ = (g : c.Φ V → ℂ) ⟨y, hy⟩
  simp only [c.right_inv y hy.1]

lemma ρInv_ρ {V : Opens (σ → ℂ)} (hV : V ≤ c.Y) (f : (stdHol (σ → ℂ)).sec V) :
    c.ρInv hV (c.ρ V f) = f := by
  apply Subtype.ext
  funext x
  rcases x with ⟨x, hx⟩
  show (f : V → ℂ) ⟨c.invFun (c.toFun x), _⟩ = (f : V → ℂ) ⟨x, hx⟩
  simp only [c.left_inv x (hV hx)]

lemma ρ_bijective {V : Opens (σ → ℂ)} (hV : V ≤ c.Y) : Function.Bijective (c.ρ V) :=
  ⟨Function.LeftInverse.injective (c.ρInv_ρ hV),
    Function.RightInverse.surjective (c.ρ_ρInv hV)⟩

end HolChart

end Langlands.Analysis.SeveralComplex.CartanCube
