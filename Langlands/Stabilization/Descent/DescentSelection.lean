import Langlands.Stabilization.Descent.DescentDoubleClasses

/-! # Selection of descent classes by their localizations -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v

namespace DescentInclusion

variable {Γ Δ I J G H : Type u} [Group Γ] [Group Δ] [TopologicalSpace Γ]
  [TopologicalSpace Δ] [Group I] [Group J] [Group G] [Group H]
  [MulDistribMulAction Γ I] [MulDistribMulAction Δ J]
  [MulDistribMulAction Γ G] [MulDistribMulAction Δ H]

/-- Restriction along a homomorphism of Galois groups with change of coefficients. -/
def restrictCocycle (ρ : Δ →* Γ) (f : I →* J)
    (hf : ∀ (σ : Δ) (i : I), f (ρ σ • i) = σ • f i) (z : Cocycle Γ I) : Cocycle Δ J :=
  ⟨fun σ => f (z.val (ρ σ)), fun σ τ => by simp only [map_mul, z.property, hf]⟩

/-- Localization of a locally constant cohomology class. -/
def restrictClass (ρ : Δ →* Γ) (hρ : Continuous ρ) (f : I →* J)
    (hf : ∀ (σ : Δ) (i : I), f (ρ σ • i) = σ • f i)
    (x : LocallyConstantH1 Γ I) : LocallyConstantH1 Δ J := by
  let F : H1 Γ I → H1 Δ J := Quotient.lift
    (fun z => Quotient.mk _ (restrictCocycle ρ f hf z)) (by
      rintro z t ⟨a, ha⟩
      refine Quotient.sound ⟨f a, fun σ => ?_⟩
      change f (t.val (ρ σ)) = (f a)⁻¹ * f (z.val (ρ σ)) * σ • f a
      rw [ha, map_mul, map_mul, map_inv, hf])
  refine ⟨F x.val, ?_⟩
  obtain ⟨z, hz, he⟩ := x.property
  exact ⟨restrictCocycle ρ f hf z, (hz.comp_continuous hρ).comp f, congrArg F he⟩

/-- Compatible localization maps on the two groups in the inclusion. -/
structure Localization (D : DescentInclusion Γ I G) (E : DescentInclusion Δ J H) where
  ρ : Δ →* Γ
  continuous : Continuous ρ
  i : I →* J
  g : G →* H
  hi : ∀ (σ : Δ) (x : I), i (ρ σ • x) = σ • i x
  hg : ∀ (σ : Δ) (x : G), g (ρ σ • x) = σ • g x
  square : ∀ x, E.j (i x) = g (D.j x)

/-- The trivial descent representative. -/
def base (D : DescentInclusion Γ I G) : D.Y :=
  ⟨1, fun σ => ⟨1, by simp [boundary]⟩⟩

namespace Localization

variable {D : DescentInclusion Γ I G} {E : DescentInclusion Δ J H} (r : D.Localization E)

def locI := restrictClass r.ρ r.continuous r.i r.hi

def locG := restrictClass r.ρ r.continuous r.g r.hg

def localize (y : D.Y) : E.Y :=
  ⟨r.g y.val, fun σ => by
    obtain ⟨a, ha⟩ := y.property (r.ρ σ)
    exact ⟨r.i a, by rw [r.square, ha, boundary, map_mul, map_inv, r.hg, boundary]⟩⟩

/-- Local membership in $J K H^\Delta$ on geometric points. -/
def meets (K : Set E.Y) (y : D.Y) : Prop :=
  ∃ k ∈ K, ∃ a : J, ∃ b ∈ fixedGroup Δ H, r.g y.val = E.j a * k.val * b

end Localization
end DescentInclusion

/-- Local double classes and the abelianized description of the selected
global classes in VII.7.5. -/
def DescentSelectionStatement : Prop :=
  ∀ (Γ I G : Type u) [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
    [MulDistribMulAction Γ I] [MulDistribMulAction Γ G] (D : DescentInclusion Γ I G)
    (W : Type v) (Δ J H : W → Type u) [∀ v, Group (Δ v)] [∀ v, TopologicalSpace (Δ v)]
    [∀ v, Group (J v)] [∀ v, Group (H v)] [∀ v, MulDistribMulAction (Δ v) (J v)]
    [∀ v, MulDistribMulAction (Δ v) (H v)] (E : ∀ v, DescentInclusion (Δ v) (J v) (H v))
    (r : ∀ v, D.Localization (E v)) (K : ∀ v, Set (E v).Y),
    let inc := mapContinuousH1 D.j D.equivariant
    let S := {y : D.Y | ∀ v, (r v).meets (K v) y}
    let T := {x : LocallyConstantH1 Γ I | ∀ v, (r v).locI x ∈ (E v).invClass '' K v}
    (∀ v y, (r v).locI (D.invClass y) = (E v).invClass ((r v).localize y)) ∧
    (∀ v y, (r v).meets (K v) y ↔ (r v).locI (D.invClass y) ∈ (E v).invClass '' K v) ∧
    (∀ x ∈ T, ∀ v, ((r v).locG (inc x)).val = neutral (Δ v) (H v)) ∧
    D.invClass '' S = D.kernelSet ∩ T ∧
    ∀ (V : Set W) (A : Type u) [CommGroup A] (α : LocallyConstantH1 Γ G → A)
      (B : W → Type u) [∀ v, CommGroup (B v)]
      (β : ∀ v, LocallyConstantH1 (Δ v) (J v) → B v) (P : ∀ v, Subgroup (B v)),
    (∀ x, x.val = neutral Γ G → α x = 1) →
    (∀ x, α x = 1 → (∀ v, ((r v).locG x).val = neutral (Δ v) (H v)) →
      x.val = neutral Γ G) →
    (∀ v ∈ V, K v = {(E v).base}) →
    (∀ v ∉ V, Function.Injective (β v)) →
    (∀ v ∉ V, (β v ∘ (E v).invClass) '' K v = (P v : Set _)) →
    let C := {x : LocallyConstantH1 Γ I |
      (∀ v ∈ V, ((r v).locI x).val = neutral (Δ v) (J v)) ∧
      ∀ v ∉ V, β v ((r v).locI x) ∈ P v}
    let U := {x | α (inc x) = 1 ∧ x ∈ C}
    T = C ∧ (∀ x ∈ C, (inc x).val = neutral Γ G ↔ α (inc x) = 1) ∧
      D.invClass '' S = U ∧
      ∀ R : Set D.Y, Set.InjOn D.doubleClass R → D.doubleClass '' R = D.doubleClass '' S →
        Set.BijOn D.invClass R U

end Langlands.Stabilization.Descent
