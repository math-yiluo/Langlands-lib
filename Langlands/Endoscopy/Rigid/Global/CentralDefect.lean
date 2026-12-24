import Langlands.Endoscopy.Rigid.Global.DiscreteH2

/-! # The central defect of a lifted quotient cocycle

Cochains for the lower connecting map in the diagram following (3.18)
of Kaletha, *Global rigid inner forms*.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open TwistedConjugacy StableOrbit

universe u v w t

variable (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
  (A : Type v) [CommGroup A] [MulDistribMulAction Γ A]
  (G : Type w) [Group G] [MulDistribMulAction Γ G]
  (Q : Type t) [Group Q] [MulDistribMulAction Γ Q]

/-- A central exact sequence of discrete coefficient groups with compatible actions.
The smoothness assumption on the middle group is local constancy of its orbit maps. -/
structure CentralQuotient where
  incl : A →* G
  proj : G →* Q
  injective : Function.Injective incl
  surjective : Function.Surjective proj
  exact : incl.range = proj.ker
  central : incl.range ≤ Subgroup.center G
  incl_smul : ∀ (σ : Γ) a, incl (σ • a) = σ • incl a
  proj_smul : ∀ (σ : Γ) g, proj (σ • g) = σ • proj g
  smooth : ∀ g : G, IsLocallyConstant fun σ : Γ => σ • g

namespace CentralQuotient

variable {Γ A G Q} (D : CentralQuotient Γ A G Q)

theorem kills (g : G) (hg : g ∈ D.incl.range) : D.proj g = 1 := by
  rw [D.exact] at hg
  exact hg

theorem proj_incl (a : A) : D.proj (D.incl a) = 1 := D.kills _ ⟨a, rfl⟩

theorem commute (a : A) (g : G) : g * D.incl a = D.incl a * g :=
  Subgroup.mem_center_iff.mp (D.central (show D.incl a ∈ D.incl.range from ⟨a, rfl⟩)) g

/-- Lift a locally constant family in the kernel through the inclusion. -/
theorem liftKer {X : Type*} [TopologicalSpace X] (b : X → G) (hb : IsLocallyConstant b)
    (hp : ∀ x, D.proj (b x) = 1) : ∃ k : X → A, IsLocallyConstant k ∧ ∀ x, D.incl (k x) = b x := by
  have h (x : X) : b x ∈ D.incl.range := by rw [D.exact]; exact hp x
  choose k hk using h
  refine ⟨k, IsLocallyConstant.desc k D.incl ?_ D.injective, hk⟩
  rw [show D.incl ∘ k = b from funext hk]
  exact hb

/-- A locally constant lift of a representative of a given quotient class. -/
def Lifts (x : LocallyConstantH1 Γ Q) (b : Γ → G) : Prop :=
  IsLocallyConstant b ∧ ∃ z : Cocycle Γ Q, Quotient.mk _ z = x.val ∧ ∀ σ, D.proj (b σ) = z.val σ

/-- The convention for the defect, with the central factor on the left. -/
def HasDefect (b : Γ → G) (c : discreteCocycles Γ A) : Prop :=
  ∀ σ τ, D.incl (c.val (σ, τ)) * b (σ * τ) = b σ * σ • b τ

theorem exists_lift (x : LocallyConstantH1 Γ Q) : ∃ b, D.Lifts x b ∧ b 1 = 1 := by
  obtain ⟨z, hz, hx⟩ := x.property
  let s := Function.surjInv D.surjective
  have hs : ∀ y, D.proj (s y) = y := Function.surjInv_eq D.surjective
  refine ⟨fun σ => (s 1)⁻¹ * s (z.val σ), ⟨hz.comp (fun y => (s 1)⁻¹ * s y), z, hx,
    fun σ => ?_⟩, ?_⟩
  · rw [map_mul, map_inv, hs, hs, inv_one, one_mul]
  · simp only [cocycle_one, inv_mul_cancel]

include D in
private theorem defect_lc [IsTopologicalGroup Γ] {b : Γ → G} (hb : IsLocallyConstant b) :
    IsLocallyConstant fun p : Γ × Γ => b p.1 * (p.1 • b p.2) * (b (p.1 * p.2))⁻¹ := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  have hact : Continuous fun p : Γ × G => p.1 • p.2 :=
    continuous_prod_of_discrete_right.2 fun x => (D.smooth x).continuous
  have h : IsLocallyConstant fun p : Γ × Γ => p.1 • b p.2 :=
    (IsLocallyConstant.iff_continuous _).mpr
      (hact.comp (continuous_fst.prodMk (hb.continuous.comp continuous_snd)))
  exact ((hb.comp_continuous continuous_fst).mul h).mul
    (hb.comp_continuous (continuous_fst.mul continuous_snd)).inv

private theorem cocycle_of_defect (b : Γ → G) (c : Γ × Γ → A)
    (h : ∀ σ τ, D.incl (c (σ, τ)) * b (σ * τ) = b σ * σ • b τ) :
    groupCohomology.IsMulCocycle₂ c := by
  intro σ τ υ
  apply D.injective
  rw [mul_comm, map_mul, map_mul, D.incl_smul]
  apply mul_right_cancel (b := b ((σ * τ) * υ))
  rw [mul_assoc, h, ← mul_assoc, h, mul_assoc (b σ), mul_smul, ← smul_mul', ← h,
    smul_mul', ← mul_assoc (b σ), ← D.incl_smul, D.commute, mul_assoc, mul_assoc σ,
    mul_assoc, h]

theorem exists_defect [IsTopologicalGroup Γ] {x : LocallyConstantH1 Γ Q} {b : Γ → G}
    (hb : D.Lifts x b) (h1 : b 1 = 1) : ∃ c, D.HasDefect b c := by
  obtain ⟨hl, z, _, hz⟩ := hb
  obtain ⟨c, hc, he⟩ := D.liftKer _ (D.defect_lc hl) (fun p => by
    rw [map_mul, map_mul, map_inv, D.proj_smul, hz, hz, hz, z.property, mul_inv_cancel])
  have h (σ τ : Γ) : D.incl (c (σ, τ)) * b (σ * τ) = b σ * σ • b τ := by
    rw [he, inv_mul_cancel_right]
  refine ⟨⟨c, hc, ?_, D.cocycle_of_defect b c h⟩, h⟩
  apply D.injective
  rw [he, one_mul, h1, one_smul, inv_one, one_mul, mul_one, map_one]

end CentralQuotient

end Langlands.Endoscopy.Rigid.Global
