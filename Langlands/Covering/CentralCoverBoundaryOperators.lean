import Langlands.Analysis.Meromorphic.PiOperatorAssembly
import Langlands.Global.AdelicLocalFinitenessResidualOperators

/-! # Operator assembly on the covering boundary -/

noncomputable section

universe u v

open MeasureTheory Set Topology
open scoped Classical Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global.StandardConstantTerm Langlands.Analysis.Meromorphic

variable {Root Parts : Type u} [Fintype Root] [Fintype Parts]
  {E : Type v} [MeasurableSpace E] {r : ℕ}
  (coords : E → (Root → ℝ) × (Fin r → ℝ)) (rootIn : Parts → Root → Prop)

local notation "Direction[" P "]" => ({β : Root // ¬ rootIn P β} ⊕ Fin r)
local notation "Ω" => ((P : Parts) × (Fin r → Bool) × Option (Direction[P]))

variable (measure : Measure E) (τ : Root → ℝ)
  (m : ∀ (P : Parts) (_ε : Fin r → Bool), ({β : Root // ¬ rootIn P β} ⊕ Fin r) → ℕ)

local notation "Bfull" => Lp ℂ 2 measure
local notation "box[" P "," ε "]" => orthantBox coords τ (rootIn P) ε (m P ε)
local notation "pos[" P "," ε "]" => orthantPos coords τ (rootIn P) ε

/-- The covering region for a boundary coordinate, with the box on a `none` coordinate
and the positive region on a residual coordinate. -/
def coverBoundaryRegion (ω : Ω) : Set E :=
  match ω with
  | ⟨P, ε, none⟩ => box[P,ε]
  | ⟨P, ε, some _⟩ => pos[P,ε]

/-- The Hilbert direct sum of the \(L^2\) spaces of the boundary regions. -/
abbrev CoverBoundaryHilbertSpace :=
  PiLp 2 (fun ω : Ω => Lp ℂ 2 (measure.restrict (coverBoundaryRegion coords rootIn τ m ω)))

local notation "Fib" => fun ω : Ω => Lp ℂ 2 (measure.restrict (coverBoundaryRegion coords rootIn τ m ω))

local notation "ComponentOperators" => (Parts → (Bfull →L[ℂ] Bfull))
set_option quotPrecheck false in
local notation "ShiftOperators" => ((P : Parts) → (Fin r → Bool) → Direction[P] →
    ℕ → (Bfull →L[ℂ] Bfull))

/-- The component or residual operator before restriction to its boundary region. -/
def coverBoundaryLhsCore (Tcomp : ComponentOperators) (Lsh : ShiftOperators)
    (p : ∀ P ε k, Fin (m P ε k) → ℂ) (ω : Ω) :
    Bfull →L[ℂ] Bfull :=
  match ω with
  | ⟨P, _, none⟩ => Tcomp P
  | ⟨P, ε, some k⟩ => residualOperator (Lsh P ε k) (p P ε k)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The left-hand family of the boundary equation, obtained by assembling the restrictions
of the component and residual operators after the Hilbert-space pullback. -/
def coverBoundaryLhs (Tcomp : ComponentOperators) (Lsh : ShiftOperators)
    (emb : B →ₗᵢ[ℂ] Bfull) {Par : Type*}
    (p : Par → ∀ P ε k, Fin (m P ε k) → ℂ) (s : Par) :
    B →L[ℂ] CoverBoundaryHilbertSpace coords rootIn measure τ m :=
  piAssemble fun ω =>
    LpToLpRestrictCLM E ℂ ℂ measure 2 (coverBoundaryRegion coords rootIn τ m ω) ∘L
      coverBoundaryLhsCore rootIn measure m Tcomp Lsh (p s) ω ∘L emb.toContinuousLinearMap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

set_option quotPrecheck false in
local notation "BoxOperators" =>
  ((P : Parts) → (ε : Fin r → Bool) → Y →L[ℂ] Lp ℂ 2 (measure.restrict box[P,ε]))

/-- The compact box operator on a box coordinate and zero on a residual coordinate. -/
def coverBoundaryRhsCore (Tbox : BoxOperators) (ω : Ω) : Y →L[ℂ] Fib ω :=
  match ω with
  | ⟨P, ε, none⟩ => Tbox P ε
  | ⟨_, _, some _⟩ => 0

/-- The right-hand family after the parameter-dependent combination of the smoothing maps. -/
def coverBoundaryRhs (Tbox : BoxOperators) {Par : Type*} (D : Par → B →L[ℂ] Y) (s : Par) :
    B →L[ℂ] CoverBoundaryHilbertSpace coords rootIn measure τ m :=
  piAssemble fun ω => coverBoundaryRhsCore coords rootIn measure τ m Tbox ω ∘L D s

theorem isCompactOperator_coverBoundaryRhs (Tbox : BoxOperators)
    (hT : ∀ P ε, IsCompactOperator (Tbox P ε))
    {Par : Type*} (D : Par → B →L[ℂ] Y) (s : Par) :
    IsCompactOperator (coverBoundaryRhs coords rootIn measure τ m Tbox D s) := by
  refine isCompactOperator_piAssemble _ fun ω => ?_
  have hcore : IsCompactOperator (coverBoundaryRhsCore coords rootIn measure τ m Tbox ω) := by
    rcases ω with ⟨P, ε, _ | k⟩
    · exact hT P ε
    · exact isCompactOperator_zero
  exact hcore.comp_clm (D s)

section Holomorphy

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ Z H)
  {Par : Type*} [TopologicalSpace Par] [ChartedSpace H Par] (S : Set Par)

theorem isHolomorphicOperatorFamilyOn_coverBoundaryLhs
    (Tcomp : ComponentOperators) (Lsh : ShiftOperators) (emb : B →ₗᵢ[ℂ] Bfull)
    (p : Par → ∀ P ε k, Fin (m P ε k) → ℂ)
    (hp : ∀ P ε k q, MDifferentiableOn I 𝓘(ℂ, ℂ) (fun s => p s P ε k q) S) :
    IsHolomorphicOperatorFamilyOn I (coverBoundaryLhs coords rootIn measure τ m Tcomp Lsh emb p) S := by
  refine IsHolomorphicOperatorFamilyOn.piAssemble fun ω => ?_
  have hcore : IsHolomorphicOperatorFamilyOn I
      (fun s => coverBoundaryLhsCore rootIn measure m Tcomp Lsh (p s) ω) S := by
    rcases ω with ⟨P, ε, _ | k⟩
    · exact isHolomorphicOperatorFamilyOn_const _
    · change IsHolomorphicOperatorFamilyOn I (fun s => Lsh P ε k (m P ε k) +
        ∑ q, p s P ε k q • Lsh P ε k (q : ℕ)) S
      exact (isHolomorphicOperatorFamilyOn_const _).add
        (isHolomorphicOperatorFamilyOn_sum_smul Finset.univ _ fun q _ => hp P ε k q)
  exact (hcore.comp_clm emb.toContinuousLinearMap).clm_comp
    (LpToLpRestrictCLM E ℂ ℂ measure 2 (coverBoundaryRegion coords rootIn τ m ω))

theorem isHolomorphicOperatorFamilyOn_coverBoundaryRhs (Tbox : BoxOperators) (D : Par → B →L[ℂ] Y)
    (hD : IsHolomorphicOperatorFamilyOn I D S) :
    IsHolomorphicOperatorFamilyOn I (coverBoundaryRhs coords rootIn measure τ m Tbox D) S :=
  IsHolomorphicOperatorFamilyOn.piAssemble fun ω =>
    hD.clm_comp (coverBoundaryRhsCore coords rootIn measure τ m Tbox ω)

end Holomorphy

/-- The residual norm inequality on the full frame gives an embedding of the input
Hilbert space into the assembled boundary space. -/
def CoverBoundaryLhsEmbeddingStatement (Tcomp : ComponentOperators) (Lsh : ShiftOperators)
    (emb : B →ₗᵢ[ℂ] Bfull) {Par : Type*}
    (p : Par → ∀ P ε k, Fin (m P ε k) → ℂ) (s₀ : Par) : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    (∀ x : Bfull, ‖x‖ ≤ C * ∑ P : Parts, ∑ ε : Fin r → Bool,
      (‖LpToLpRestrictCLM E ℂ ℂ measure 2 box[P,ε] (Tcomp P x)‖ +
        ∑ k, ‖LpToLpRestrictCLM E ℂ ℂ measure 2 pos[P,ε]
          (residualOperator (Lsh P ε k) (p s₀ P ε k) x)‖)) →
    Topology.IsEmbedding (coverBoundaryLhs coords rootIn measure τ m Tcomp Lsh emb p s₀)

theorem isEmbedding_coverBoundaryLhs (Tcomp : ComponentOperators) (Lsh : ShiftOperators)
    (emb : B →ₗᵢ[ℂ] Bfull) {Par : Type*}
    (p : Par → ∀ P ε k, Fin (m P ε k) → ℂ) (s₀ : Par) :
    CoverBoundaryLhsEmbeddingStatement coords rootIn measure τ m Tcomp Lsh emb p s₀ := by
  intro C hC hbound
  refine isEmbedding_piAssemble _ hC fun b => ?_
  rw [← emb.norm_map b]
  refine (hbound _).trans (le_of_eq ?_)
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Fintype.sum_option]
  rfl


end Langlands.Covering.CentralCover
