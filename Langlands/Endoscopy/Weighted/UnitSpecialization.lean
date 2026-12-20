import Langlands.Endoscopy.Weighted.LeviRegrouping
import Langlands.Endoscopy.Weighted.EquisingularSlices
import Langlands.Endoscopy.Weighted.WeightedShift

/-! # Specialization from the starting split center to a Levi center -/

noncomputable section
open Filter Topology Classical Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s e

def positions (F : Type r) [Field F] {I : Type} [Fintype I] (S : Finset (I → ℤ)) :
    Set (Torus F I) := {a | ∀ α ∈ S, eval α a ≠ 1}

/-- A generic limit specializes to a smaller torus when the value there
agrees with all sufficiently close generic values on the large torus. -/
def SpecializeLimitStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I J : Type) [Fintype I] [Fintype J]
    (S : Finset (I → ℤ)) (S' : Finset (J → ℤ)), SeparatesConstants F S →
    Dense (positions F S) ∧ ∀ (t : Torus F J →* Torus F I), Continuous t →
      ∀ (f : Torus F I → ℂ) (g : Torus F J → ℂ) (z : ℂ),
        Tendsto f (𝓝[positions F S] 1) (𝓝 z) →
        (∀ᶠ b in 𝓝[positions F S'] 1, ∀ᶠ a in 𝓝[positions F S] (t b), f a = g b) →
        Tendsto g (𝓝[positions F S'] 1) (𝓝 z)

/-- Nonvanishing of the indicated root differences makes the entire
logarithmic coefficient locally constant. -/
def BasisLocallyConstantStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (c : BasisSum S) (x : Torus F I),
    (∀ α ∈ S, eval α x ≠ (eval α x)⁻¹) → ∀ᶠ a in 𝓝 x, c.value a = c.value x

/-- A family supported on a moving fiber, locally constant on each fixed test. -/
def SlicedFamily {A : Tests.{u,v}} (R : Ordinary A) {X : Type r} [TopologicalSpace X]
    (γ : X → Dist A) (x : X) : Prop :=
  ∃ (Y : Type s) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (_ : LocallyCompactSpace Y) (_ : TotallyDisconnectedSpace Y)
    (p : A.Index → Y) (O : OrbitalSpace A p) (D : LeviSlices.{u,v,s,e} R O) (y : X → Y),
    D.AtClass (y x) ∧ ContinuousAt y x ∧
    (∀ᶠ a in 𝓝 x, γ a ∈ geometricAt A (classFilter p (y a))) ∧
    ∀ f : A.Q, ∀ᶠ a in 𝓝 x, γ a f = γ x f

def SlicedValueStatement : Prop :=
  ∀ (A : Tests.{u,v}) (R : Ordinary A) (X : Type r) [TopologicalSpace X]
    (γ : X → Dist A) (x : X), SlicedFamily.{u,v,r,s,e} R γ x →
      ∀ᶠ a in 𝓝 x, R.r (γ a) = R.r (γ x)

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {A : Tests.{u,v}}
  {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace WeightedDescent

variable (W : WeightedDescent A S) [SemilatticeSup W.diagram.Ambient]
  [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]

/-- Index the terms by all intermediate Levis and the partners by the
nonzero determinants. The form at the bottom is in the original coordinates. -/
structure FlatData where
  E : Type e
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  D : LeviSpaces W.diagram.Ambient E
  joins : ∀ B C, D.flat (B ⊔ C) = D.flat B ⊓ D.flat C
  terms : ∀ T, W.diagram.Term T ≃ {B // ⊥ < B ∧ B ≤ T}
  larger : ∀ T l, W.diagram.larger T l = (terms T l).val
  partners : ∀ H l, W.diagram.Partner H l ≃ {T // D.d H (W.diagram.larger H l) T ≠ 0}
  partner : ∀ H l j, W.diagram.partner H l j = (partners H l j).val
  determinant : ∀ H l j, W.diagram.d H l j = D.d H (W.diagram.larger H l) (W.diagram.partner H l j)
  J : ∀ B, W.diagram.Ambient → Ordinary (W.target B)
  bottom : ∀ T γ, (J ⊥ T).r (W.induce ⊥ γ) = (W.form T).r γ
  forms : ∀ T l, J (W.diagram.larger T l) T = W.inducedForm T l

attribute [instance] FlatData.norm FlatData.inner FlatData.finite

/-- Include the diagonal term with coefficient one. -/
def coeff (γ : Dist A) (a : Torus F I) (B : W.diagram.Ambient) : ℂ :=
  if B = ⊥ then 1 else (W.coefficient γ B).value a

variable {W} (P : W.FlatData.{u,v,e})

/-- A second center and the decomposition of the induced distribution
into orbital generators there. -/
structure InducedFamily (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (L : W.diagram.Ambient) where
  K : Type
  [finiteK : Fintype K]
  roots : Finset (K → ℤ)
  separates : SeparatesConstants F roots
  t : Torus F K →* Torus F I
  cont : Continuous t
  translate : Torus F K → Module.End ℂ (Dist (W.target L))
  up : ∀ R, Dist (W.target L) →ₗ[ℂ] Dist (W.target R)
  transit : ∀ R, L ≤ R → ∀ b,
    W.induce R (shift (t b) γ) = up R (translate b (W.induce L γ))
  n : ℕ
  η : Fin n → Dist (W.target L)
  scalar : Fin n → ℂ
  induction : W.induce L γ = ∑ i, scalar i • η i

attribute [instance] InducedFamily.finiteK

/-- The part of the generic deformation based at `L`, evaluated on the
original center using the descended coefficients. -/
def FlatData.partialSum (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (H L : W.diagram.Ambient) (a : Torus F I) : ℂ :=
  ∑ R with R ≤ H, P.D.inducedCoefficient L R (W.coeff γ a) * (P.J R H).r (W.induce R (shift a γ))

/-- Equisingular descent on the large center, slices and root avoidance
at the smaller center, and the defining limits on the induced generators. -/
def FlatData.Specializes (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (H L : W.diagram.Ambient) : Prop :=
  (∀ᶠ a in 𝓝[positions F S] 1, ∀ R B, R ≤ H → P.D.d R L B ≠ 0 →
    (P.J R H).r (W.induce R (shift a γ)) =
      ∑ T, (P.D.dFrom B H R T : ℂ) * (P.J B T).r (W.induce B (shift a γ))) ∧
  ∃ Q : InducedFamily (W := W) shift γ L,
    (∀ᶠ b in 𝓝[positions F Q.roots] 1, ∀ R, L ≤ R → R ≤ H →
      SlicedFamily.{u,v,r,s,e} (P.J R H) (fun a => W.induce R (shift a γ)) (Q.t b) ∧
      ∀ B, P.D.d R L B ≠ 0 → B ≠ ⊥ → ∀ α ∈ W.diagram.roots B,
        eval α (Q.t b) ≠ (eval α (Q.t b))⁻¹) ∧
    ∀ i, Tendsto (fun b => ∑ R with L ≤ R ∧ R ≤ H,
        P.D.inducedCoefficient L R (W.coeff γ (Q.t b)) *
          (P.J R H).r (Q.up R (Q.translate b (Q.η i))))
      (𝓝[positions F Q.roots] 1) (𝓝 ((P.J L H).r (Q.η i)))

end WeightedDescent

/-- Evaluate the two limits of the partial sum, then extend the resulting
identity from orbital generators to their span. -/
def InducedDescentStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ)),
    SeparatesConstants F S → ∀ (A : Tests.{u,v}) (W : WeightedDescent A S)
    [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]
    (P : W.FlatData.{u,v,e}) (shift : Torus F I → Module.End ℂ (Dist A)),
    (∀ γ ∈ W.generators, ∀ T, Tendsto (W.deformation shift γ T)
      (𝓝[positions F S] 1) (𝓝 ((W.form T).r γ))) →
    (∀ γ ∈ W.generators, ∀ H l, P.Specializes.{u,v,r,s,e} shift γ H (W.diagram.larger H l)) →
    (∀ γ ∈ W.generators, ∀ H l, Tendsto (P.partialSum shift γ H (W.diagram.larger H l))
      (𝓝[positions F S] 1) (𝓝 ((W.inducedForm H l).r (W.induce (W.diagram.larger H l) γ)))) ∧
      W.Descends

def UnitSpecializationStatement : Prop :=
  SpecializeLimitStatement.{r} ∧ BasisLocallyConstantStatement.{r} ∧
    SlicedValueStatement.{u,v,r,s,e} ∧ InducedDescentStatement.{u,v,r,s,e}

end Langlands.Endoscopy.Weighted.Unramified
