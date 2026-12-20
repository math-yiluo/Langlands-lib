import Langlands.Endoscopy.Weighted.BasisRestriction
import Langlands.Endoscopy.Weighted.ParabolicFaces
import Langlands.Endoscopy.Weighted.LocalDeformation
import Langlands.Endoscopy.Weighted.UnitSpecialization

/-! # Realizing ordinary unit germs from orbit formulas and compact integrals -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.Weighted.BasisRestriction
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s e m

variable {I : Type} [Fintype I] {F : Type r} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The same compact expression represents the generic deformation near
one and computes the unshifted integral at one. -/
def CompactValue (S : Finset (I → ℤ)) (f : Torus F I → ℂ) (z : ℂ) : Prop :=
  letI := LocalGalois.localNormedField F
  letI := borel F
  ∃ D : ℕ, ∃ g ∈ Submodule.span ℂ (compactTerms.{r,m} F I D), GenericEq S f g ∧ g 1 = z

/-- There is no descent hypothesis in this estimate. -/
def CompactValueStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (f : Torus F I → ℂ) (z : ℂ), CompactValue.{r,m} S f z →
    Tendsto f (𝓝[positions F S] 1) (𝓝 z) ∧
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧ ∀ᶠ a in 𝓝 1, a ∈ positions F S →
      ‖z - f a‖ ≤ C * coordinateRadius a ^ e

/-- A restricted character avoids its inverse near one in general position. -/
def RestrictedAvoidanceStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I K : Type) [Fintype I] [Fintype K]
    (t : Torus F K → Torus F I) (S : Finset (K → ℤ)) (α : I → ℤ),
    (∃ β ∈ S, ∀ b, eval α (t b) = eval β b) →
    ∀ᶠ b in 𝓝[positions F S] 1, eval α (t b) ≠ (eval α (t b))⁻¹

namespace WeightedDescent

variable {S : Finset (I → ℤ)} {A : Tests.{u,v}} {W : WeightedDescent A S}
  [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]
  (P : W.FlatData.{u,v,e}) {shift : Torus F I → Module.End ℂ (Dist A)} {γ : Dist A}
  {L : W.diagram.Ambient} (Q : InducedFamily (W := W) shift γ L)

/-- Signed bases on the first center and on the induced orbits. The two
lists are related by projection and the sum of the projected `ρ` vectors. -/
structure RestrictedBases (R : W.diagram.Ambient) (k : BasisSum Q.roots) where
  Ω : Type
  Ω' : Type
  [finite : Fintype Ω]
  [finite' : Fintype Ω']
  x : Ω → P.E
  y : Ω' → P.E
  q : Ω → Ω'
  c : Ω → ℝ
  d : Ω' → ℝ
  χ : Ω → I → ℤ
  ψ : Ω' → Q.K → ℤ
  flats : HasFlats P.D L R x
  project : ∀ i, (P.D.relative L)ᗮ.starProjection (x i) = y (q i)
  restrict : ∀ i, y (q i) ≠ 0 → ∀ b, eval (χ i) (Q.t b) = eval (ψ (q i)) b
  rho : ∀ j, d j • y j = ∑ i with q i = j, (P.D.relative L)ᗮ.starProjection (c i • x i)
  original : ∀ B, P.D.d R L B ≠ 0 →
    ∃ h, ∀ a : Torus F I, W.coeff γ a B =
      (basisSum (P.D.relative B) x (fun i => c i • x i) χ (W.diagram.roots B) h).value a
  induced : ∃ h, ∀ b : Torus F Q.K, k.value b =
    (basisSum (P.D.relative R ⊓ (P.D.relative L)ᗮ) y (fun j => d j • y j) ψ Q.roots h).value b

/-- Equisingular pairs in general position, followed by slices, restricted
characters, signed coefficients and compact integrals on the second center. -/
def FlatData.OrbitCharts (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (H L : W.diagram.Ambient) : Prop :=
  (∀ᶠ a in 𝓝[positions F S] 1, ∀ R B, R ≤ H → P.D.d R L B ≠ 0 →
    (W.induce R (shift a γ), W.induce B (shift a γ)) ∈
      Submodule.span ℂ (orbitRows P.D B H R (P.J R H) (P.J B))) ∧
  ∃ (Q : InducedFamily (W := W) shift γ L) (k : W.diagram.Ambient → BasisSum Q.roots),
    (∀ R, L ≤ R → R ≤ H → Nonempty (RestrictedBases P Q R (k R))) ∧
    (∀ R, L ≤ R → R ≤ H → ∀ B, P.D.d R L B ≠ 0 → B ≠ ⊥ → ∀ α ∈ W.diagram.roots B,
      ∃ β ∈ Q.roots, ∀ b, eval α (Q.t b) = eval β b) ∧
    (∀ᶠ b in 𝓝[positions F Q.roots] 1, ∀ R, L ≤ R → R ≤ H →
      SlicedFamily.{u,v,r,s,e} (P.J R H) (fun a => W.induce R (shift a γ)) (Q.t b)) ∧
    ∀ i, CompactValue.{r,m} Q.roots (fun b => ∑ R with L ≤ R ∧ R ≤ H,
      (k R).value b * (P.J R H).r (Q.up R (Q.translate b (Q.η i)))) ((P.J L H).r (Q.η i))

end WeightedDescent

/-- Identify the coefficients pointwise, then specialize the deformation on
both centers. -/
def OrbitChartsStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (A : Tests.{u,v}) (W : WeightedDescent A S)
    [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]
    (P : W.FlatData.{u,v,e}) (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (L : W.diagram.Ambient),
    (∀ (Q : WeightedDescent.InducedFamily (W := W) shift γ L) (R : W.diagram.Ambient)
      (k : BasisSum Q.roots), L ≤ R → WeightedDescent.RestrictedBases P Q R k →
      ∀ b, P.D.inducedCoefficient L R (W.coeff γ (Q.t b)) = k.value b) ∧
    ∀ H, P.OrbitCharts.{u,v,r,s,e,m} shift γ H L → P.Specializes.{u,v,r,s,e} shift γ H L

/-- Reconstruct every ordinary unit germ including its unshifted constant. -/
def UnitGermsStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S →
    ∀ (A : Tests.{u,v}) (W : WeightedDescent A S)
    [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]
    (P : W.FlatData.{u,v,e}) (shift : Torus F I → Module.End ℂ (Dist A)),
    (∀ γ ∈ W.generators, ∀ H,
      CompactValue.{r,m} S (W.deformation shift γ H) ((W.form H).r γ)) →
    (∀ γ ∈ W.generators, ∀ H l,
      P.OrbitCharts.{u,v,r,s,e,m} shift γ H (W.diagram.larger H l)) →
    (∀ a, ∀ γ ∈ W.generators, shift a γ ∈ W.space) →
    W.CompactReduction.{u,v,r,m} shift ∧ W.Realizes (W.form W.top) shift coordinateRadius ∧
    ∀ γ ∈ W.space, Expansion S coordinateRadius (fun a => (W.form W.top).r (shift a γ))
      ((W.form W.top).r γ)

def UnitRealizationStatement : Prop :=
  CompactValueStatement.{r,m} ∧ RestrictedAvoidanceStatement.{r} ∧
    OrbitChartsStatement.{u,v,r,s,e,m} ∧ UnitGermsStatement.{u,v,r,s,e,m}

end Langlands.Endoscopy.Weighted.Unramified
