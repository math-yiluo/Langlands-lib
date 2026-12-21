import Langlands.Endoscopy.Weighted.UnitDeformation

/-! # Ordinary unit germs from the two deformations by twisted unit integrals -/

noncomputable section
open Classical Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v t s e m x y z

namespace WeightedDescent

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {A : Tests.{u,v}} (W : WeightedDescent A S)

/-- Include the original orbit as the term with coefficient one. The
unshifted value is defined by the general position limit of the sum. -/
def OriginalOrbits (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (H : W.diagram.Ambient) : Prop :=
  let k : Option (W.diagram.Term H) → Torus F I → ℂ
    | none => fun _ => 1
    | some l => (W.coefficient γ (W.diagram.larger H l)).value
  let J : Option (W.diagram.Term H) → Torus F I → ℂ
    | none => fun a => (W.form H).r (shift a γ)
    | some l => fun a => (W.inducedForm H l).r (W.induce (W.diagram.larger H l) (shift a γ))
  J ∈ Submodule.span ℂ (unitTerms.{t,m,e,x,y,z} S k) ∧
    (W.form H).r γ = limUnder (𝓝[positions F S] 1) (W.deformation shift γ H)

variable {W} [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient]
  [Fintype W.diagram.Ambient] (P : W.FlatData.{u,v,e})

/-- On the second center use the interval from `L` to `H` as the index
set for a simultaneous family of twisted unit integrals. -/
def FlatData.InducedOrbits (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (H L : W.diagram.Ambient) : Prop :=
  (∀ᶠ a in 𝓝[positions F S] 1, ∀ R B, R ≤ H → P.D.d R L B ≠ 0 →
    (W.induce R (shift a γ), W.induce B (shift a γ)) ∈
      Submodule.span ℂ (orbitRows P.D B H R (P.J R H) (P.J B))) ∧
  ∃ (Q : InducedFamily (W := W) shift γ L) (k : W.diagram.Ambient → BasisSum Q.roots),
    (∀ R, L ≤ R → R ≤ H → Nonempty (RestrictedBases P Q R (k R))) ∧
    (∀ R, L ≤ R → R ≤ H → ∀ B, P.D.d R L B ≠ 0 → B ≠ ⊥ → ∀ α ∈ W.diagram.roots B,
      ∃ β ∈ Q.roots, ∀ b, eval α (Q.t b) = eval β b) ∧
    (∀ᶠ b in 𝓝[positions F Q.roots] 1, ∀ R, L ≤ R → R ≤ H →
      SlicedFamily.{u,v,t,s,e} (P.J R H) (fun a => W.induce R (shift a γ)) (Q.t b)) ∧
    ∀ i,
      let T := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)
      let J := fun R b => (P.J R H).r (Q.up R (Q.translate b (Q.η i)))
      (fun R : T => J R.val) ∈ Submodule.span ℂ
        (unitTerms.{t,m,e,x,y,z} (F := F) Q.roots (fun R : T => (k R.val).value)) ∧
      (P.J L H).r (Q.η i) = limUnder (𝓝[positions F Q.roots] 1)
        (fun b => ∑ R ∈ T, (k R).value b * J R b)

/-- Input for one ordinary form, also applicable to an auxiliary lift. -/
def FlatData.UnitOrbits (shift : Torus F I → Module.End ℂ (Dist A)) : Prop :=
  (∀ γ ∈ W.generators, ∀ H, W.OriginalOrbits.{u,v,t,e,m,x,y,z} shift γ H) ∧
  (∀ γ ∈ W.generators, ∀ H l,
    P.InducedOrbits.{u,v,t,s,e,m,x,y,z} shift γ H (W.diagram.larger H l)) ∧
  (∀ a, ∀ γ ∈ W.generators, shift a γ ∈ W.space)

end WeightedDescent

/-- Recover both compact values, descend through the proper Levis and
identify the constant of the ordinary germ on the geometric span. -/
def DeformationGermsStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S →
    ∀ (A : Tests.{u,v}) (W : WeightedDescent A S)
    [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]
    (P : W.FlatData.{u,v,e}) (shift : Torus F I → Module.End ℂ (Dist A)),
    P.UnitOrbits.{u,v,t,s,e,m,x,y,z} shift →
    (∀ γ ∈ W.generators, ∀ H,
      CompactValue.{t,m} S (W.deformation shift γ H) ((W.form H).r γ)) ∧
    (∀ γ ∈ W.generators, ∀ H l,
      P.OrbitCharts.{u,v,t,s,e,m} shift γ H (W.diagram.larger H l)) ∧
    W.Realizes (W.form W.top) shift coordinateRadius ∧
    ∀ γ ∈ W.space, Expansion S coordinateRadius (fun a => (W.form W.top).r (shift a γ))
      ((W.form W.top).r γ)

end Langlands.Endoscopy.Weighted.Unramified
