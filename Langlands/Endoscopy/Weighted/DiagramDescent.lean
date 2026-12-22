import Langlands.Endoscopy.Weighted.DiagramSupport
import Langlands.Endoscopy.Weighted.DiagramUnramified
import Langlands.Endoscopy.Weighted.CentralEvaluation
import Langlands.Endoscopy.Weighted.LaurentInputs

/-! # Descent cases from rational diagrams and auxiliary projections -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CentralProjection Nonstandard RationalLie

universe v w e k a b d s t u z r m o h l

section Rational
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- The central twisting cocycle remains unchanged on removing the
Galois-fixed unipotent factor. -/
theorem DiagramJordan.rational_part (Q : DiagramJordan D gamma) (hg : Z.RationalH gamma) :
    Z.RationalH Q.ε := by
  intro σ
  have h := hg σ
  rw [Q.product, smul_mul', Q.rational, ← mul_assoc,
    ← Subgroup.mem_center_iff.mp (Z.centerH σ) Q.unipotent, mul_assoc] at h
  exact mul_left_cancel h

end Rational

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular} {N : ℕ}

local notation "𝔸" => CommAlgCat.of U.F (SeparableClosure U.F)
local notation "𝕜" => LocalField.ResidueField U.F

/-- One choice of overgroup for the compactness test, and one diagram
reference for this Levi. -/
structure DiagramArgument (U : ModelField E) [CharZero U.F]
    (P : InducedRegular.{a,b,d,0,e,0} U.F) where
  J : Type m
  [grp : Group J]
  [top : TopologicalSpace J]
  [tg : IsTopologicalGroup J]
  [t2 : T2Space J]
  R : CompactOrigin P.R J
  D : DiagramReference U.F
  Z : DiagramCentralCocycle D
  X : Type o
  B : TwistedSpace (D.G.affinePoints (CommAlgCat.of U.F (SeparableClosure U.F))) X
  O : DiagramOrigin Z B
  C : DiagramLevi (D := D) (Z := Z) (B := B) P R O

attribute [instance] DiagramArgument.grp DiagramArgument.top DiagramArgument.tg DiagramArgument.t2

namespace DiagramArgument
variable (A : DiagramArgument.{e,a,b,d,m,o} U P)

local instance targetTopology (G : GroupScheme (Spec (CommRingCat.of U.F))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of U.F (SeparableClosure U.F))) :=
  letI : TopologicalSpace 𝔸 := LocalGalois.Separable.sepClosureTopology U.F
  G.affinePointsTopologicalSpace 𝔸

def point (j : P.L.rows.regular) := A.C.target (P.L.q j.val)

/-- Ramified presentations on the surviving main rows and auxiliary
central translates, with independent support tests. -/
structure Ramified (Q : DiagramJordan A.D (A.point j)) : Prop where
  main : ∀ i l, P.L.U.diagram l (P.L.q j.val) (P.L.p i) →
    A.C.Removed Q (A.C.coordinates.geometric (P.L.p i)) →
    ∀ g, P.R.space.conj g (P.L.incl (P.L.p i)) ∈ P.R.coset →
    ∃ T : CoverPresentation.{v,w,e,k,a,b,d,s} P j, T.Ramified
  node : ∀ n, ∃ B : AuxiliaryArgument.{e,a,b,d,t} P j n,
    B.Misses ∨ AuxiliaryArgument.Ramified.{v,w,e,k,a,b,d,s,t} B

/-- Integral prime-to-`p` representative, the rank and direction tests
for an unramified diagram, and descent once a diagram has been chosen. -/
structure Integral (Q : DiagramJordan A.D (A.point j)) (N : ℕ) : Prop where
  unit : Q.ε ∈ unramifiedUnit A.D.N
  bound : letI : IsAffineHom A.D.G.X.hom := A.D.redG.isAffineHom
          WaldspurgerGroupBound U.F A.D.G
  direction : HasFixedRegularDirection A.D.t A.D.α
  descent : DiagramUnramified A.O Q.ε →
    Nonempty (CompactCover.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N)

/-- Auxiliary geometric projections for a noncompact point. For a
compact point the choice of representative includes its decomposition
and one of the two constructions of the ordinary descent rows. -/
structure Descent (j : P.L.rows.regular) (N : ℕ) : Prop where
  outside : ¬ IsCompactElement (A.point j) →
    ∀ n, ∃ B : AuxiliaryArgument.{e,a,b,d,t} P j n,
      Nonempty (AuxiliaryArgument.CentralLift.{a,b,e,d,t,h,0,l} B (A.point j))
  inside : IsCompactElement (A.point j) → ∃ Q : DiagramJordan A.D (A.point j),
    Ramified.{v,w,e,k,a,b,d,s,t,m,o} A Q ∨ Integral.{v,w,e,k,a,b,d,s,t,u,z,r,m,o} A Q N

theorem cases_of_descent (hd : DiagramRemovalStatement.{0,o})
    (hc : DiagramCompactnessStatement.{0,o,m,a}) (hu : DiagramUnramifiedStatement.{0,o})
    (H : Descent.{v,w,e,k,a,b,d,s,t,u,z,r,m,o,h,l} A j N) :
    Nonempty (RegularGeometry.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N) ∨
      RamifiedSupport.{v,w,e,k,a,b,d,s,t} P j := by
  by_cases hj : IsCompactElement (A.point j)
  · obtain ⟨Q, hQ | hQ⟩ := H.inside hj
    · refine .inr ⟨?_, hQ.node⟩
      intro i b hi
      exact (A.C.removed Q hd hi).elim (hQ.main i b hi)
    · obtain ⟨T⟩ := hu (D := A.D) hQ.bound hQ.direction A.O Q.ε hQ.unit Q.torsion
        (Q.rational_part (A.C.target_rational _))
      obtain ⟨B⟩ := hQ.descent T
      exact .inl ⟨.compact B⟩
  · refine .inl ((A.C.geometric hd).excluded hc ?_ hj)
    intro n
    obtain ⟨B, ⟨L⟩⟩ := H.outside hj n
    exact ⟨B, ⟨L.projection⟩⟩

/-- The regular descent alternatives. The ramified case uses no Lie
identity, including when all main rows have empty support. -/
theorem cases_of_laurent (hd : DiagramRemovalStatement.{0,o})
    (hc : DiagramCompactnessStatement.{0,o,m,a}) (hu : DiagramUnramifiedStatement.{0,o})
    (ht : ToralOrbitClosedStatement.{0}) (hr : CoverReductionStatement.{0})
    (hm : CoverTorusMeasuresStatement.{0})
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (h2 : 2 < ringChar 𝕜) (hg : WaldspurgerGood N (ringChar 𝕜))
    (hs : StandardLaurentInput.{r} 𝕜 N) (hn : PairedLaurentInput.{r} 𝕜 N)
    (hA : Descent.{v,w,e,k,a,b,d,s,t,u,z,r,m,o,h,l} A j N) :
    P.Excluded j ∨ P.Cancelled.{a,b,d,0,e,0,0,0,e,e,k,e} j ∨
      ∃ C : CompactRegular.{0,u,e,z,0,0,e,e,k,a,b,d,e,0} U (ringChar 𝕜) P,
        C.Descends j ∧ C.standard ∧ C.nonstandard := by
  rcases A.cases_of_descent hd hc hu hA with hG | ram
  · let G := Classical.choice hG
    exact G.cases_of_models ht hr hm h2 hg H
      (G.standard_of_laurent hs) (G.paired_of_laurent hn)
  · exact .inr (.inl (ram.cancelled ht hr hm))

end DiagramArgument

end Langlands.Endoscopy.Weighted.Unramified
