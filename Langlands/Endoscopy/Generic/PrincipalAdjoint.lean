import Langlands.Endoscopy.Generic.GermTest
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Adjoint action on principal orbital terms -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis QuotientIntegration MulAction Tempered Hecke Filter
open scoped _root_.Topology

universe g i v o k z p

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  {Y : Type z} [TopologicalSpace Y] [MulAction G Y]

/-- The automorphism followed by conjugation by `h` identifies stabilizers
and preserves the specified group and stabilizer Haar measures. -/
def OrbitTransport (A B : OrbitTerm μ Y) (c : G ≃ₜ* G) (h : G) : Prop :=
  letI := A.space
  letI := A.borel
  letI := B.space
  letI := B.borel
  let H := stabilizer G A.x
  let K := stabilizer G B.x
  IsClosed (K : Set G) ∧
  ∃ (α : G ≃ₜ* G) (hα : ∀ g, α g ∈ K ↔ g ∈ H),
    (∀ g, α g * h = h * c g) ∧ μ.map α = μ ∧
    ∃ (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (ds : Measure H) (_ : ds.IsHaarMeasure) (_ : ds.IsMulRightInvariant)
      (dt : Measure K) (_ : dt.IsHaarMeasure) (_ : dt.IsMulRightInvariant),
      ds.map (subgroupContinuousMulEquiv α H K hα) = dt ∧
      IsCompatible H μ ds A.ν ∧ IsCompatible K μ dt B.ν

/-- The action permutes the group classes of a weighted row. -/
def GroupRowAction (R : OrbitRow μ Y) (v : R.Classes) (c : G ≃ₜ* G) : Prop :=
  ∃ σ : Equiv.Perm (Fin R.count), ∀ j, (v j).weight = (v (σ j)).weight ∧
    ∃ h : G, c (v j).γ = h⁻¹ * (v (σ j)).γ * h ∧
      OrbitTransport (R.term j) (R.term (σ j)) c h
end

/-- Equivariance of regular Fourier transforms, contracting group tests and
weighted group sums for one automorphism acting on the orbit indices. -/
def PrincipalAdjointStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (c : G ≃ₜ* G) (E : A.Y ≃L[F] A.Y) (σ : Equiv.Perm O)
    (N : O → OrbitTerm μ A.Y),
    (∀ᶠ g in 𝓝 (1 : G), E (A.e.symm g) = A.e.symm (c g)) →
    (∀ x y, A.β (E x) (E y) = A.β x y) → (∀ (g : G) x, E (g • x) = c g • E x) →
    (∀ r, (N r).x = A.x r) → (∀ r, A.D.regular r = (N r).integral) →
    (∀ r, ∃ h : G, E (A.x r) = h⁻¹ • A.x (σ r) ∧ OrbitTransport (N r) (N (σ r)) c h) →
    ∀ {Z : Type z} [TopologicalSpace Z] [MulAction G Z] {P : Type p}
      (SO : P → Distribution G) (proj : Module.End ℂ (SchwartzBruhat G)),
      (∀ i, ∃ (R : OrbitRow μ Z) (v : R.Classes), GroupRowAction R v c ∧
        ∀ f, SO i (proj f) = R.groupValue v f) →
    ∀ t C, A.Scaled t C →
      let M := A.expansion t C
      let τ := TestFunction.pullback E.toHomeomorph
      (∀ r f, ((M.regular r).comp M.fourier) (τ f) = ((M.regular (σ r)).comp M.fourier) f) ∧
      (∀ f, ∀ᶠ n in atTop, C n (τ f) = TestFunction.pullback c.toHomeomorph (C n f)) ∧
      (∀ i f, SO i (proj (TestFunction.pullback c.toHomeomorph f)) = SO i (proj f))

end Langlands.Endoscopy.Generic
