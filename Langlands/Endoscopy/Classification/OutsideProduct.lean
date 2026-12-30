import Langlands.Endoscopy.Classification.OutsideLevels
import Langlands.Endoscopy.Classification.OutsideTrace

/-! # Factoring the complementary distribution at the shifted origin -/

noncomputable section
open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
namespace Langlands.Endoscopy.Classification
open GlobalPacket.Exhaustion Parameter PrincipalCuts PacketTable PacketTable.PositivePresentation
open HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
universe u v w i g r o b a h j l

/-- A finite place whose test may be varied in the complementary product. -/
structure OutsidePlace where
  group : LocalGroup.{g}
  level : OpenSubgroup group.X
  value : group.IdentityTest → ℂ

namespace OutsidePlace

/-- A single irreducible character, for instance at a split place. -/
def Single (p : OutsidePlace.{g}) : Prop :=
  ∃ (π : p.group.Irr.{g,r}) (s : ℂ), s ≠ 0 ∧
    p.group.OnLevels p.level (ContinuousMulEquiv.refl _) (fun f =>
      p.value f = s * p.group.theta π f.val)

/-- Ordinary packet matching at the Arthur representative. -/
def Bounded (p : OutsidePlace.{g}) : Prop :=
  ∃ (W : Type u) (_ : Group W) (_ : TopologicalSpace W) (K : Option (Quadratic W))
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K),
    D.PrincipalCoverage x ∧ D.PointECR1 x ∧ D.PointECR2 x ∧
    let L := B.group x
    ∃ (U : OpenSubgroup L.X) (σ : L.X ≃ₜ* L.X) (Z : L.IdentityTest → ℂ) (s : ℂ),
      p = ⟨L,U,Z⟩ ∧ Function.Involutive σ ∧ s ≠ 0 ∧
      L.OnLevels U σ (fun f => ∃ d, D.TransferValue x
        ((B.P x).family.centralRelations.mkQ (B.P x).sArthur) f d ∧ Z f = s * d)

/-- Matching by descent through full induction from a bounded residual key. -/
def Enlarged (p₀ : OutsidePlace.{g}) : Prop :=
  ∃ (W : Type u) (_ : Group W) (_ : TopologicalSpace W)
    (ℓ : ℕ) (_ : Fact ℓ.Prime) (F : PadicField.{g} ℓ)
    (G : Index (Quadratic W)) (_ : IsTopologicalGroup G.Weil) (ν : WeilNorm G.Weil)
    (B : PacketTable.{u,v,w,i,g,r,o} G.extension) (T : B.GeneralLinear)
    (x : G.PlusParam) (p : PositivePresentation B ν x)
    (H : Type b) (_ : AddCommGroup H) (q : H →+ (B.P p.residual).family.Full)
    (E : T.FieldCharts F) (P : p.PositiveParabolic T)
    (_ : NonarchimedeanGroup (connected (B.Y.group P.target)).X)
    (_ : SecondCountableTopology (connected (B.Y.group P.target)).X)
    (_ : SecondCountableTopology (connected (B.group p.residual)).X)
    (_ : ∀ k, SecondCountableTopology (T.group (p.gl k).dim).X)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (dg : Measure (p.linearGroup T)) (_ : dg.IsHaarMeasure)
    (C : P.P.Coordinates (dg.prod (connected (B.group p.residual)).haar)),
    Generic.PresentsConnected (B.P p.residual) q ∧ p.ExtensionRange E ∧
    D.PrincipalCoverage p.residual ∧ D.PointECR1 p.residual ∧ D.PointECR2 p.residual ∧
    let M := B.group p.residual
    let L := connected (B.Y.group P.target)
    ∃ (c : (connected M).X → (connected M).X) (U : OpenSubgroup L.X)
      (σ : L.X ≃ₜ* L.X) (Z : L.IdentityTest → ℂ) (s : ℂ),
      p₀ = ⟨L,U,Z⟩ ∧ p.ResidualSymmetry c ∧ Function.Involutive σ ∧ s ≠ 0 ∧
      (∀ t : SchwartzBruhat (connected M).X, (∀ y, t (c y) = t y) →
        ∃ d, D.TensorValue p.residual (B.P p.residual).sArthur (M.zeroTest t) d) ∧
      L.OnLevels U σ (fun f =>
        (∀ m y, C.constant f.val (m, c y) = C.constant f.val (m, y)) ∧
        ∀ (R : B.InducingRow p.residual q) (ha : IsAdmissible (p.linearRep E)) z,
          LeviValue R E P D C ha f z → Z f = s * z)

end OutsidePlace

/-- Only the shifted origin is required to factor. The final coordinate
can include the unvaried places along with the archimedean ones. -/
def OutsideSpace.FactoredOrigin {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    (S : OutsideSpace μ) (Λ : S.tests →ₗ[ℂ] ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → OutsidePlace.{g})
    (_ : ∀ i, SigmaFinite (p i).group.haar)
    (Z : Type) (_ : Group Z) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
    (_ : SecondCountableTopology Z) (_ : MeasurableMul₂ Z) (_ : MeasurableInv Z)
    (ν : Measure Z) (_ : SigmaFinite ν) (_ : ν.IsMulLeftInvariant) (_ : ν.IsInvInvariant)
    (A : OutsideCoordinates (fun i => (p i).group) μ ν)
    (T : OutsideSpace ν) (L : T.tests →ₗ[ℂ] ℂ) (K : Subgroup Z)
    (J : Type j) (_ : Fintype J) (R : J → LocalAction.{h} Z) (j₀ : J) (d : ℂ),
    A.Admits S T (fun i => (p i).level) ∧
    A.Factors S T Λ (fun i => (p i).value) L ∧
    (∀ i₀, (p i₀).Single.{g,r} ∨ (p i₀).Bounded.{u,v,w,i,g,r,o,a} ∨
      (p i₀).Enlarged.{u,v,w,i,g,r,o,b,a}) ∧
    d ≠ 0 ∧ T.Approximates K ∧ (∀ k ∈ K, (R j₀).ρ k (R j₀).unit = (R j₀).unit) ∧
    (∀ (j : J) (f : T.roots), IsTraceClass ((R j).act ν f.val)) ∧
    (∀ s ∈ T.products, L s = d * ∑ j, operatorTrace ((R j).act ν s.val))

/-- The shifted origin has nonzero restriction to the product span. -/
def OutsideProductStatement : Prop :=
  ∀ {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    (S : OutsideSpace μ) (Λ : S.tests →ₗ[ℂ] ℂ),
    S.FactoredOrigin.{u,v,w,i,g,r,o,b,a,h,j,l} Λ → ∃ s ∈ S.products, Λ s ≠ 0

end Langlands.Endoscopy.Classification
