import Langlands.Endoscopy.Weighted.EllipticCenterGeometry
import Langlands.Endoscopy.Weighted.PairedRegularIdentity
import Langlands.Endoscopy.Weighted.PlacedDescentCoefficient
import Langlands.Endoscopy.Weighted.ProjectedToralPair

/-! # The paired Lie comparisons on the common set of elliptic parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection

universe u v w t

variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
  {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace EllipticCenterGeometry

variable (C : EllipticCenterGeometry D K B Γ X)

/-- The first ambient datum before projection off its center. -/
abbrev epsilonAt (x : X.Common) := C.Lε x.val.1 (X.forward x.val.1 x.val.2)

/-- The second ambient datum, at the projected lift. -/
abbrev barredAt (x : X.Common) :=
  (C.barred x.val.2).Gs ((X.proj x.val.2).project x.val.1)

end EllipticCenterGeometry

/-- The two simply connected groups and the projected parameters at the
same common index. The toral equation is on the original vectors. -/
structure InducedPair (C : EllipticCenterGeometry D K B Γ X)
    (π : UnramifiedQuotient F Γ) (x : X.Common) where
  first : BasedDatum.{0,0,0}
  second : BasedDatum.{0,0,0}
  ψ : Isogeny first second
  ρ : CommonAction ψ Γ
  M : LeviPair ρ
  coroots : DescentCorootData C.Mε.placement (C.epsilonAt x).placement
    (C.barredAt x).placement C.Mε.action (C.epsilonAt x).action (C.barredAt x).action C.f M
  Y : CoverProjection (C.epsilonAt x).datum first (SeparableClosure F)
  Ybar : CoverProjection (C.barredAt x).datum second (SeparableClosure F)
  φ : (C.epsilonAt x).datum.X →+
    (C.barredAt x).datum.X × Module.Dual ℤ (centralLattice K)
  z : CenterTangent K (SeparableClosure F)
  square : ProjectionSquare K ψ Y.characters Ybar.characters φ
  denominator : UnitCokernel (ringChar (LocalField.ResidueField F))
    (centralPull (C.epsilonAt x).datum)
  original : Y.value = (Ybar.value.coprod z).comp φ
  b₁ : RegularParameter π ρ.first M.first
  b₂ : RegularParameter π ρ.second M.second
  represents₁ : toralOrbit M.first Y.point = b₁.val
  represents₂ : toralOrbit M.second Ybar.point = b₂.val
  units : ToralUnits ψ (SeparableClosure F)
  j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second
  transport : MapsRegularParameters M π units j

namespace InducedPair

variable {C : EllipticCenterGeometry D K B Γ X} {π : UnramifiedQuotient F Γ}
  {x : X.Common} (I : InducedPair C π x)

/-- The functions on the two full regular parameter spaces. -/
structure Values where
  first : RegularParameter π I.ρ.first I.M.first → ℂ
  second : RegularParameter π I.ρ.second I.M.second → ℂ

/-- The coefficient from the covered pair and the inverse relative index
are both computed from the two terms of the common expansion. -/
def CorrectedRatio (P : FixedCenterDiagram (DualTorus D) (DualTorus B)) : Prop :=
  P.cJ (X.dI x.val.2) ≠ 0 ∧
  P.cI (X.dI x.val.2) / P.cJ (X.dI x.val.2) =
    ((relativeIndex I.coroots.S₁ I.coroots.S₂)⁻¹ : ℚ) ∧
  P.cI (X.dI x.val.2) / P.cJ (X.dI x.val.2) = (I.ρ.coefficient I.M : ℝ)

/-- Pass from the two projected vectors to the rational regular parameters. -/
theorem corresponds [CharZero F] (hp : ProjectedToralPairStatement.{t}) :
    I.j I.b₁ = I.b₂ := by
  obtain ⟨n, hn, h⟩ := I.denominator
  have hn' : n ≠ 0 := fun e => hn (e ▸ dvd_zero _)
  have hpt := hp I.ψ I.units I.Y I.Ybar I.φ I.z I.square ⟨n, hn', h⟩ I.original
  apply Subtype.ext
  rw [← I.transport _ _ I.represents₁, hpt, I.represents₂]

/-- Use the center realization and the two finite indices from reindexing
to feed the annihilator calculation at the Jacobian of this very index. -/
theorem inputs (h : PlacedDescentCoefficientStatement I.coroots)
    {P : FixedCenterDiagram (DualTorus D) (DualTorus B)} (hr : C.Realizes x P)
    (hb : P.barL.relIndex P.barLs ≠ 0) (hf : P.fiberIndex ≠ 0) :
    DescentCoefficientInputs I.coroots P (X.dI x.val.2) := by
  exact h P hr.epsilon hr.centers.epsilonLevi
    (hr.centers.barredInduced.trans ((C.barred x.val.2).fixGs _)) hr.projection
    hr.T₀ hr.U hr.finiteV hb hf _ x.property.2.2.1

/-- At the fixed diagram the two coefficient computations and the
application to stable values use the very same pair of lattices. -/
theorem compare
    (hc : ∀ {Ω : Type} [Fintype Ω] (m : SimpleCorootMatching I.M Ω),
      DescentCoefficientStatement m (FixedCenterCharacters.X C.Mε.datum
        ((basedAutomorphisms C.Mε.datum.datum C.Mε.datum.base).subtype.comp C.Mε.action)))
    {P : FixedCenterDiagram (DualTorus D) (DualTorus B)}
    (hi : DescentCoefficientInputs I.coroots P (X.dI x.val.2))
    (S : I.Values) (hj : I.j I.b₁ = I.b₂)
    (hs : PairedRegularIdentity I.M π I.j S.first S.second) :
    I.CorrectedRatio P ∧
    (P.cI (X.dI x.val.2) : ℂ) * S.second I.b₂ =
      (P.cJ (X.dI x.val.2) : ℂ) * S.first I.b₁ := by
  obtain ⟨⟨Ω, ⟨f⟩, ⟨m⟩⟩, ⟨e, he, he₁, he₂⟩, _, _, _, _, _, h₁, h₂, hf₁, hf₂,
    _, _, hJ, hr⟩ := hi
  obtain ⟨_, hinv, hcoef, happly⟩ :=
    hc m I.coroots.S₁ I.coroots.S₂ _ e he he₁ he₂ h₁ h₂ hf₁ hf₂
  refine ⟨⟨hJ, hr.trans (congrArg Rat.cast hinv), hr.trans (congrArg Rat.cast hcoef)⟩,
    (happly _ _ hJ hr _ _).mpr ?_⟩
  rw [hs I.b₁, hj]

end InducedPair

/-- From the two central projection evaluations and the nonstandard
identity on every induced pair to equality of the two descent sums. -/
def InducedPairsStatement : Prop :=
  ∀ {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
    {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype Λ]
    (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ)
    [Fintype X.twisted.inducedElliptic] [∀ L, Fintype (X.barred L).inducedElliptic]
    [∀ q, Fintype (X.Epsilon q)] [Fintype X.Common]
    (C : EllipticCenterGeometry D K B Γ X),
    LeviCentralizerSpaces X C.a →
    ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (π : UnramifiedQuotient F Γ)
      (I : ∀ x : X.Common, InducedPair C π x) (S : ∀ x, (I x).Values)
      (sI : ∀ L, (X.barred L).inducedElliptic → ℂ)
      (sJ : ∀ q : X.twisted.inducedElliptic, X.Epsilon q.val → ℂ),
      (∀ x, sI (X.eI x).1 (X.eI x).2.val = (S x).second (I x).b₂) →
      (∀ x, sJ (X.eJ x).1 (X.eJ x).2.val = (S x).first (I x).b₁) →
      (∀ x, PairedRegularIdentity (I x).M π (I x).j (S x).first (S x).second) →
      (∀ x, (I x).j (I x).b₁ = (I x).b₂) ∧
      (∃ P : X.Common → FixedCenterDiagram (DualTorus D) (DualTorus B),
        ∀ x, C.Realizes x (P x) ∧ (I x).CorrectedRatio (P x) ∧
          ((P x).cI (X.dI x.val.2) : ℂ) * sI (X.eI x).1 (X.eI x).2.val =
          ((P x).cJ (X.dI x.val.2) : ℂ) * sJ (X.eJ x).1 (X.eJ x).2.val) ∧
      barredDescentSum X.barred X.dI sI =
        epsilonDescentSum X.twisted X.Epsilon X.dJ C.Z sJ

end Langlands.Endoscopy.Weighted
