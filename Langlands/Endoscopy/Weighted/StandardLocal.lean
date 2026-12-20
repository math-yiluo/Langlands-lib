import Langlands.Endoscopy.Weighted.InducedCharacter
import Langlands.Endoscopy.Weighted.InducedDiagram

/-! # Standard weighted fundamental lemma for Lie algebras -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- Invariance of the metric under the full Weyl group and the splitting
quotient acting on the common torus. -/
structure InvariantFrame (σ : Γ →* D.datum.Aut) (e : V ≃ₗ[ℝ] RealCocharacters D) : Prop where
  weyl (w : D.X ≃ₗ[ℤ] D.X) (hw : w ∈ leviWeyl D Set.univ) (v : V) :
    ‖e.symm (LinearEquiv.congrLeft ℝ ℝ (w.baseChange ℤ ℚ _ _) (e v))‖ = ‖v‖
  galois (γ : Γ) (v : V) :
    ‖e.symm (LinearEquiv.congrLeft ℝ ℝ ((σ γ).weightEquiv.baseChange ℤ ℚ _ _) (e v))‖ = ‖v‖

/-- Pinning and both Haar normalizations for a quasi-split ambient
group and its Levi. -/
structure LocalLieFamily.Normalized {C : LocalLevi π σ M} (U : LocalLieFamily C e) : Prop where
  ambient : IsQuasiSplit C.G
  levi : IsQuasiSplit C.M
  integral : U.Integral
  standard : U.Standard

namespace RootInduction

/-- An invariant regular direction selects a stable chamber for the
endoscopic Levi even when the outer parameter sum is empty. -/
def HasChamber (_E : RootInduction ρ σ S M) : Prop :=
  ∃ y : D.Y, (∀ g, (ρ g).coweightEquiv y = y) ∧
    ∀ i ∈ S, D.datum.toLinearMap (D.datum.root i) y ≠ 0

/-- The local models of the ordinary pair and the induced pairs, with
the ordinary character over each endoscopic parameter. -/
structure LocalData (E : RootInduction ρ σ S M) (A : InducedDiagram E)
    (π : UnramifiedQuotient F Γ) (e : V ≃ₗ[ℝ] RealCocharacters D) where
  C : LocalLevi π σ M
  U : LocalLieFamily C e
  character : ∀ b : RegularParameter π ρ S, (U.family.data (E.image b)).C → ℂ
  isCharacter (b : RegularParameter π ρ S) : E.IsCharacter U b (character b)
  Ci : ∀ i : E.Row, LocalLevi π (A i).η (A i).T
  Ui : ∀ i : E.Row, LocalLieFamily (Ci i) ((A i).frame e)

namespace LocalData

variable {E : RootInduction ρ σ S M} {A : InducedDiagram E}

def ofFamilies {C : LocalLevi π σ M} (U : LocalLieFamily C e)
    (hM : IsQuasiSplit C.M) (h : InducedCharacterStatement E U)
    {Ci : ∀ i : E.Row, LocalLevi π (A i).η (A i).T}
    (Ui : ∀ i : E.Row, LocalLieFamily (Ci i) ((A i).frame e)) : E.LocalData A π e where
  C := C
  U := U
  character b := (h hM b).exists.choose
  isCharacter b := (h hM b).exists.choose_spec
  Ci := Ci
  Ui := Ui

variable (L : E.LocalData A π e)

def realization : (E.diagram A).Realization π where
  image := E.image
  projects := E.projects
  ordinary := L.U.family
  character := L.character
  induced i := (L.Ui i).family

theorem supported (h : ToralIntegralStatement.{u}) : L.realization.Supported :=
  ⟨L.U.supported h, fun i => (L.Ui i).supported h⟩

/-- The equation with the actual coset of elliptic parameters and the
fixed centre indices of the root induction. -/
def Equation (b : RegularParameter π ρ S) : Prop :=
  L.U.family.value (E.image b) (L.character b) = (E.lifts.leviIndex : ℂ) *
    ∑ q : E.lifts.inducedElliptic, (E.lifts.ambientIndex q : ℂ)⁻¹ *
      E.tower.stable (fun i => (L.Ui i).family.value ((A i).restrict.map b) (fun _ => 1))
        (E.entry q)

theorem equation_iff (b : RegularParameter π ρ S) :
    L.Equation b ↔ L.realization.Equation b := Iff.rfl

theorem all_iff_integral (h : ToralIntegralStatement.{u}) :
    (∀ b, L.Equation b) ↔ ∀ b : IntegralRegularParameter π ρ S, L.Equation b.val :=
  L.realization.all_iff_integral (L.supported h)

end LocalData
end RootInduction

/-- Halleck-Dubé, Theorem 16.6, over a local field of positive characteristic. -/
def StandardLocalIdentity {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
    (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p] : Prop :=
  (¬ p ∣ Nat.card D.datum.weylGroup) → (¬ p ∣ Nat.card Γ) →
    E.HasChamber → InvariantFrame σ e → L.U.Normalized → (∀ i, (L.Ui i).Normalized) →
      ∀ b : IntegralRegularParameter π ρ S, L.Equation b.val

end Langlands.Endoscopy.Weighted
