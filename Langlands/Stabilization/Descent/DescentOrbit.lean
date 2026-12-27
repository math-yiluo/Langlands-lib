import Langlands.Stabilization.Descent.DescentPrimitive

/-! # The geometric element and its local double classes in MW VII.6.9 (14) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v

namespace DescentOrbit

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

/-- Twisted conjugation on geometric adelic points, the central correction,
and the adelic parameter to be realized. -/
structure Model (P : DescentPrimitive Γ) where
  G : Type u
  E : Type u
  [groupG : Group G]
  [galG : MulDistribMulAction Γ G]
  [galE : MulAction Γ E]
  [conj : MulAction G E]
  [compat : SMulDistribClass Γ G E]
  π : P.A →* G
  geometric : Subgroup G
  z : G
  η : E
  d : E

attribute [instance] Model.groupG Model.galG Model.galE Model.conj Model.compat

variable {P : DescentPrimitive Γ} (M : Model P)

/-- Geometric hypotheses on the conjugation action at the end of (13). -/
def Model.Laws : Prop :=
  (∀ (σ : Γ) a, M.π (σ • a) = σ • M.π a) ∧
  (∀ s, M.π (P.ambient.j s) ∈ M.geometric) ∧
  M.z ∈ M.geometric ∧ M.z ∈ Subgroup.center M.G ∧
  (∀ b, M.π (P.j b) • M.η = M.η) ∧ (∀ σ : Γ, σ • M.d = M.d) ∧
  M.π P.g • M.d = M.z⁻¹ • M.η

/-- The discrepancy of the two actions on the transported centralizer is
inner, witnessed by a geometric point in the covering centralizer. -/
def Model.Inner (r : M.G) : Prop :=
  ∀ σ : Γ, ∃ b ∈ P.geometric, ∀ y ∈ (P.j.range.map M.π),
    let w := M.π ((P.j (boundary Γ P.x σ))⁻¹ * P.u σ) * (σ • r) * r⁻¹
    w * y * w⁻¹ = M.π (P.j b) * y * (M.π (P.j b))⁻¹

/-- One local comparison. `I` is the allowed left subgroup and `F` the
rational right subgroup. `r` is the original local representative. -/
structure Place where
  H : Type u
  X : Type u
  [grp : Group H]
  [act : MulAction H X]
  ev : M.G →* H
  loc : M.E → X
  I : Subgroup H
  F : Subgroup H
  T : Subgroup H
  r : H
  t : H
  k : H

attribute [instance] Place.grp Place.act

variable {M} (L : Place M)

/-- The local decompositions after transport from VII.6.7–8, and subgroup
conditions in the final comparison on p. 868. -/
def Place.Laws : Prop :=
  (∀ y x, L.loc (y • x) = L.ev y • L.loc x) ∧
  (∀ b, L.ev (M.π (P.j b)) ∈ L.I) ∧
  (∀ h : fixedGroup Γ P.A, L.ev (M.π h.val) ∈ L.F) ∧
  (∀ i ∈ L.I, i • L.loc M.η = L.loc M.η) ∧
  (∀ y ∈ L.T, y • L.loc M.η = L.loc M.η → y ∈ L.I) ∧
  L.ev M.z ∈ L.T ∧ L.t ∈ L.T ∧ L.r • L.loc M.d = L.loc M.η ∧
  L.ev (M.π P.g) = L.t * L.r * L.k ∧ L.r * L.k * L.r⁻¹ ∈ L.I

/-- In the local double orbit of the original parameter. -/
def Place.Matches (r : M.G) : Prop := ∃ i ∈ L.I, ∃ f ∈ L.F, L.ev r = i * L.r * f

/-- The geometric representatives satisfying rationality, innerness and
the prescribed double orbit at every place. -/
def Model.fibre (M : Model P) {ι : Type v} (V : ι → Place M) : Set M.G :=
  {r | r ∈ M.geometric ∧ (∀ σ : Γ, σ • (r⁻¹ • M.η) = r⁻¹ • M.η) ∧ M.Inner r ∧
    ∀ i, (V i).Matches r}

end DescentOrbit

open DescentOrbit

/-- Construction of a representative in the rational fibre using (13). -/
def DescentOrbitStatement : Prop :=
  DescentPrimitiveStatement.{u} → ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {P : DescentPrimitive Γ} (M : Model P) {ι : Type v} (V : ι → DescentOrbit.Place M),
    P.Points → P.Comparison → P.Principles → M.Laws → (∀ i, (V i).Laws) →
    (∀ i, (V i).ev M.z * (V i).t ∈ (V i).I) ∧
    ∃ (a : P.B) (r : P.S) (h : fixedGroup Γ P.A),
      P.g = P.j a * P.ambient.j r * h.val ∧
      let y := M.z * M.π (P.ambient.j r)
      y⁻¹ • M.η = M.π h.val • M.d ∧ y ∈ M.fibre V

end Langlands.Stabilization.Descent
