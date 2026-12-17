import Langlands.Endoscopy.SimultaneousTransfer
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Ordinary, stable and endoscopic weighted forms in hyperspecial coordinates -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w

/-- A linear form on distributions in the coordinates of the orbital quotient. -/
abbrev Form (A : Tests.{u,v}) := Module.Dual ℂ (Module.Dual ℂ A.Q)

/-- Haar measure normalized on a specified compact open subgroup. -/
structure UnitVolume (G : Type u) [Group G] [TopologicalSpace G] [MeasurableSpace G] where
  K : Subgroup G
  isOpen : IsOpen (K : Set G)
  isCompact : IsCompact (K : Set G)
  μ : Measure G
  haar : μ.IsHaarMeasure
  volume : μ (K : Set G) = 1

/-- Ambient space, normalized measure, a point of the chosen twisted compact
open, and the weighted orbital integral in linear coordinates. -/
structure Ordinary (A : Tests.{u,v}) where
  G : Type u
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  measure : UnitVolume G
  X : Type u
  space : TwistedSpace G X
  point : X
  normalizes : measure.K.map (space.ad point).toMonoidHom = measure.K
  J : Measure G → (X → ℂ) →ₗ[ℂ] Form A

attribute [instance] Ordinary.group Ordinary.top Ordinary.topGroup Ordinary.meas Ordinary.borel

variable {A B : Tests.{u,v}}

/-- Hyperspecial coset in the twisted space. -/
def Ordinary.coset (D : Ordinary A) : Set D.X :=
  (D.space.chart D.point) '' (D.measure.K : Set D.G)

/-- The specialization of the weighted orbital integral to the unit test. -/
def Ordinary.r (D : Ordinary A) : Form A :=
  D.J D.measure.μ (D.coset.indicator fun _ => 1)

/-- Weighted evaluation on the transpose of Levi transfer. -/
def Ordinary.transferred (D : Ordinary A) (T : A.Q →ₗ[ℂ] B.Q) : Form B :=
  D.r.comp T.dualMap

/-- A chosen linear lift to auxiliary distributions and its central translates.
Successive auxiliary groups can be represented by a product of central tori. -/
structure Auxiliary (B : Tests.{u,v}) where
  aux : Tests.{u,v}
  ordinary : Ordinary aux
  C : Type u
  [comm : CommGroup C]
  [top : TopologicalSpace C]
  [topGroup : IsTopologicalGroup C]
  [meas : MeasurableSpace C]
  [borel : BorelSpace C]
  measure : UnitVolume C
  χ : C →* ℂˣ
  unramified : ∀ c ∈ measure.K, χ c = 1
  lift : Module.Dual ℂ B.Q →ₗ[ℂ] Module.Dual ℂ aux.Q
  translate : C →* Module.End ℂ (Module.Dual ℂ aux.Q)
  integrable : ∀ δ, Integrable (fun c => (↑(χ c) : ℂ)⁻¹ *
    ordinary.r (translate c (lift δ))) measure.μ

attribute [instance] Auxiliary.comm Auxiliary.top Auxiliary.topGroup Auxiliary.meas Auxiliary.borel

/-- Translate of a lifted distribution. -/
def Auxiliary.atCenter (D : Auxiliary B) (c : D.C) := (D.translate c).comp D.lift

/-- Inverse-character average of the ordinary term on the auxiliary space. -/
def Auxiliary.average (D : Auxiliary B) : Form B where
  toFun δ := ∫ c, (↑(D.χ c) : ℂ)⁻¹ * D.ordinary.r (D.translate c (D.lift δ)) ∂D.measure.μ
  map_add' δ ε := by
    simp only [map_add, mul_add]
    exact integral_add (D.integrable δ) (D.integrable ε)
  map_smul' a δ := by
    simp only [map_smul, RingHom.id_apply, mul_smul_comm, integral_smul]

/-- Tree of stable subtractions on the common stable Levi dual. Each edge
indexes a proper elliptic endoscopic term. Distinct paths may use different
auxiliary identifications. -/
structure Tower (B : Tests.{u,v}) where
  Node : Type w
  dim : Node → ℕ
  data : Node → Auxiliary B
  Proper : Node → Type w
  [finite : ∀ n, Fintype (Proper n)]
  child : ∀ n, Proper n → Node
  decreases : ∀ n i, dim (child n i) < dim n
  weight : ∀ n, Proper n → ℚ

attribute [instance] Tower.finite

/-- Stable form defined by induction on the dimension parameter. -/
def Tower.s (D : Tower B) (n : D.Node) : Form B :=
  (D.data n).average - ∑ i : D.Proper n, (D.weight n i : ℂ) • D.s (D.child n i)
termination_by D.dim n
decreasing_by exact D.decreases _ _

/-- Sum over the elliptic lifts of the Levi parameter. -/
def Tower.rE {I : Type w} [Fintype I] (D : Tower.{u,v,w} B) (root : I → D.Node)
    (weight : I → ℚ) : Form B :=
  ∑ i, (weight i : ℂ) • D.s (root i)

end Langlands.Endoscopy.Weighted.Unramified
