import Langlands.Stabilization.Descent.DescentFibre
import Langlands.Stabilization.Descent.DescentLocalClass

/-! # The three character tests on the presented parameter fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy Endoscopy.MW Endoscopy.Nonstandard Global GeometricCoefficients
open DescentFibre InertiaDiagram DescentParameters DescentDiagram
open scoped Classical RestrictedProduct

namespace DescentCharacterFibre

/-- The first character pairing is on the fixed points of the quotient torus. -/
def fixed {W S : Type} [Group W] [CommGroup S] (σ : W →* MulAut S) : Subgroup S where
  carrier := {x | ∀ w, σ w x = x}
  one_mem' := fun w => map_one _
  mul_mem' := fun {a b} ha hb w => by rw [map_mul, ha w, hb w]
  inv_mem' := fun {a} ha w => by rw [map_inv, ha w]

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
  {R : DescentChart X.L} [IsTopologicalGroup R.A]
  {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
  {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}

/-- The maps on the two cohomological targets and the inertia maps, specified
on representatives in a single torus diagram. -/
structure Edges (M : Model X V R P π s₀) (σ : X.base.W →* MulAut S) where
  H : Subgroup (R.AmbientClasses X.base.localization)
  p₁ : R.Parameters →* fixed σ
  p₂ : R.Parameters →* H
  s : fixed σ
  a : H
  first : s.val = s₀
  second : a.val = R.localClass X.base.localization M.a
  r : ∀ v : Outside V, R.Parameters →* LocalClasses R (inertia X v)
  φ : ∀ v : Outside V, (M.localDiagram v).FixedClasses →* LocalClasses R (inertia X v)
  formulas : ∀ x : R.liftedCycles, (p₁ (R.parameter x)).val = π (R.p x.val.2) ∧
    (p₂ (R.parameter x)).val = R.localClass X.base.localization (R.connecting x.val) ∧
    ∀ v, r v (R.parameter x) = QuotientGroup.mk' _ (restrictPair R (inertia X v) (R.project x.val))
  covering : ∀ v (a : (M.localDiagram v).eligible) (b : X.base.weilInertia v.val → A),
    (∀ w, b w * (P.τ (b w))⁻¹ = (M.localDiagram v).ρ w a.val * a.val⁻¹) →
      φ v a = (M.localDiagram v).localPair b a.val

variable {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S} (E : Edges M σ)

/-- The simultaneous character equations on the image of the presented data. -/
def Edges.Tests (p : Quot (@related F _ _ X V R S _ π s₀) → R.Parameters) : Prop :=
  ∀ (G : Place F → Type) [∀ v, CommGroup (G v)] [∀ v, TopologicalSpace (G v)]
    (K : ∀ v, Subgroup (G v)) (U : Outside V → Type) [∀ v, CommGroup (U v)]
    [∀ v, TopologicalSpace (U v)] (Q₁ Q₂ Q : Type) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
    (b : (Πʳ v, [G v, K v]) →* Q₂) (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ v, U v) →ₜ* Q)
    (dual : R.Parameters →* (Q →ₜ* ℂˣ)) (d₁ : fixed σ →* (Q₁ →* ℂˣ))
    (d₂ : ∀ v, E.H →* (G v →* ℂˣ)),
    Continuous b → Function.Surjective b → Function.Injective d₁ →
    (∀ v (a : X.base.W → R.T) (ha : R.localClass X.base.localization a ∈ E.H),
      d₂ v ⟨_,ha⟩ = 1 → ∃ y : R.T, R.p y = 1 ∧ ∀ w,
        a (X.base.localization v w) = y * (R.σ (X.base.localization v w) y)⁻¹) →
    (∀ z x, dual z (q₁ x) = d₁ (E.p₁ z) x) →
    (∀ z v x, dual z (q₂ (b (RestrictedProduct.mulSingle K v x))) = d₂ v (E.p₂ z) x) →
    (∀ z v, E.r v z ∈ (E.φ v).range ↔ ∀ x, dual z (q₃ (Pi.mulSingle v x)) = 1) →
    (∀ z, z ∈ homogeneous E.p₁ E.p₂ E.r (fun v => (E.φ v).range) ↔
      imageGroup q₁ q₂ q₃ ≤ (dual z).toMonoidHom.ker) ∧
    ∀ (ω₁ : Q₁ →ₜ* ℂˣ) (ω₂ : Q₂ →ₜ* ℂˣ),
      ω₁.toMonoidHom = d₁ E.s → (∀ v x, ω₂ (b (RestrictedProduct.mulSingle K v x)) = d₂ v E.a x) →
      (∀ z, z ∈ Set.range p ↔
        (dual z).toMonoidHom.comp q₁.toMonoidHom = ω₁.toMonoidHom ∧
        (dual z).toMonoidHom.comp q₂.toMonoidHom = ω₂.toMonoidHom ∧
        (dual z).toMonoidHom.comp q₃.toMonoidHom = 1) ∧
      ∀ j z, z ∈ Set.range p ↔ z / p j ∈ homogeneous E.p₁ E.p₂ E.r (fun v => (E.φ v).range)

end DescentCharacterFibre

/-- MW VII.6.4–6 and VII.7.9 in a common diagram of presented data, assuming
local pairings and their compatibility on the three factors. -/
def DescentCharacterFibreStatement : Prop :=
  DescentFibreStatement → DescentEdgesStatement → DescentRestrictionStatement →
  DescentForwardStatement → DescentRealizationStatement → DescentSectionStatement.{0,0,0} →
  DescentInertiaStatement → DescentChartStatement.{0,0,0} → CentralClassStatement →
  DescentLocalClassStatement → DescentParametersStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F) (V : Finset (Place F))
    (R : DescentChart X.L) [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] (P : InertiaCover X.L A C)
    {S : Type} [CommGroup S] (π : R.B →* S) (s₀ : S) (M : Model X V R P π s₀)
    (σ : X.base.W →* MulAut S) (D : BasedDatum.{0,0,0}) (ρ : X.base.W →* MulAut (dualCentre D))
    (Z : CentreCoordinates D ρ X.base.L),
    (∀ w x, π (R.C.act₁ w x) = σ w (π x)) → (∀ w, σ w s₀ = s₀) →
    ∃ (E : DescentCharacterFibre.Edges M σ) (p : Quot (@related F _ _ X V R S _ π s₀) → R.Parameters),
      R.CentralImage X.base.localization D ρ Z E.H ∧ Function.Injective p ∧
      (∀ d : Presented X V R π s₀, ∃ h : R.C.IsCycle d.d.pair,
        p (Quot.mk _ d) = R.parameter ⟨(d.d.t,d.d.s),h⟩) ∧
      (∀ z, z ∈ Set.range p ↔ z ∈ fibre E.p₁ E.p₂ E.r (fun v => (E.φ v).range) E.s E.a) ∧
      E.Tests p

end Langlands.Stabilization.Descent
