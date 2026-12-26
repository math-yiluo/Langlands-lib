import Langlands.Stabilization.Descent.DescentForward
import Langlands.Stabilization.Descent.DescentParameters

/-! # The datum component of the parameter fibre in MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter Global GeometricCoefficients InertiaDiagram

namespace DescentFibre

variable {F : Type} [Field F] [NumberField F]

abbrev Outside (V : Finset (Place F)) := {v : FinitePlace F // (Sum.inr v : Place F) ∉ V}

/-- Local inertia mapped into the ambient Weil group. -/
def inertia (X : Triplet F) {V : Finset (Place F)} (v : Outside V) :
    X.base.weilInertia v.val →* X.base.W :=
  (X.base.localization (.inr v.val)).toMonoidHom.comp (X.base.weilInertia v.val).subtype

/-- Arithmetic and geometric inputs for a common diagram over the specified first edge. -/
structure Model (X : Triplet F) (V : Finset (Place F)) (R : DescentChart X.L)
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] (P : InertiaCover X.L A C)
    {S : Type} [CommGroup S] (π : R.B →* S) (s₀ : S) where
  a : X.base.W → R.T
  central : ∀ w, R.p (a w) = 1
  represents : R.j ∘ a = X.a
  kills : ∀ x, π (R.C.d x) = 1
  contains : center X.base.L ≤ R.j.range
  differential : ∃ g : R.A → ComplexGL X.L.n, Continuous g ∧ ∀ x, g (R.q x) = R.j (x * (R.θ x)⁻¹)
  closed : IsClosed (X.L.dual : Set (ComplexGL X.L.n))
  semisimple : ∀ s, π (R.p s) = s₀ → Module.End.IsSemisimple (Matrix.toLin' (R.j s * X.L.twist).val)
  maximal : ∀ s, π (R.p s) = s₀ → R.MaximalFixed s
  lift : ∀ t : X.base.W → R.T, Continuous (R.q ∘ t) →
    (∀ w v, R.q (t (w*v)) = R.q (t w) * R.C.act₀ w (R.q (t v))) → R.HasLift t
  localDiagram : ∀ v : Outside V, InertiaDiagram R P (inertia X v)
  covers : ∀ v s, π (R.p s) = s₀ → (localDiagram v).Covers s

variable {X : Triplet F} {V : Finset (Place F)} {R : DescentChart X.L}
  {S : Type} [CommGroup S]

/-- The presented global data before passage to torus equivalence. -/
structure Presented (X : Triplet F) (V : Finset (Place F)) (R : DescentChart X.L)
    (π : R.B →* S) (s₀ : S) where
  G : X.Datum
  d : R.Presentation G
  outside : X.UnramifiedOutside G V
  first : π (R.p d.s) = s₀

variable {π : R.B →* S} {s₀ : S}

def related (d e : Presented X V R π s₀) : Prop := ∃ x, d.G.IsEquivalence e.G (R.j x)

/-- Cut out the fibre by the image of each map from the fixed covering classes. -/
def condition [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
    (M : Model X V R P π s₀) (p₁ : R.Parameters →* S)
    (p₂ : R.Parameters →* ((X.base.W → R.T) ⧸ R.localKernel X.base.localization))
    (r : ∀ v : Outside V, R.Parameters →* LocalClasses R (inertia X v))
    (φ : ∀ v : Outside V, (M.localDiagram v).FixedClasses →* LocalClasses R (inertia X v)) :
    Set R.Parameters :=
  DescentParameters.fibre p₁ p₂ r (fun v => (φ v).range) s₀ (R.localClass X.base.localization M.a)

end DescentFibre

open DescentFibre

/-- Explicit realization of the parameter fibre by torus classes of presented data. -/
def DescentFibreStatement : Prop :=
  DescentEdgesStatement → DescentRestrictionStatement → DescentForwardStatement →
  DescentRealizationStatement → DescentSectionStatement.{0,0,0} → DescentInertiaStatement →
  DescentChartStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F) (V : Finset (Place F))
    (R : DescentChart X.L) [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] (P : InertiaCover X.L A C)
    {S : Type} [CommGroup S] (π : R.B →* S) (s₀ : S) (M : Model X V R P π s₀),
    ∃ (p₁ : R.Parameters →* S)
      (p₂ : R.Parameters →* ((X.base.W → R.T) ⧸ R.localKernel X.base.localization))
      (r : ∀ v : Outside V, R.Parameters →* LocalClasses R (inertia X v))
      (φ : ∀ v : Outside V, (M.localDiagram v).FixedClasses →* LocalClasses R (inertia X v)),
      (∀ x : R.liftedCycles, p₁ (R.parameter x) = π (R.p x.val.2) ∧
        p₂ (R.parameter x) = R.localClass X.base.localization (R.connecting x.val) ∧
        ∀ v, r v (R.parameter x) = QuotientGroup.mk' _ (restrictPair R (inertia X v) (R.project x.val))) ∧
      (∀ v (a : (M.localDiagram v).eligible) (b : X.base.weilInertia v.val → A),
        (∀ w, b w * (P.τ (b w))⁻¹ = (M.localDiagram v).ρ w a.val * a.val⁻¹) →
          φ v a = (M.localDiagram v).localPair b a.val) ∧
      ∃ e : Quot (@related F _ _ X V R S _ π s₀) ≃ ↥(condition M p₁ p₂ r φ),
        ∀ d : Presented X V R π s₀, ∃ h : R.C.IsCycle d.d.pair,
          (e (Quot.mk _ d)).val = R.parameter ⟨(d.d.t,d.d.s),h⟩

end Langlands.Stabilization.Descent
