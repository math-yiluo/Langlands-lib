import Langlands.Stabilization.Local.TwistedTerms
import Langlands.Endoscopy.MW.CentralClass

/-! # From twisted two-term classes to the central Weil class -/

noncomputable section
namespace Langlands.Stabilization.Local.CentralImage

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW
open DualTwist TwistedTerms WeilLocalization

variable {Γ : Type*} [Group Γ] {W : Type} [Group W] [TopologicalSpace W]
  {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {q : W →* Γ}

/-- The action of the Weil group on the full dual centre. -/
abbrev action (D : BasedDatum.{0,0,0}) (σ : Γ →* D.datum.Aut) (q : W →* Γ) :=
  (centreAction D).comp (σ.comp q)

/-- Restriction of a central cocycle along a local Weil map. -/
def pull {L : Type} [Group L] [TopologicalSpace L] (j : L →ₜ* W)
    (a : centralCocycles D (action D σ q)) :
    centralCocycles D (action D σ (q.comp j.toMonoidHom)) :=
  ⟨a.val ∘ j, fun y => (a.property.1 y).comp j.continuous, fun g h => by
    change a.val (j (g * h)) = _
    rw [map_mul, a.property.2]
    rfl⟩

/-- With a lift of the second coordinate, subtract its coboundary from
`(1 - θ)u`. This relation records the resulting central class. -/
def Image (hσ : ∀ g, Commute (σ g) θ.val) (δ : H10 (terms D θ σ hσ) q)
    (a : CentralH1 D (action D σ q)) : Prop :=
  ∃ (z : Cocycle (terms D θ σ hσ) q) (t : DualTorus D)
    (b : centralCocycles D (action D σ q)),
    Quotient.mk _ z = δ ∧ QuotientGroup.mk' (dualCentre D) t = z.b ∧
    centralClass D _ b = a ∧
    ∀ g, (b.val g).val = reduced D θ (z.f g) * t / dualAction D (σ (q g)) t

/-- The map from the twisted complex to central cohomology is single-valued,
exists on all classes, and commutes with restriction. -/
def Statement : Prop :=
  ∀ {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {W : Type} [Group W] [TopologicalSpace W]
    {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
    {σ : Γ →* D.datum.Aut} (hσ : ∀ g, Commute (σ g) θ.val)
    (q : W →* Γ), Continuous q → ∀ δ : H10 (terms D θ σ hσ) q,
    (∃! a, Image hσ δ a) ∧
    ∀ b : centralCocycles D (action D σ q), Image hσ δ (centralClass D _ b) →
      ∀ {L : Type} [Group L] [TopologicalSpace L] (j : L →ₜ* W),
        Image hσ (localize j δ) (centralClass D _ (pull j b))

end Langlands.Stabilization.Local.CentralImage
