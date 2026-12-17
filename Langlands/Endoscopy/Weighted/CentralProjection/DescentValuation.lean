import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominator
import Langlands.Endoscopy.Weighted.CentralProjection.ToralValuation

/-! # Character differentials in twisted descent -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open Nonstandard Module ValuativeRel

universe i u v w

variable {E : Type u} [Field E] {X : Type v} [AddCommGroup X]

/-- Tangent vectors of the connected center, in geometric character coordinates. -/
abbrev CenterTangent (D : BasedDatum.{i,v,v}) (E : Type u) [Field E] :=
  Dual ℤ (centralLattice D) →+ E

/-- Tangent vectors of the simply connected torus, in geometric character coordinates. -/
abbrev CoverTangent (D : BasedDatum.{i,v,v}) (E : Type u) [Field E] :=
  Dual ℤ (corootLattice D) →+ E

/-- The differential of multiplication of the connected center and the covering torus. -/
def centralDifferential (D : BasedDatum.{i,v,v}) (E : Type u) [Field E]
    (v : CenterTangent D E × CoverTangent D E) : D.X →+ E :=
  (v.1.coprod v.2).comp (centralPull D)

/-- Positivity holds on both components of every central projection using this torus,
including projections for an induced datum, after identifying its character lattice. -/
def PositiveProjections [ValuativeRel E] (x : X →+ E) : Prop :=
  ∀ (L : BasedDatum.{i,v,v}) (e : L.X ≃+ X)
    (z : CenterTangent L E) (d : CoverTangent L E),
    Splits (centralPull L) (x.comp e.toAddMonoidHom) z d → Positive z ∧ Positive d

/-- The two kinds of differential are bijective and preserve positivity in both directions.
The final clause tracks a positive input through the chain of geometric tori. -/
def DescentValuationStatement : Prop :=
  ∀ {E : Type u} [Field E] [ValuativeRel E] (p : ℕ) [CharP
      (IsLocalRing.ResidueField (valuation E).integer) p], p.Prime →
    (∀ (D : BasedDatum.{i,v,v}), finrank ℤ D.Y + 1 < p →
      Function.Bijective (centralDifferential D E) ∧
      ∀ (x : D.X →+ E) (z : CenterTangent D E) (d : CoverTangent D E),
        Splits (centralPull D) x z d → (Positive x ↔ Positive z ∧ Positive d)) ∧
    ∀ {Y : Type v} {Γ : Type w} [AddCommGroup Y] [Free ℤ Y] [Module.Finite ℤ Y]
      [Group Γ] [Finite Γ] (ρ : Representation ℤ Γ Y), Function.Injective ρ →
      finrank ℤ Y + 1 < p →
      Function.Bijective (fun y : Dual ℤ ρ.invariants →+ E => y.comp (fixedPull ρ)) ∧
      (∀ y : Dual ℤ ρ.invariants →+ E, Positive (y.comp (fixedPull ρ)) ↔ Positive y) ∧
      ∀ (M G H : BasedDatum.{i,v,v})
          (eM : ρ.dual.invariants ≃+ M.X) (eG : Dual ℤ ρ.invariants ≃+ G.X)
          (eH : H.X ≃+ Dual ℤ (corootLattice G))
          (m : M.X →+ E) (g : G.X →+ E) (z : CenterTangent G E) (d : CoverTangent G E),
          m.comp eM.toAddMonoidHom = (g.comp eG.toAddMonoidHom).comp (fixedPull ρ) →
          Splits (centralPull G) g z d → Positive m →
          PositiveProjections.{i} m ∧ Positive g ∧ Positive z ∧ Positive d ∧
          Positive (d.comp eH.toAddMonoidHom) ∧ PositiveProjections.{i} (d.comp eH.toAddMonoidHom) ∧
          ∀ (zm : CenterTangent M E) (dm : CoverTangent M E)
            (zh : CenterTangent H E) (dh : CoverTangent H E),
            Splits (centralPull M) m zm dm →
            Splits (centralPull H) (d.comp eH.toAddMonoidHom) zh dh →
            Positive zm ∧ Positive dm ∧ Positive zh ∧ Positive dh

end Langlands.Endoscopy.Weighted.CentralProjection
