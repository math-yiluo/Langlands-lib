import Langlands.Endoscopy.Tempered.AdaptedLatticeStatement
import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement

/-! # Compatible additive lattices for the two Whittaker characters -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered

/-- Choose fixed and moving lattices with simultaneous bracket duality.
Doubling in the ambient chart acts only on the moving coordinates. -/
def TwistedDualityStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {X Y T : Type} [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsModuleTopology F (X × Y)]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T] [IsModuleTopology F T]
    {γ : LinearMap.BilinForm F (X × Y)} (hs : γ.IsSymm) (hn : γ.Nondegenerate)
    {β : LinearMap.BilinForm F T} (hs' : β.IsSymm) (hn' : β.Nondegenerate)
    (d : (X × Y) →ₗ[F] (X × Y)) (d' : T →ₗ[F] T) (q : T →L[F] T),
    let hβ := isSelfDualBicharacter_pairingCharacter ψ hs' hn'
    let R := (LinearMap.ker d).toAddSubgroup
    let R' := (LinearMap.ker d').toAddSubgroup
    let D := (AddMonoidHom.id (X × Y) + AddMonoidHom.id (X × Y)).prodMap (AddMonoidHom.id T)
    (∀ m y, γ (d m) y = -γ (d y) m) → (∀ m y : X × Y, γ (d (m.1,0)) y = γ (d m) (0,y.2)) →
    (∀ v, q (q v) = q v) → (∀ v w, β (d' v) w = -β (d' w) v) →
    (∀ v w, β (d' (q v)) w = β (d' v) (w - q w)) →
    ∃ (A : AddSubgroup X) (B : AddSubgroup Y) (Z : AddSubgroup T),
      IsOpen (A : Set X) ∧ IsCompact (A : Set X) ∧ IsOpen (B : Set Y) ∧ IsCompact (B : Set Y) ∧
      IsOpen (Z : Set T) ∧ IsCompact (Z : Set T) ∧
      ∀ t : Fˣ,
        let N := scaledSubgroup (((A.prod B).prod Z).map D) t
        let H := scaledSubgroup Z t
        (∀ p ∈ N, ((p.1.1,0),q p.2) ∈ N) ∧ (∀ v ∈ H, q v ∈ H) ∧
        (∀ v, d' v ∈ scaledSubgroup (hβ.annihilator (Z : Set T)) t ↔ v ∈ H ⊔ R') ∧
        ∀ (z : T) (b' : T →+ T →+ T), (∀ v w, β (d' v) w = β z (b' v w)) →
          (∀ v, (∀ w ∈ H, inversePhase ψ β z t (b' v w) = 1) ↔ v ∈ H ⊔ R') ∧
          ∀ (β₀ : LinearMap.BilinForm F ((X × Y) × T))
            (b : (X × Y) × T →+ (X × Y) × T →+ (X × Y) × T),
            (∀ p u, β₀ (0,z) (b p u) = γ (d p.1) u.1 + β (d' p.2) u.2) →
            ∀ p, (∀ u ∈ N, inversePhase ψ β₀ (0,z) t (b p u) = 1) ↔ p ∈ N ⊔ R.prod R'

end Langlands.Endoscopy.Generic
