import Langlands.Ngo.Local.CentreEquivariance
import Langlands.Ngo.Local.TameTransport

/-! # Semilinear transport of cameral classes and the central image -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe v v' u t t' r r'

/-- The action of a lift on the multiplicative form of the inertia coinvariants. -/
def inertiaCoinvariantAction {Γ : Type t} [Group Γ] (I : Subgroup Γ) [I.Normal] (F : Γ)
    {M : Type u} [AddCommGroup M] (ρ : Representation ℤ Γ M) :
    Multiplicative (Coinvariants (ρ.comp I.subtype)) ≃*
      Multiplicative (Coinvariants (ρ.comp I.subtype)) :=
  let a := (ρ.quotientToCoinvariants I).asGroupHom (QuotientGroup.mk F)
  AddEquiv.toMultiplicative (LinearEquiv.ofLinear a.val a.inv a.val_inv a.inv_val).toAddEquiv

/-- A generic branch character has the specified class in every tame coordinate. -/
def HasCameralClass {K : Type u} {L : Type r} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    (p : Multiplicative D.X →* Lˣ) (m : Multiplicative (cocharacterRep D π).Coinvariants) : Prop :=
  ∀ (c : Coordinates K L) (ζ : Kˣ) (g : I),
    IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) → IsGenerator c ζ (θ g) →
    ∀ y, m = ofAdd (Coinvariants.mk (cocharacterRep D π) y) ↔
      tameRepresents c ζ (characterRep D π g) p (D.datum.flip.toPerfPair y)

/-- Branch evaluations compatible over the two splitting fields have compatible
classes. The resulting map on cocharacter coinvariants also transports torsion,
central sections and the auxiliary image. -/
def CameralTransportStatement : Prop :=
  (∀ (Γ : Type t) [Group Γ] (I : Subgroup Γ) [I.Normal] (F : Γ)
    (M : Type u) [AddCommGroup M] (ρ : Representation ℤ Γ M),
    let C := Multiplicative (Coinvariants (ρ.comp I.subtype))
    let sC := inertiaCoinvariantAction I F ρ
    (∀ m, sC (ofAdd (Coinvariants.mk (ρ.comp I.subtype) m)) =
      ofAdd (Coinvariants.mk (ρ.comp I.subtype) (ρ F m))) ∧
    (∀ F', F⁻¹ * F' ∈ I → inertiaCoinvariantAction I F' ρ = sC) ∧
    ∀ s : C ≃* C, (∀ m, s (ofAdd (Coinvariants.mk (ρ.comp I.subtype) m)) =
      ofAdd (Coinvariants.mk (ρ.comp I.subtype) (ρ F m))) → s = sC) ∧
  ∀ {K K' : Type u} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K']
    {L : Type r} {L' : Type r'} [Field L] [Field L']
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    [Algebra (LaurentSeries K') L'] [Algebra (PowerSeries K') L']
    [IsScalarTower (PowerSeries K') (LaurentSeries K') L'] [FiniteDimensional (LaurentSeries K') L']
    (D : BasedDatum.{v,u,u}) (E : BasedDatum.{v',u,u})
    {I : Type t} [Group I] {I' : Type t'} [Group I']
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    (θ' : I' →* (L' ≃ₐ[LaurentSeries K'] L')) (π' : I' →* E.datum.weylGroup),
    let n := Module.finrank (LaurentSeries K) L
    n = Module.finrank (LaurentSeries K') L' →
    (∀ i j, θ i = θ j → π i = π j) → (∀ i j, θ' i = θ' j → π' i = π' j) →
    (∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) n ∧ IsGenerator c ζ (θ g)) →
    (∃ (c : Coordinates K' L') (ζ : K'ˣ) (g : I'),
      IsPrimitiveRoot (ζ : K') n ∧ IsGenerator c ζ (θ' g)) →
    ∀ (k : K →+* K') (H : L →+* L'), TameBaseCompatible k H →
    ∀ (b : E.X →ₗ[ℤ] D.X) (d : D.Y →ₗ[ℤ] E.Y),
    (∀ i', ∃ i, (∀ z, H (θ i z) = θ' i' (H z)) ∧
      ∀ x, b (characterRep E π' i' x) = characterRep D π i (b x)) →
    (∀ y x, E.datum.toLinearMap x (d y) = D.datum.toLinearMap (b x) y) →
    Q E ≤ (Q D).comap b →
    ∀ (j : CentreTorsionEquiv D π K) (j' : CentreTorsionEquiv E π' K'),
    (∀ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) n → IsGenerator c ζ (θ g) → IsCentreTorsion D π (π g) n ζ j) →
    (∀ (c : Coordinates K' L') (ζ : K'ˣ) (g : I'),
      IsPrimitiveRoot (ζ : K') n → IsGenerator c ζ (θ' g) → IsCentreTorsion E π' (π' g) n ζ j') →
    ∃ B : (characterRep E π').Coinvariants →+ (characterRep D π).Coinvariants,
    ∃ Z : (E.X ⧸ Q E) →+ (D.X ⧸ Q D),
    ∃ M : (cocharacterRep D π).Coinvariants →+ (cocharacterRep E π').Coinvariants,
    ∃ P : auxiliaryImage D π →+ auxiliaryImage E π',
      (∀ x, B (Coinvariants.mk (characterRep E π') x) = Coinvariants.mk (characterRep D π) (b x)) ∧
      (∀ x, Z ((Q E).mkQ x) = (Q D).mkQ (b x)) ∧
      (∀ y, M (Coinvariants.mk (cocharacterRep D π) y) = Coinvariants.mk (cocharacterRep E π') (d y)) ∧
      (∀ χ, (j' (mapDiagonalComponents k B χ)).toAdd.val = M (j χ).toAdd.val) ∧
      (∀ z, (centreToCoinvariants E π' j' (mapDiagonalComponents k Z z)).toAdd =
        M (centreToCoinvariants D π j z).toAdd) ∧
      (∀ m, P ((coinvariantMap D π).toAddMonoidHom.rangeRestrict m) =
        (coinvariantMap E π').toAddMonoidHom.rangeRestrict (M m)) ∧
      ∀ p p' m m', HasCameralClass D θ π p m → HasCameralClass E θ' π' p' m' →
        p' = (Units.map H.toMonoidHom).comp (p.comp b.toAddMonoidHom.toMultiplicative) →
        m' = ofAdd (M m.toAdd)

end Langlands.Ngo.Local
