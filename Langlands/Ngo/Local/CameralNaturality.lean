import Langlands.Ngo.Local.CameralCentre
import Langlands.Ngo.Local.CameralTransport

/-! # Changing a cameral point and acting by a Frobenius lift -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v r t g

variable {K : Type u} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)

local notation "Pts" => FixedWeil.points ρ (characterAction D.datum)
  (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))

/-- The two coordinate conditions for the quotient map and torsion identification
in `CameralCentreFormula`. -/
def IsCameralPair (f : Pts →* Multiplicative (cocharacterRep D π).Coinvariants)
    (j : CentreTorsionEquiv D π K) : Prop :=
  (∀ p, HasCameralClass D θ π (weilGenericEval ρ (characterAction D.datum) y p) (f p)) ∧
  ∀ (c : Coordinates K L) (ζ : Kˣ) (i : I),
    IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) → IsGenerator c ζ (θ i) →
    IsCentreTorsion D π (π i) (Module.finrank (LaurentSeries K) L) ζ j

/-- Relabel the same splitting field by a Weyl translate of its chosen branch. -/
def CameralRelabelling
    (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L)
    (s : letI := discResidue K; integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K) : Prop :=
  letI := discResidue K
  ∀ (w : D.datum.weylGroup) (π' : I →* D.datum.weylGroup),
    (∀ i, π' i = w⁻¹ * π i * w) →
    let y' := y.comp (genericAction (LaurentSeries K) ρ w)
    let b' := b.comp (ρ w)
    (∃ hb' : ∀ a ∈ π'.range, ∀ z, s (b' (ρ a z)) = s (b' z),
      CameralCentreFormula D θ π' ρ y' b' s hb') ∧
    ∀ f j f' j', IsCameralPair D θ π ρ y f j → IsCameralPair D θ π' ρ y' f' j' →
    ∃ B : (characterRep D π').Coinvariants →+ (characterRep D π).Coinvariants,
    ∃ M : (cocharacterRep D π).Coinvariants ≃+ (cocharacterRep D π').Coinvariants,
      (∀ x, B (Coinvariants.mk (characterRep D π') x) =
        Coinvariants.mk (characterRep D π) (w.val.weightMap x)) ∧
      (∀ m, M (Coinvariants.mk (cocharacterRep D π) m) =
        Coinvariants.mk (cocharacterRep D π') (w.val.coweightMap m)) ∧
      (∀ p, (f' p).toAdd = M (f p).toAdd) ∧
      (∀ χ, (j' (diagonalComponentMap K B χ)).toAdd.val = M (j χ).toAdd.val) ∧
      ∀ z, (centreToCoinvariants D π' j' z).toAdd = M (centreToCoinvariants D π j z).toAdd

/-- Identify inertia with a normal subgroup of the full group and compare the
geometric quotient with the induced action of a lift on cocharacter coinvariants. -/
def CameralFrobenius : Prop :=
  ∀ (Γ : Type g) [Group Γ] (J : Subgroup Γ) [J.Normal] (e : I ≃* J)
    (F : Γ) (τ : Representation ℤ Γ D.Y),
    (∀ i m, τ (e i).val m = cocharacterRep D π i m) →
    ∀ (k : K →+* K) (H : L →+* L), TameBaseCompatible k H →
    ∀ (b : D.X →ₗ[ℤ] D.X),
    (∀ i', ∃ i, (∀ z, H (θ i z) = θ i' (H z)) ∧
      ∀ x, b (characterRep D π i' x) = characterRep D π i (b x)) →
    (∀ m x, D.datum.toLinearMap x (τ F m) = D.datum.toLinearMap (b x) m) →
    Q D ≤ (Q D).comap b →
    ∀ (S : Pts → Pts),
    (∀ p, weilGenericEval ρ (characterAction D.datum) y (S p) =
      (Units.map H.toMonoidHom).comp ((weilGenericEval ρ (characterAction D.datum) y p).comp
        b.toAddMonoidHom.toMultiplicative)) →
    ∀ f j, IsCameralPair D θ π ρ y f j →
    let A := inertiaCoinvariantAction J F τ
    ∃ E : Multiplicative (cocharacterRep D π).Coinvariants ≃*
      Multiplicative (Coinvariants (τ.comp J.subtype)),
    ∃ B : (characterRep D π).Coinvariants →+ (characterRep D π).Coinvariants,
    ∃ Z : (D.X ⧸ Q D) →+ (D.X ⧸ Q D),
      (∀ m, E (ofAdd (Coinvariants.mk (cocharacterRep D π) m)) =
        ofAdd (Coinvariants.mk (τ.comp J.subtype) m)) ∧
      (∀ x, B (Coinvariants.mk (characterRep D π) x) = Coinvariants.mk (characterRep D π) (b x)) ∧
      (∀ x, Z ((Q D).mkQ x) = (Q D).mkQ (b x)) ∧
      (∀ p, E (f (S p)) = A (E (f p))) ∧
      (∀ χ, E (ofAdd (j (mapDiagonalComponents k B χ)).toAdd.val) = A (E (ofAdd (j χ).toAdd.val))) ∧
      ∀ z, E (centreToCoinvariants D π j (mapDiagonalComponents k Z z)) =
        A (E (centreToCoinvariants D π j z))

/-- On a split generic cameral cover with free orbit, construct the classes for
every translate, and compare both quotient and centre under translation and Frobenius. -/
def CameralNaturalityStatement : Prop :=
  ∀ {K : Type u} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    [IsGalois (LaurentSeries K) L] (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L),
    Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C) = Nat.card D.datum.weylGroup →
    Function.Injective (fun w => y.comp (genericAction (LaurentSeries K) ρ w)) →
    Function.Surjective θ → (∀ i a, θ i (y a) = y (genericAction (LaurentSeries K) ρ (π i) a)) →
    Function.Injective (generic (PowerSeries K) (LaurentSeries K) C) →
    (∃ (c : Coordinates K L) (ζ : Kˣ) (i : I),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) ∧ IsGenerator c ζ (θ i)) →
    letI := discResidue K
    ∀ (r : algebra (PowerSeries K) (LaurentSeries K) C →ₐ[PowerSeries K]
        integralClosure (PowerSeries K) L) (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
    (∀ a, (r a : L) = y a) →
    (∀ a ∈ π.range, ∀ z, s (r (action (LaurentSeries K) ρ a z)) = s (r z)) →
    (∃ f j, IsCameralPair D θ π ρ y f j) ∧
    CameralRelabelling D θ π ρ y (r.comp (pullback (PowerSeries K) (LaurentSeries K) C)) s ∧
    CameralFrobenius.{u,v,r,t,g} D θ π ρ y

end Langlands.Ngo.Local
