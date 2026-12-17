import Langlands.Ngo.Local.CentreCokernel

/-! # Equivariance of the geometric centre sequence -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative
open CategoryTheory Langlands.GroupScheme.Diagonalizable

universe u u' v t t' r

/-- On geometric components, pull a character back and map its values. -/
def mapDiagonalComponents {K K' M N : Type v} [Field K] [Field K']
    [AddCommGroup M] [AddCommGroup N] (F : K →+* K') (b : N →+ M) :
    DiagonalComponents K M →* DiagonalComponents K' N where
  toFun χ := (Units.map F.toMonoidHom).comp (diagonalComponentMap K b χ)
  map_one' := by ext; simp
  map_mul' χ ψ := by ext; simp

abbrev CentreTorsionEquiv (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (w : I →* D.datum.weylGroup) (K : Type v) [Field K] :=
  DiagonalComponents K (characterRep D w).Coinvariants ≃*
    Multiplicative (Submodule.torsion ℤ (cocharacterRep D w).Coinvariants)

/-- Normalization by the cyclic pairing on torsion classes. -/
def IsCentreTorsion (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (w : I →* D.datum.weylGroup) (s : D.datum.weylGroup) (n : ℕ)
    {K : Type v} [Field K] (ζ : Kˣ) (j : CentreTorsionEquiv D w K) : Prop :=
  ∀ (y : D.Y) (x : D.X)
    (hy : Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ _)
    (hx : Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _),
    j.symm (ofAdd ⟨_, hy⟩) (ofAdd ⟨_, hx⟩) =
      ζ ^ D.datum.toLinearMap (cyclicWeight s.val.weightMap n x) y

/-- The torsion isomorphism is intrinsic to the cyclic pairing and agrees with
the formula on constant points. It transports along maps of paired lattices
and residue fields, as do the centre map, the cokernel and its dual. -/
def CentreEquivarianceStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup)
    (s : D.datum.weylGroup) (hs : Subgroup.zpowers s = w.range)
    {K : Type v} [Field K] [IsAlgClosed K] (ζ : Kˣ),
    (∀ (n : ℕ) [NeZero n], s ^ n = 1 → IsPrimitiveRoot (ζ : K) n →
      ∃! j, IsCentreTorsion D w s n ζ j) ∧
    (∀ {L : Type r} [Field L] [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
      [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
      (c : Coordinates K L) (σ : L ≃ₐ[LaurentSeries K] L),
      let n := Module.finrank (LaurentSeries K) L
      IsPrimitiveRoot (ζ : K) n → IsGenerator c ζ σ → s ^ n = 1 →
      ∀ j, IsCentreTorsion D w s n ζ j ↔
        ∀ f, IsTameQuotient D s σ c ζ w f → ∀ χ,
          ofAdd (j (diagonalComponentProjection K (characterRep D w).Coinvariants χ)).toAdd.val =
            f (tameFixed D w s hs σ χ)) ∧
    ∀ (E : BasedDatum.{u',v,v}) {I' : Type t'} [Group I'] (w' : I' →* E.datum.weylGroup)
      (s' : E.datum.weylGroup), Subgroup.zpowers s' = w'.range →
      ∀ {K' : Type v} [Field K'] [IsAlgClosed K'] (F : K →+* K') (n a : ℕ) [NeZero n],
      s ^ n = 1 → s' ^ n = 1 → IsPrimitiveRoot (ζ : K) n → a.Coprime n →
      ∀ (b : E.X →ₗ[ℤ] D.X) (d : D.Y →ₗ[ℤ] E.Y),
      (∀ x, b (s'.val.weightMap x) = (s.val.weightMap ^ a) (b x)) →
      (∀ y x, E.datum.toLinearMap x (d y) = D.datum.toLinearMap (b x) y) →
      Q E ≤ (Q D).comap b →
      ∀ j j', IsCentreTorsion D w s n ζ j →
      IsCentreTorsion E w' s' n (Units.map F.toMonoidHom ζ ^ a) j' →
      ∃ B : (characterRep E w').Coinvariants →+ (characterRep D w).Coinvariants,
      ∃ Z : (E.X ⧸ Q E) →+ (D.X ⧸ Q D),
      ∃ M : (cocharacterRep D w).Coinvariants →+ (cocharacterRep E w').Coinvariants,
      ∃ P : auxiliaryImage D w →+ auxiliaryImage E w',
        (∀ x, B (Coinvariants.mk (characterRep E w') x) = Coinvariants.mk (characterRep D w) (b x)) ∧
        (∀ x, Z ((Q E).mkQ x) = (Q D).mkQ (b x)) ∧
        (∀ y, M (Coinvariants.mk (cocharacterRep D w) y) = Coinvariants.mk (cocharacterRep E w') (d y)) ∧
        (∀ χ, (j' (mapDiagonalComponents F B χ)).toAdd.val = M (j χ).toAdd.val) ∧
        (∀ z, (centreToCoinvariants E w' j' (mapDiagonalComponents F Z z)).toAdd =
          M (centreToCoinvariants D w j z).toAdd) ∧
        (∀ m, P ((coinvariantMap D w).toAddMonoidHom.rangeRestrict m) =
          (coinvariantMap E w').toAddMonoidHom.rangeRestrict (M m)) ∧
        (∀ y, P (auxiliaryProjection D w y) = auxiliaryProjection E w' (d y)) ∧
        ∀ A : CommRingCat.{v},
          restrictMap A P ≫ restrictMap A (coinvariantMap D w).toAddMonoidHom.rangeRestrict =
            restrictMap A (coinvariantMap E w').toAddMonoidHom.rangeRestrict ≫ restrictMap A M ∧
          restrictMap A P ≫ restrictMap A (auxiliaryProjection D w) =
            restrictMap A (auxiliaryProjection E w') ≫ restrictMap A d.toAddMonoidHom

end Langlands.Ngo.Local
