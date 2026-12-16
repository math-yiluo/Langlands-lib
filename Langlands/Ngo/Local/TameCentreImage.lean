import Langlands.Ngo.Local.CyclicCentreImage
import Langlands.Ngo.Local.TameTorusQuotient

/-! # Central points and the tame torus quotient -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LinearAlgebra.DominantTriangular Langlands.LocalField.TameLaurent
open Representation Multiplicative

universe u v t z r

variable {K : Type z} {L : Type r} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  (D : BasedDatum.{u,v,v}) (s : D.datum.weylGroup) (σ : L ≃ₐ[LaurentSeries K] L)

/-- View a central point over the residue field as a constant point of the tame torus. -/
def tameCentre : (Multiplicative (D.X ⧸ Q D) →* Kˣ) →* tameTorus s.val.weightMap σ where
  toFun χ := ⟨(tameConstant K L).comp (χ.comp (Q D).mkQ.toAddMonoidHom.toMultiplicative), by
    intro x
    have he : (Q D).mkQ (s.val.weightMap x) = (Q D).mkQ x := by
      apply (Submodule.Quotient.eq (Q D)).mpr
      apply sub_mem_rootSpan_of_mem_reflectionGroup (P := D.datum) (w := s.val.weightEquiv)
      unfold reflectionGroup
      rw [← RootPairing.range_weylGroup_weightHom]
      exact ⟨s, rfl⟩
    change tameConstant K L (χ (ofAdd ((Q D).mkQ (s.val.weightMap x)))) =
      Units.map σ.toMonoidHom (tameConstant K L (χ (ofAdd ((Q D).mkQ x))))
    rw [he]
    exact (Units.ext ((σ.restrictScalars (PowerSeries K)).commutes
      (PowerSeries.C (χ (ofAdd ((Q D).mkQ x))).val))).symm⟩
  map_one' := Subtype.ext (MonoidHom.ext fun _ => map_one (tameConstant K L))
  map_mul' χ ψ := Subtype.ext (MonoidHom.ext fun _ => map_mul (tameConstant K L) _ _)

/-- The auxiliary inclusion of tame torus points, by restriction of characters. -/
def tameAuxiliary : tameTorus s.val.weightMap σ →*
    tameTorus (weylEquiv D s).val.weightMap σ where
  toFun p := ⟨p.val.comp (restrict D).toAddMonoidHom.toMultiplicative, by
    intro x
    change p.val (ofAdd (restrict D (weylEquiv D s • x))) = _
    rw [restrict_weyl]
    exact p.property (restrict D x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The tame quotient formula with the perfect pairing of the given root datum. -/
def IsTameQuotient [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L) (ζ : Kˣ)
    {I : Type t} [Group I] (w : I →* D.datum.weylGroup)
    (f : tameTorus s.val.weightMap σ →* Multiplicative (cocharacterRep D w).Coinvariants) : Prop :=
  Function.Surjective f ∧ (∀ p, f p = 1 ↔ tameNeutral c s.val.weightMap p.val) ∧
    ∀ p y, f p = ofAdd (Coinvariants.mk (cocharacterRep D w) y) ↔
      tameRepresents c ζ s.val.weightMap p.val (D.datum.flip.toPerfPair y)

/-- Central constants give the full kernel of the map to auxiliary coinvariants.
The tame quotient intertwines the auxiliary inclusion with the map on coinvariants. -/
def TameCentreImageStatement : Prop :=
  ∀ {K : Type z} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)
    (ζ : Kˣ) (σ : L ≃ₐ[LaurentSeries K] L),
    IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) → IsGenerator c ζ σ →
    ∀ (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup)
      (s : D.datum.weylGroup), Subgroup.zpowers s = w.range →
      s ^ Module.finrank (LaurentSeries K) L = 1 →
      (∃! f, IsTameQuotient D s σ c ζ w f) ∧
      (∃! g, IsTameQuotient (auxiliary D) (weylEquiv D s) σ c ζ (auxiliaryWeyl D w) g) ∧
      ∀ f, IsTameQuotient D s σ c ζ w f →
        (∀ a, coinvariantMap D w a = 0 ↔ ∃ χ, f (tameCentre D s σ χ) = ofAdd a) ∧
        (∀ χ, f (tameCentre D s σ χ) = 1 ↔
          ∀ x, Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _ →
            χ (ofAdd ((Q D).mkQ x)) = 1) ∧
        ∀ g, IsTameQuotient (auxiliary D) (weylEquiv D s) σ c ζ (auxiliaryWeyl D w) g →
          ∀ p, g (tameAuxiliary D s σ p) = ofAdd (coinvariantMap D w (f p).toAdd)

end Langlands.Ngo.Local
