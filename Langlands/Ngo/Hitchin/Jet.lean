import Langlands.Ngo.Hitchin.Cameral
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Formal discs, trivializations and local arcs of sections

Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of Proposition 5.7.2,
printed p. 103: restriction of a section of `c_D` to the formal neighbourhood of a
geometric point, read in coordinates.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
variable {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))

/-- A formal coordinate disc on the geometric fibre `X_K`: a `K⟦X⟧`-point over `K`
whose truncations `K⟦X⟧ ⧸ (X ^ m)` are closed subschemes. -/
structure FormalDisc where
  /-- The disc as a `K⟦X⟧`-point of `X_K`. -/
  map : Spec (CommRingCat.of (PowerSeries K)) ⟶ (family X (Over.mk t)).left
  /-- It lies over `Spec K` through the constant power series. -/
  over : map ≫ projection X (Over.mk t) = Spec.map (CommRingCat.ofHom (PowerSeries.C (R := K)))
  /-- Every truncation is a closed immersion into `X_K`. -/
  isClosedImmersion : ∀ m : ℕ, IsClosedImmersion
    (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ m}))) ≫ map)

variable {X t}

/-- The disc as a `K⟦X⟧`-point of the curve itself. -/
abbrev FormalDisc.toCurve (δ : FormalDisc X t) :
    Spec (CommRingCat.of (PowerSeries K)) ⟶ X.left :=
  δ.map ≫ (family X (Over.mk t)).hom

/-- The centre of the disc, as a `K`-point of the curve. -/
def FormalDisc.point (δ : FormalDisc X t) : Spec (CommRingCat.of K) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))) ≫ δ.toCurve

/-- A trivialization of `C` over a formal disc, as an isomorphism over `K⟦X⟧` with
affine space with coordinates `J`. -/
structure DiscTrivialization (C : Over X.left) (δ : FormalDisc X t) (J : Type u) where
  /-- The identification of `C` restricted to the disc with affine space. -/
  iso : pullback C.hom δ.toCurve ≅ Spec (CommRingCat.of (MvPolynomial J (PowerSeries K)))
  /-- It is an identification over the disc. -/
  over : iso.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := J) (R := PowerSeries K))) =
    pullback.snd C.hom δ.toCurve

variable {Ω : Type u} [Field Ω] (φ : K →+* Ω) {σ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k)}

theorem FormalDisc.extend_condition (δ : FormalDisc X t)
    (hσ : Spec.map (CommRingCat.ofHom φ) ≫ t = σ) :
    Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω))) ≫ σ =
      (Spec.map (CommRingCat.ofHom (PowerSeries.map φ)) ≫ δ.toCurve) ≫ X.hom := by
  subst hσ
  have h₁ : (family X (Over.mk t)).hom ≫ X.hom = projection X (Over.mk t) ≫ t :=
    pullback.condition.symm
  have h₂ : CommRingCat.ofHom (PowerSeries.C (R := K)) ≫ CommRingCat.ofHom (PowerSeries.map φ) =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (PowerSeries.C (R := Ω)) := by
    ext a
    simp
  simp only [FormalDisc.toCurve, Category.assoc, h₁]
  rw [← Category.assoc δ.map, δ.over, ← Category.assoc, ← Spec.map_comp, ← Category.assoc,
    ← Spec.map_comp, h₂]

/-- The disc extended to `Ω⟦X⟧`, as a point of the fibre `X_Ω` over `σ`. -/
def FormalDisc.extend (δ : FormalDisc X t) (hσ : Spec.map (CommRingCat.ofHom φ) ≫ t = σ) :
    Spec (CommRingCat.of (PowerSeries Ω)) ⟶ (family X (Over.mk σ)).left :=
  pullback.lift (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω))))
    (Spec.map (CommRingCat.ofHom (PowerSeries.map φ)) ≫ δ.toCurve)
    (δ.extend_condition φ hσ)

variable {C : Over X.left}

theorem FormalDisc.extend_parameter (δ : FormalDisc X t)
    (hσ : Spec.map (CommRingCat.ofHom φ) ≫ t = σ) (s : Parameter X C (Over.mk σ)) :
    (δ.extend φ hσ ≫ s.left) ≫ C.hom =
      Spec.map (CommRingCat.ofHom (PowerSeries.map φ)) ≫ δ.toCurve := by
  rw [Category.assoc, Over.w s]
  exact pullback.lift_snd _ _ _

/-- The local arc of a section over `Ω` at a disc defined over `K ⊆ Ω`: the
`Ω⟦X⟧`-point of `C` along the extended disc, read in the trivialization. -/
def localArc (δ : FormalDisc X t) (hσ : Spec.map (CommRingCat.ofHom φ) ≫ t = σ) {J : Type u}
    (τ : DiscTrivialization C δ J)
    (s : Parameter X C (Over.mk σ)) : J → PowerSeries Ω :=
  fun j => (Spec.preimage
    (pullback.lift (δ.extend φ hσ ≫ s.left) (Spec.map (CommRingCat.ofHom (PowerSeries.map φ)))
      (δ.extend_parameter φ hσ s) ≫ τ.iso.hom)).hom (MvPolynomial.X j)

/-- The truncated local arcs at several discs, coefficient by coefficient. -/
def jetTuple (hσ : Spec.map (CommRingCat.ofHom φ) ≫ t = σ) {n N : ℕ} {J : Type u}
    (δ : Fin n → FormalDisc X t)
    (τ : ∀ i, DiscTrivialization C (δ i) J) (s : Parameter X C (Over.mk σ)) :
    Fin n × (J × Fin N) → Ω :=
  fun p => PowerSeries.coeff (p.2.2 : ℕ) (localArc φ (δ p.1) hσ (τ p.1) s p.2.1)

theorem spec_id_comp : Spec.map (CommRingCat.ofHom (RingHom.id K)) ≫ t = t := by
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- The section over `Ω` classified by an `Ω`-point of a scheme representing the base. -/
def pointSection {A : Over (Spec (CommRingCat.of k))}
    (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
    (b : Spec (CommRingCat.of Ω) ⟶ A.left) (hb : b ≫ A.hom = σ) :
    Parameter X C (Over.mk σ) :=
  (Over.pullback X.hom).map (Over.homMk b hb) ≫ evaluation X e

end Langlands.Ngo.Hitchin
