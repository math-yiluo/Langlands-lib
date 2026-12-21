import Langlands.Stabilization.Coefficient.Levi
import Langlands.Stabilization.Descent.TripletCentre
import Langlands.Stabilization.Descent.TripletMultiplicity

/-! # Comparison of the two weighted triplet sums in geometric descent -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy Endoscopy.Data Endoscopy.Parameter Endoscopy.Nonstandard

/-- A transitive action of `P` on classes modulo `K`. An element fixes the
chosen class precisely when multiplying it on the left by the inverse of an
element of `K` brings it into the stabilizer `T` of the representative. -/
def IsTripletOrbit {G : Type*} [Group G] (P K T : Subgroup G) (I : Type*) : Prop :=
  ∃ (_ : MulAction P I) (i : I), (∀ j, ∃ g : P, g • i = j) ∧
    ∀ g : P, g • i = i ↔ ∃ k ∈ K, k⁻¹ * g.val ∈ T

/-- Data at one ambient conjugacy class in MW VI.6.5. `T` is the triplet
stabilizer and `N` the lift of the fixed relative Weyl group. -/
structure TripletBlock (F : Type) [Field F] [NumberField F] (W : Type*)
    [Group W] [TopologicalSpace W] where
  L : TwistedMatrixLGroup W
  R : TwistedMatrixLGroup W
  a : W → ComplexGL L.n
  b : W → ComplexGL R.n
  D : EndoscopicDatum L a
  E : EndoscopicDatum R b
  A : GlobalData F D
  B : GlobalData F E
  reductive : L.toMatrixLGroup.IsReductiveModel
  cartan : HasDiagonalCartan D.dual
  leviReductive : R.toMatrixLGroup.IsReductiveModel
  leviCartan : HasDiagonalCartan E.dual
  restriction : LeviCentreRestriction B.G.ρ A.G.ρ
  endoscopicRestriction : LeviCentreRestriction B.H.ρ A.H.ρ
  ι : ComplexGL R.n →* ComplexGL L.n
  injective : Function.Injective ι
  torus : ∃ (X : BasedDatum.{0,0,0}) (Γ : Type) (_ : Group Γ) (_ : Finite Γ),
    Nonempty (TripletTorus D E ι X Γ)
  N : Subgroup (ComplexGL L.n)
  T : Subgroup (ComplexGL L.n)
  levi_le : R.dual.map ι ≤ N
  normalizes : N ≤ Subgroup.normalizer (R.dual.map ι : Set _)
  le_normalizer : T ≤ N
  le_aut : T ≤ D.aut
  normalizesEndoscopic : T ≤ Subgroup.normalizer (E.dual.map ι : Set _)
  levi_aut : T ⊓ R.dual.map ι ≤ E.aut.map ι
  endoscopic_le : E.dual.map ι ≤ T ⊓ D.dual
  fixed_le : fixedG L ≤ T
  fixed_levi : fixedG L ≤ (fixedG R).map ι
  fixed_inter : fixedG L ⊓ D.dual ≤ E.dual.map ι
  finiteAut : barredAutOrder D ≠ 0
  finiteLeviAut : barredAutOrder E ≠ 0
  finiteWeyl : (R.dual.map ι).relIndex N ≠ 0
  finiteEndoscopicWeyl : (E.dual.map ι).relIndex (T ⊓ D.dual) ≠ 0

namespace TripletBlock

variable {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
  (d : TripletBlock F W)

/-- The first weight, with the endoscopic Weyl denominator. -/
def firstWeight : ℚ :=
  mwCoefficient d.A / (d.E.dual.map d.ι).relIndex (d.T ⊓ d.D.dual)

/-- The second weight, with the ambient Weyl denominator. -/
def secondWeight : ℚ :=
  mwCoefficient d.B * iPrimeLevi d.A d.B / (d.R.dual.map d.ι).relIndex d.N

/-- The two presentations of a class by representatives. `r` forgets the
ambient endoscopic parameter in the second presentation. -/
def Presents (I : Type*) {J Y : Type*} (r : J → Y) : Prop :=
  let M := d.R.dual.map d.ι
  IsTripletOrbit d.D.aut d.D.dual d.T I ∧
  IsTripletOrbit d.N M d.T Y ∧
  ∀ y, IsTripletOrbit (d.E.aut.map d.ι) ((fixedG d.R).map d.ι) (d.T ⊓ M) {j // r j = y}

end TripletBlock

/-- MW VI.6.5, equality of sums (1) and (2) for a finite family of classes
with the indicated actions on representative sets. -/
def TripletSumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
    {O I J : Type*} [Finite O] (d : O → TripletBlock F W)
    (p : I → O) (q : J → O) {Y : O → Type*} (r : ∀ o, {j // q j = o} → Y o),
    (∀ o, (d o).Presents {i // p i = o} (r o)) →
    Finite I ∧ Finite J ∧
    (∀ o, Nat.card {i // p i = o} * (d o).firstWeight =
      Nat.card {j // q j = o} * (d o).secondWeight) ∧
    ∀ f : O → ℂ,
      ∑ᶠ i, ((d (p i)).firstWeight : ℂ) * f (p i) =
        ∑ᶠ j, ((d (q j)).secondWeight : ℂ) * f (q j)

end Langlands.Stabilization.Descent
