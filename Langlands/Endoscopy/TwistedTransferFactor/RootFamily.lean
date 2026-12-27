import Langlands.Endoscopy.TwistedTransferFactor.RootEvaluation
import Langlands.Endoscopy.TwistedTransferFactor.DoubleSigns
import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRoots

/-! # The twisted second factor from torus representatives -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme FixedTorus LocalDuality SimultaneousTransfer
open TransferFactor hiding rootArgument

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The full restricted root set with the two values used in the KS formula. -/
structure RootValues (K V : Type u) [Field K] where
  R : Finset V
  n : V → ℂˣ
  z : V → Kˣ

namespace RootValues

variable {F K V : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup V]
  (D : RootValues K V) (ρ : Representation ℤ (K ≃ₐ[F] K) V)

/-- Laws on the full set and on the indivisible roots used to form the second term. -/
structure Valid : Prop where
  stable : IsGaloisRootSet ρ D.R
  indiv : IsGaloisRootSet ρ (indivisible D.R)
  flag_fixed : ∀ σ x, typeTwo D.R (ρ σ x) = typeTwo D.R x
  flag_neg : ∀ x, typeTwo D.R (-x) = typeTwo D.R x
  dual_fixed : ∀ σ x, D.n (ρ σ x) = D.n x
  dual_neg : ∀ x, D.n (-x) = (D.n x)⁻¹
  norm_galois : ∀ σ : K ≃ₐ[F] K, ∀ x, (D.z (ρ σ x) : K) = σ (D.z x : K)
  norm_neg : ∀ x, D.z (-x) = (D.z x)⁻¹
  dual_double : IsSpecial D.R D.n
  norm_double : IsSpecial D.R D.z

/-- Nonvanishing of the KS arguments for all choices of unit denominators. -/
def Regular : Prop := ∀ x ∈ indivisible D.R, ∀ b : Kˣ,
  rootArgument (typeTwo D.R x) (D.n x) (D.z x) b ≠ 0

variable [IsGalois F K]

/-- The family on indivisible roots using the finite root fields in `RestrictedRoots`. -/
def roots (h : D.Valid ρ) (hr : D.Regular) {A : V → Kˣ} (hA : IsADatum ρ D.R A) :
    RestrictedRoots F where
  K := K
  X := V
  ρ := ρ
  R := indivisible D.R
  stable := h.indiv
  a := A
  adata := ⟨fun σ x hx => hA.galois σ x (Finset.mem_filter.mp hx).1,
    fun x hx => hA.neg x (Finset.mem_filter.mp hx).1⟩
  b := typeTwo D.R
  s := D.n
  z := D.z
  flag_fixed := fun σ x _ => h.flag_fixed σ x
  dual_fixed := fun σ x _ => h.dual_fixed σ x
  norm_galois := fun σ x _ => h.norm_galois σ x
  flag_neg := fun x _ => h.flag_neg x
  dual_neg := fun x _ => h.dual_neg x
  norm_neg := fun x _ => h.norm_neg x
  regular := fun x hx => hr x hx (A x)

/-- The actual orbit product computed from the given root values and auxiliary data. -/
def IsSecond (A : V → Kˣ) (χ : V → Kˣ → ℂˣ) (P : RootProduct F) : Prop :=
  ∃ (h : D.Valid ρ) (hr : D.Regular) (hA : IsADatum ρ D.R A)
    (hχ : IsChiDatum ρ (indivisible D.R) χ),
      P = RestrictedRoots.product (D := D.roots ρ h hr hA) hχ

end RootValues

namespace SplittingFrame

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
  (X : SplittingFrame B θ i a)

/-- Evaluate the orbit sums at the geometric point and the dual point. -/
def rootValues (t : TorusPoints K T)
    (s : DualPoints ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    RootValues K (splitCharacters F K (subgroup θ)) where
  R := X.restrictedSet
  n x := s (ofAdd (X.corootSum x))
  z := X.normValue t

end SplittingFrame

open SplittingFrame

/-- The root values depend only on the two twisted classes. Rationality of both
classes gives all the descent laws and a unique second product for regular data. -/
def RootFamilyStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a) (t : TorusPoints K T)
    (s : DualPoints ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)),
    let ρ := characterLattice.galoisRepresentation F K (subgroup θ)
    let D := X.rootValues t s
    (∀ t' s', TwistEquivalent K θ t t' → FixedTorus.restrict K θ s' = FixedTorus.restrict K θ s →
      X.rootValues t' s' = D) ∧
    (RationalModuloTwist K θ t → GaloisModuloTwist K θ s → D.Valid ρ ∧
      ∀ A χ, D.Regular → IsADatum ρ D.R A → IsChiDatum ρ (indivisible D.R) χ →
        ∃! P, D.IsSecond ρ A χ P)

end Langlands.Endoscopy.TwistedTransferFactor
