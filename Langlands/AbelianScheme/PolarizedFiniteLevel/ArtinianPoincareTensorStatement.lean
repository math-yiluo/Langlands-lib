import Langlands.AbelianScheme.ArtinianDeRhamIsogeny
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianDeRhamDualComparison
import Langlands.Algebra.PerfectTensorPairingBaseChange

/-! # The filtered Poincaré tensor on the degree-one cohomology of dual abelian schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable (P : Prerequisites.{u}) {R : Type u} [CommRing R]

variable [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)

local notation "Base" => Spec (CommRingCat.of R)
local notation "T" => R ⧸ I

/-- A chosen dual and the cover used to compute its cohomology for each abelian scheme. -/
abbrev ArtinianPoincareDualFamily := ∀ A : AbelianScheme Base, ArtinianDeRhamDual P A

/-- Tensors in degree one by degree one for each abelian scheme and cover. -/
abbrev ArtinianPoincareTensorFamily (dual : ArtinianPoincareDualFamily (R := R) P) :=
  ∀ (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀],
    H1 A.X.hom U ⊗[R] (dual A).cohomology

namespace ArtinianPoincareTensorFamily

variable {P} {dual : ArtinianPoincareDualFamily (R := R) P}
  (tensor : ArtinianPoincareTensorFamily P dual)

/-- Extend the two factors of the cross tensor to the actual quotient cohomology. -/
abbrev onQuotient (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀] :
    H1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T U) ⊗[T] (dual A).quotientCohomology I :=
  extendPairingTensor (R := R) (S := T) (M := H1 A.X.hom U) (N := (dual A).cohomology)
    (M' := H1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T U))
    (N' := (dual A).quotientCohomology I) (deRhamH1QuotientEquiv hI A U)
    (deRhamH1QuotientEquiv hI (dual A).abelian (dual A).cover) (tensor A U)

/-- Contraction induces a linear isomorphism from the first dual module to the
second, for abelian schemes whose reduction carries a polarization. -/
def Perfect : Prop :=
  ∀ (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P),
  W.IsPolarization P lam → Function.Bijective (tensorContraction (tensor A U))

/-- Contraction identifies the Hodge annihilator with the step on the dual abelian
scheme, for abelian schemes whose reduction carries a polarization. -/
def HodgeCompatible : Prop :=
  ∀ (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P),
  W.IsPolarization P lam → ∀ (φ : Module.Dual R (H1 A.X.hom U)),
  tensorContraction (tensor A U) φ ∈ hodgeF1 (dual A).abelian.X.hom (dual A).cover ↔
    ∀ x ∈ hodgeF1 A.X.hom U, φ x = 0

/-- Contraction of the scalar extension is perfect on the quotient, for abelian
schemes whose reduction carries a polarization. -/
def QuotientPerfect : Prop :=
  ∀ (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P),
  W.IsPolarization P lam → Function.Bijective (tensorContraction (onQuotient I hI tensor A U))

/-- The scalar extension also identifies the Hodge annihilator with the dual Hodge
step, for abelian schemes whose reduction carries a polarization. -/
def QuotientHodgeCompatible : Prop :=
  ∀ (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P),
  W.IsPolarization P lam →
  ∀ (φ : Module.Dual T (H1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T U))),
  tensorContraction (onQuotient I hI tensor A U) φ ∈
      hodgeF1 (scalarStructure (dual A).abelian.X.hom T)
        (scalarAffineCover (dual A).abelian.X.hom T (dual A).cover) ↔
    ∀ x ∈ hodgeF1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T U), φ x = 0

/-- The cross tensor pulled back by the polarization is negated by interchange. -/
def PolarizationSwap : Prop :=
  ∀ (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P),
  W.IsPolarization P lam →
  let L := deRhamPullbackH1 (A := A) (B := (dual A).abelian) hI U (dual A).cover
    (lam ≫ ((dual A).quotientIso I W).inv)
  let t := TensorProduct.map LinearMap.id L (tensor A U)
  TensorProduct.comm R _ _ t = -t

/-- Pullback by an endomorphism and pullback on the dual factor give the same tensor. -/
def DualEndomorphismCompatible : Prop :=
  ∀ (A : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A))
  (a : Hom0 (quotientBaseChange I A) (quotientBaseChange I A)),
  TensorProduct.map (deRhamRationalPullback (A := A) (B := A) hI U U a) LinearMap.id (tensor A U) =
    TensorProduct.map LinearMap.id (deRhamRationalPullback (A := (dual A).abelian)
      (B := (dual A).abelian) hI (dual A).cover (dual A).cover ((dual A).quotientDualEndomorphism I W a))
      (tensor A U)

/-- The tensor is preserved by simultaneous transport under a reduced marking and its dual. -/
def MarkingCompatible : Prop :=
  ∀ (A A' : AbelianScheme Base) (U : Scheme.AffineOpenCover.{u} A.X.left)
  (U' : Scheme.AffineOpenCover.{u} A'.X.left) [Finite U.I₀] [Finite U'.I₀]
  (W : DualWitness (quotientBaseChange I A)) (e : quotientBaseChange I A' ≅ quotientBaseChange I A),
  TensorProduct.map (deRhamPullbackH1 (A := A') (B := A) hI U' U e.hom)
    (deRhamPullbackH1 (A := (dual A').abelian) (B := (dual A).abelian) hI (dual A').cover (dual A).cover
      ((dual A).quotientDualMarking (dual A') I W e).hom) (tensor A U) = tensor A' U'

end ArtinianPoincareTensorFamily

/-- Existence of the filtered cross tensors for abelian schemes over the Artinian base. -/
def ArtinianPoincareTensorStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥),
    ∃ (dual : ArtinianPoincareDualFamily (R := R) P) (tensor : ArtinianPoincareTensorFamily P dual),
      tensor.Perfect I ∧ tensor.HodgeCompatible I ∧ tensor.QuotientPerfect I hI ∧
      tensor.QuotientHodgeCompatible I hI ∧ tensor.PolarizationSwap I hI ∧
      tensor.DualEndomorphismCompatible I hI ∧ tensor.MarkingCompatible I hI

end Langlands.AbelianScheme.PolarizedFiniteLevel
