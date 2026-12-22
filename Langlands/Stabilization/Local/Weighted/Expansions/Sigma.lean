import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace
import Langlands.Stabilization.Local.Weighted.StableGerm
import Langlands.Stabilization.Local.Weighted.WeightedTransfer

/-! # Stable geometric fibres and the recursive coefficient of MW II.3.5 -/

noncomputable section

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z

variable {A : Tests.{u,v}} (p : Filter A.Index) (s : A.Index → A.Index →₀ ℂ)

/-- Stable geometric distributions on the fibre at `p`. -/
def stableFibre : Submodule ℂ (Dist A) :=
  geometricAt A p ⊓ stableDual A s

/-- Forget stability, retaining the geometric support. -/
def forgetStable : stableFibre p s →ₗ[ℂ] geometricAt A p :=
  Submodule.inclusion inf_le_left

variable {T : Type*} [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)

/-- Intersection of the induction kernel with stable distributions. -/
def stableAnn : Submodule ℂ (stableFibre p s) :=
  (orbitalAnn p r).comap (forgetStable p s)

/-- Inclusion of the stable quotient into the ordinary induction quotient. -/
def stableInclusion : (stableFibre p s ⧸ stableAnn p s r) →ₗ[ℂ]
    (geometricAt A p ⧸ orbitalAnn p r) :=
  (stableAnn p s r).mapQ (orbitalAnn p r) (forgetStable p s) le_rfl

/-- The map on coefficients induced by inclusion of the stable quotient. -/
def stableCoefficient (V : Type*) [AddCommGroup V] [Module ℂ V] :
    V ⊗[ℂ] (stableFibre p s ⧸ stableAnn p s r) →ₗ[ℂ]
    V ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p r) :=
  (stableInclusion p s r).lTensor V

variable {B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {ι : Type x} (E : ι → WeightedTransfer B W) {I : Type} [Fintype I]
  (S' : ι → Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))

/-- The contributing parameters in a family indexed by nonidentity parameters. -/
def contributes (i : ι) : Prop := (E i).datum.IsElliptic ∧ J ∈ classes (S' i) n

/-- One step of II.3.5(1), starting with the restriction of the ordinary orbital
coefficient to stable distributions. The finite index set omits the identity.
Only the contributing smaller coefficients and their comparison maps are needed. -/
def sigmaJ [Fintype ι] (r₀ : B.Q →ₗ[ℂ] A.Q) (B' : ι → Tests.{u,v})
    (r' : ∀ i, (B' i).Q →ₗ[ℂ] A.Q)
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (S : Finset (I → ℤ))
    {κ : Type z} (D : Module.Basis κ ℂ (geometricAt A p))
    (b : κ → Finset (I → ℤ) → ℝ)
    (hb : ∀ j, germ F I (rationalClassSum F N S n J (b j)) ∈ rationalU F N S n J)
    (hU : ∀ i : {i // contributes E S' n J i},
      rationalU F N (S' i.val) n J ≤ rationalU F N S n J)
    (hA : ∀ i : {i // contributes E S' n J i}, orbitalAnn p (r' i.val) ≤ orbitalAnn p r₀)
    (σ : ∀ i : {i // contributes E S' n J i}, stableFibre p s →ₗ[ℂ]
      rationalU F N (S' i.val) n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p (r' i.val))) :
    stableFibre p s →ₗ[ℂ] rationalU F N S n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p r₀) :=
  (rationalRhoJ F N p r₀ D S n J b hb).comp (forgetStable p s) +
    ∑ i : {i // contributes E S' n J i},
      (-endoscopicFactor (E i.val).datum.IsElliptic 1 (matrixCenterIndex (E i.val).datum)) •
        (TensorProduct.map (Submodule.inclusion (hU i))
          ((orbitalAnn p (r' i.val)).mapQ (orbitalAnn p r₀) LinearMap.id (hA i))).comp (σ i)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.sigmaJ
