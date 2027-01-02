import Langlands.Stabilization.Spectral.HeightSectionParameters
import Langlands.Global.AdelicNormOneCanonicalTranslate

/-! # Separation of pure height exponents along a single axis -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.GroupScheme Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A pure exponent of a central eigenfunction invariant under the ambient
positive split centre, with threshold given by an operator on the section. -/
def IsPureHeightChannel {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
    (J : StandardIndex F G fam.i fam.ν) {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (hc : AdelicDifferentialCommutator F G hs) {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (fam.p J) K) (W S : Submodule ℂ (AdelicGroupPoints F G → ℂ))
    (T : S →ₗ[ℂ] (AdelicGroupPoints F G → ℂ)) (c : AdelicEnvelopingCenter F G hs → ℂ)
    (ℓ : RealCharacterDual F (fam.P J) →ₗ[ℝ] ℂ) (q : ℂ) : Prop :=
  ∃ φ : AdelicGroupPoints F G → ℂ, φ ≠ 0 ∧
    (∀ k, functionInfiniteSlice F G φ k ∈ InfinitePlotSmoothFunctions F G) ∧
    (∀ (u : AdelicGroupPoints F (fam.U J)) g,
      φ (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = φ g) ∧
    (∀ z k (h : functionInfiniteSlice F G φ k ∈ InfinitePlotSmoothFunctions F G),
      plotSmoothCenterAction F G hs hc z ⟨_, h⟩ = c z • ⟨_, h⟩) ∧
    (∀ x ∈ fam.positiveSplitComponent J, fam.normalizedAction J x φ =
      Complex.exp (ℓ (characterLog F (fam.P J) x)) • φ) ∧
    (∀ a ∈ canonicalSubgroup F G, ∀ g, φ (a * g) = φ g) ∧
    let u := heightSection fam J hK φ 0
    u ∈ W ∧ ∃ h : u ∈ S, T ⟨u, h⟩ = q • u

/-- Outside a quartic number of rates, the centre and radial eigenvalue
fix the section threshold and determine the entire exponent up to sign. -/
def PureHeightChannelsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (hc : AdelicDifferentialCommutator F G hs),
    ∃ C : ℕ, ∀ {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p J) K)
      (v : RealCharacterDual F (fam.P J)),
      (∀ x ∈ normOneSubgroup F G, ∃ r : ℝ, hK.height x = r • v) →
      ∀ (W S : Submodule ℂ (AdelicGroupPoints F G → ℂ)) [FiniteDimensional ℂ W]
        (T : S →ₗ[ℂ] (AdelicGroupPoints F G → ℂ)),
        let P := IsPureHeightChannel fam J hs hc hK W S T
        ∃ Q A : Finset ℂ, Q.card ≤ Module.finrank ℂ W ∧ A.card ≤ C * (Module.finrank ℂ W)^4 + 1 ∧
          (∀ c ℓ q, P c ℓ q → q ∈ Q) ∧
          ∀ c ℓ q ℓ' q', P c ℓ q → P c ℓ' q' → ℓ v ∉ A → q - (ℓ v)^2 = q' - (ℓ' v)^2 →
            q = q' ∧ (ℓ' = ℓ ∨ ℓ' = -ℓ)

end Langlands.Stabilization.Spectral
