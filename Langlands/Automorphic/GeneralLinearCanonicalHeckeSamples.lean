import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Representation.Hecke.AdjointSampling
import Langlands.Automorphic.GeneralLinearConstituentHeckeEigenvector
import Langlands.Representation.Unramified.SphericalHeckeCommutativity
import Langlands.Representation.Unramified.TwoBlockSphericalIntegration
import Langlands.BaseChange.UnramifiedBaseChangeAdjoint

/-! # Spherical samples for the canonical local action on the norm-one quotient -/
noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Unramified RestrictionSplitCentre
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject sphericalSubgroup)
variable {F : Type} [Field F] [NumberField F]

private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopology n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    MeasurableSpace (FiniteLocalGL F n p) := borel _
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (sphericalHaar (padicField p) r).IsHaarMeasure := sphericalHaar_isHaar (padicField p) r
open AdelicGroupPoints GroupScheme Hecke

attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable (r : ℕ) (v : Langlands.Global.FinitePlace F)

local notation "n" => (r + 1)
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "L" => FiniteLocalGL F n v
local notation "k" => padicField v
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "σ" => canonicalL2LocalAction F r v
local notation "V" => Lp ℂ 2 (canonicalMeasure F G)

/-- Insert a finite matrix at its place, then project away the positive
split-central coordinate. -/
def normOneLocalMatrix : L →* normOneSubgroup F G :=
  (canonicalNormOneProjection hG).comp ((ofPlace F G (.inr v)).comp
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (placeCompletion F (.inr v))).symm.toMonoidHom)

theorem inner_canonicalL2LocalAction (g : L) (x y : V) :
    ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  exact inner_canonicalL2RightAction hG (ofPlace F G (.inr v)
    ((GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (placeCompletion F (.inr v))).symm g)) x y

/-- The same samples compute the standard Hecke operator on right spherical
functions and give its adjoint eigenvalue on the pulled-back vector. -/
theorem exists_canonicalHeckeSamples
    (x : Langlands.fixedVectors (Langlands.smoothPart σ) (sphericalSubgroup k r))
    (j : Fin (r + 2)) (c : ℂ)
    (hx : smoothSphericalHeckeAction σ (standardHeckeElement k r j) x = c • x) :
    ∃ S : FiniteActionSamples L, IsCornerSampling (standardHeckeElement k r j) S ∧
      ∑ i, conj (S.coefficients i) • normOneL2RightTranslate hG
        (normOneLocalMatrix r v (S.points i))⁻¹ (canonicalNormOnePullback hG x.val.val) =
        conj c • canonicalNormOnePullback hG x.val.val := by
  let : Measure.IsInvInvariant (sphericalHaar k r) := sphericalHaar_isInvInvariant k r
  obtain ⟨S, h, h'⟩ := exists_adjoint_cornerSampling (standardHeckeElement k r j)
  have he := adjoint_sum_of_corner_eigenvector σ (inner_canonicalL2LocalAction r v) h h'
    (sphericalHeckeAlgebra_mul_comm k r _ _) x c hx
  let emb : L →* AdelicGroupPoints F G := (ofPlace F G (.inr v)).comp
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (placeCompletion F (.inr v))).symm.toMonoidHom
  refine ⟨S, h, ?_⟩
  have hz := canonicalNormOnePullback_inverse_sum hG emb Finset.univ
    (fun i => conj (S.coefficients i)) S.points (conj c) x.val.val he
  exact hz

end Langlands.Automorphic.DiscreteHeckeIsolation
