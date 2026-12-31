import Langlands.Representation.CuspidalInduction.CommonMain
import Langlands.Representation.CuspidalInduction.CartanEscape
import Langlands.Representation.CuspidalInduction.RationalLifts
import Langlands.Geometry.Building.IwasawaDecompositionProof
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyProof

/-! The ordinary and all genuine assertions use one reduced building and
the same two filtrations. No choice of a parabolic or cover enters these
families. In particular the orbit witnesses precede the test isomorphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Langlands.BruhatTits.SpecialCompact Cover
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe k u v w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

def FieldTheorems (κ : Type k) [Field κ] (D : ParahoricBuildingData G)
    (J K : D.ReducedBuilding → ℝ≥0 → Subgroup (rationalPoints G)) : Prop :=
  letI : Smooth G.X.hom := D.isConnectedReductive.smooth
  letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  Theorem11.{k,u,u,w,z} κ J K ∧
  ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (q : E →* rationalPoints G), Extension q →
      ∀ (Cyc : Subgroup κˣ) (e : q.ker ≃* Cyc), TheoremA4.{k,u,v,u,w,z} e K

open RootMotion RootMotion.Actual
variable {D : ParahoricBuildingData G} (h : ChartData D)
    (pro : ∀ y s, IsProPSubgroup (ringChar 𝓀[F]) (strict h y s))
    (joint : JointSpecialCompactBasisExistenceStatement.{u})

include pro joint
theorem field_theorems (ks0 : LocalSplittingsStatement.{u,u})
    (ks : LocalSplittingsStatement.{u,v}) (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0) :
    FieldTheorems.{k,u,v,w,z} κ D (weak h) (strict h) := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have co := rational_contracts D.isConnectedReductive
  constructor
  · exact common_ordinary h hp pro co
      (escape_rational joint D.isConnectedReductive identity_extension)
      ks0 iwasawaDecomposition genericMinimalParabolic minimalParabolicConjugacy
  intro E _ _ _ _ q ext Cyc e
  exact common_genuine h hp pro co ext (escape_rational joint D.isConnectedReductive ext) ks e

/-- The particular orbit used in both assertions, for the compact
corollary and for comparing constructions on different carrier universes. -/
theorem field_orbit (ks : LocalSplittingsStatement.{u,v})
    (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0)
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q) {χ : q.ker →* κˣ}
    {A : SmoothRep κ E} (cus : GenuineCuspidal (ProperPair G) χ A) :
    letI : TotallyDisconnectedSpace E :=
      (rational_cover D.isConnectedReductive ext).2.2.2.1.totallyDisconnectedSpace
    Constructed h ext A (commonOrbit h ext A) := by
  let _ : TotallyDisconnectedSpace E :=
    (rational_cover D.isConnectedReductive ext).2.2.2.1.totallyDisconnectedSpace
  exact common_constructed h ext hp pro (rational_contracts D.isConnectedReductive)
    (escape_rational joint D.isConnectedReductive ext) ks cus

end CuspidalInduction
