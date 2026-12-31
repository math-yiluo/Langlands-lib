import Langlands.Endoscopy.Weighted.CompletedIntegralLie
import Langlands.Endoscopy.Weighted.LocalOrbitLabels
import Langlands.Endoscopy.Weighted.GeometricIntegralTest

/-! # From completed transporters to a local rational orbit chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisPointComparison Nonstandard MulAction
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open scoped ValuativeRel CategoryTheory.MonObj RationalLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

namespace CompletedLie
section Topology
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [TopologicalSpace F] [TopologicalSpace K] [IsTopologicalRing K]

private local instance : IsAffine (baseChanged F K G).X.left := by
  change IsAffine (Limits.pullback G.X.hom (baseMap F K))
  infer_instance
private local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance : TopologicalSpace (rationalPoints (baseChanged F K G)) :=
  rationalPointTopology K (baseChanged F K G).X
private local instance : TopologicalSpace (G.affinePoints (CommAlgCat.of F F)) :=
  G.affinePointsTopologicalSpace _
private local instance : TopologicalSpace (G.affinePoints (CommAlgCat.of F K)) :=
  G.affinePointsTopologicalSpace _

open _root_.Topology in
theorem extension_embedding (h : IsInducing (algebraMap F K)) :
    IsEmbedding (rationalExtend F K G) := by
  have he : IsEmbedding (rationalCoeffEquiv F G) := by
    convert (rationalPointsAffineHomeomorph G).isEmbedding using 1
    funext x
    exact rationalCoeffEquiv_eq F G x
  exact (baseChangeCoeffContinuousMulEquiv F K G).symm.toHomeomorph.isEmbedding.comp
    ((GaloisPoint.isEmbedding_extend F K G h).comp he)
end Topology

private theorem inducing_of_norm {F K : Type u} [NormedField F] [NormedField K] [Algebra F K]
    (h : ∀ a, ‖algebraMap F K a‖ = ‖a‖) : Topology.IsInducing (algebraMap F K) := by
  have hi : Isometry (algebraMap F K) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, h]
  exact hi.isEmbedding.isInducing

open LocalGalois GroupScheme.LocalUnramified in
theorem field_inducing (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Topology.IsInducing (algebraMap F (CompletedField F)) := by
  let : NontriviallyNormedField F := localNormedField F
  exact inducing_of_norm (F := F) (K := CompletedField F) (norm_algebraMap_completedField F)
end CompletedLie

namespace LocalLieFamily
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (x : RegularParameter π ρ S) (J : Type u) [CommGroup J]

local instance upperAffine {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

section Over
variable (K : Type u) [Field K] [Algebra F K]
local notation "G₁" => baseChanged F K (LocalLevi.G C)
local notation "X₀" => U.family.data x

/-- Orbit data left to specify after Frobenius and integral descent. -/
structure CompletedTransport where
  base : RationalLie.Space C.G
  embed : J →* rationalPoints G₁
  inj : Function.Injective embed
  centralizer : ∀ g : rationalPoints G₁, g • RationalLie.extend K base = RationalLie.extend K base ↔
    g ∈ embed.range
  transporter : (X₀).C → rationalPoints G₁
  transport : ∀ c, (transporter c)⁻¹ • RationalLie.extend K base =
    RationalLie.extend K (G := C.G) ((X₀).point c)
  exhaust : ∀ y : RationalLie.Space C.G,
    RationalLie.extend K y ∈ MulAction.orbit (rationalPoints G₁) (RationalLie.extend K base) →
      ∃ c, ∃ g : (X₀).G, y = g⁻¹ • (X₀).point c
  distinct : ∀ c d (g : (X₀).G), g • (X₀).point c = (X₀).point d → c = d

end Over

local notation "L" => CompletedField F
local notation "G₁" => baseChanged F L (LocalLevi.G C)
private local instance : IsAffine (baseChanged F (CompletedField F) C.G).X.left :=
  isAffine_of_isAffineHom (baseChanged F (CompletedField F) C.G).X.hom
private local instance : TopologicalSpace (rationalPoints (baseChanged F (CompletedField F) C.G)) :=
  rationalPointTopology (CompletedField F) (baseChanged F (CompletedField F) C.G).X

namespace CompletedTransport
open BaseChange.Unitary ValuativeRel
variable {U x J} (T : U.CompletedTransport x J (CompletedField F)) (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])
local notation "τ" => completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
private local instance : Smooth C.B.group.X.hom := C.smooth
private local instance : ConnectedSpace (integralSpecialFibre F C.B.group).X.left := C.special.connectedSpace

/-- The actual completed local chart, with extension on group and Lie
points and the base changed model lattice. -/
def chart : (LangSubgroup.completed C.B Fr hFr).RationalChart J (U.family.data x)
    (U.localCompact x).toSubgroup (RationalLie.Space G₁) where
  base := RationalLie.extend L T.base
  sigma := RationalLie.onSpace C.G τ
  fixed_base := RationalLie.conjugate_extend τ T.base
  compat := RationalLie.conjugate_smul τ
  embed := T.embed
  inj := T.inj
  centralizer := T.centralizer
  extend := rationalExtend F L C.G
  fixed_group g := (CompletedLie.group_fixed_iff Fr hFr C.G _).mpr ⟨g, rfl⟩
  fixed_level _ hg := (CompletedLie.fixed_level C.B Fr hFr).le hg
  level g hg := (CompletedLie.fixed_level C.B Fr hFr).ge ⟨g, hg, rfl⟩
  lift := RationalLie.extend L (G := C.G)
  injective := RationalLie.extend_injective L C.G
  action g y := (RationalLie.extend_smul L (G := C.G) g y).symm
  rational := CompletedLie.fixed_iff Fr hFr C.G
  transporter := T.transporter
  transport := T.transport
  exhaust := T.exhaust
  distinct := T.distinct
  lattice := RationalLie.lattice (C.B.baseChangeValued L)
  invariant _ hk := RationalLie.smul_mem_lattice (C.B.baseChangeValued L) hk.1
  integral := CompletedLie.extend_lattice_iff L C.B

theorem embedding : Topology.IsEmbedding (T.chart Fr hFr).extend :=
  CompletedLie.extension_embedding C.G (CompletedLie.field_inducing F)

theorem descends (g : rationalPoints G₁)
    (hg : (LangSubgroup.completed C.B Fr hFr).frob g = g) :
    g ∈ (T.chart Fr hFr).extend.range :=
  (CompletedLie.group_fixed_iff Fr hFr C.G g).mp hg

/-- The full integral quotient carries the same test at the fixed level. -/
def geometricTest : (T.chart Fr hFr).orbits.GeometricTest :=
  (T.chart Fr hFr).geometricTest
    (fun _ hk => RationalLie.smul_mem_lattice (C.B.baseChangeValued L) hk)
    (CompletedLie.onSpace_mem_iff C.B τ (completedFieldAut_integer F _))

end CompletedTransport
end LocalLieFamily
end Langlands.Endoscopy.Weighted
