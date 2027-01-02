import Langlands.Representation.Aubert.General.RationalCellWeights
import Langlands.Representation.Aubert.General.RationalFaceSurjection

/-! # Refinement of the two cell weights through a standard Levi -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
  [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

/-- The direct weighted product of radical volumes agrees with the product
of the two successive ones on each compatible pair of levels. -/
def IsCellWeightRefinement (h : Finset (SimpleRoot i ν) → ℂ)
    (a : Finset (SimpleRoot (iL) ν) → ℂ) : Prop :=
  ∀ J : Finset (SimpleRoot (iL) ν),
    let I := innerFaceIndex hG i ν hi hν K J
    ∀ (L : OpenSubgroup (RationalPoint k G.X))
      (H : OpenSubgroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)),
      IsCellWeightLevel hG i ν hi hν I L → IsCellWeightLevel hG i ν hi hν K L →
      IsCellWeightLevel hL (iL) ν hiL hνL J H →
      (∀ x, x ∈ H ↔ (leviRationalPointHomeomorph i ν K x).val ∈ L) →
      h I * cellVolumeProduct hG i ν hi hν I L =
        (h K * cellVolumeProduct hG i ν hi hν K L) *
          (a J * cellVolumeProduct hL (iL) ν hiL hνL J H)

/-- Every balanced family induces a balanced family in the Levi with
simultaneous refinement for all intrinsic parabolics. -/
def RationalCellWeightRefinementStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    (K : Finset (SimpleRoot i ν))
    [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
    [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    (h : Finset (SimpleRoot i ν) → ℂ) (_ : HasBalancedCellWeights hG i ν hi hν h),
    let i' := Standard.leviTorusHom i ν (rootSet i ν K)
    ∃ a : Finset (SimpleRoot i' ν) → ℂ,
      HasBalancedCellWeights (aubertLeviScheme_isConnectedReductive hG i ν hi hν K) i' ν
        (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
        (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) a ∧
      IsCellWeightRefinement hG i ν hi hν K h a

end Langlands.Aubert.General.RationalPointFamily
