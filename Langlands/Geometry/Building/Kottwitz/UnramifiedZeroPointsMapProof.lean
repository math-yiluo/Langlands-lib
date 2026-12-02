import Langlands.Geometry.Building.Kottwitz.UnramifiedZeroPointsMapStatement
import Langlands.Geometry.Building.Kottwitz.UnramifiedZeroKernelProof
import Langlands.Geometry.Building.Kottwitz.ReductiveFunctorialityProof
import Langlands.Geometry.Building.ZeroSubgroupDatumIndependence
import Langlands.GroupScheme.GeometricComponentCanonicalIdentity
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-!
# Functoriality of the zero subgroups over the maximal unramified extension

Proof of `UnramifiedZeroPointsMapStatement`. Over `K = F^ur`, the zero subgroup `G(K)^0` of
every defining datum is the kernel of the Kottwitz homomorphism on `G(K)` (KP
Proposition 11.5.4, applied to `G` as a group over `K` itself), and the Kottwitz homomorphism
is natural for homomorphisms of connected reductive groups (KP Lemma 11.5.1). Hence every
homomorphism `G → H` carries `G(K)^0` into `H(K)^0`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- For the trivial extension `k / k`, the coefficient comparison of the self-pullback is the
rational/coefficient comparison after the self-pullback isomorphism. -/
theorem baseChangeCoeffEquiv_self (k : Type u) [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (y : rationalPoints (baseChanged k k G)) :
    baseChangeCoeffEquiv k k G y =
      rationalCoeffEquiv k G (rationalPoints.map (selfBaseChangeIso k G).hom y) := by
  rw [rationalCoeffEquiv_map, selfBaseChangeIso_coefficient,
    coefficientBaseChangeEquiv_rationalCoeffEquiv]

/-- The separable closure of `F` is a separable closure of `F^ur`. -/
theorem isSepClosure_unramifiedClosure
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    IsSepClosure (UnramifiedClosure F) (SeparableClosure F) :=
  ⟨IsSepClosure.sep_closed F,
    Algebra.isSeparable_tower_top_of_isSeparable F (UnramifiedClosure F) (SeparableClosure F)⟩

/-- The unramified kernel identity for `G` viewed through its self-pullback along `K / K`. -/
private theorem mem_selfBaseChange_zeroPoints_iff
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [IsSepClosure (UnramifiedClosure F) (SeparableClosure F)]
    {G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
    (E : UnramifiedZeroDatum F G) (y : rationalPoints (baseChanged (UnramifiedClosure F)
      (UnramifiedClosure F) G)) :
    y ∈ (E.isoTransport (selfBaseChangeIso (UnramifiedClosure F) G).symm).zeroPoints ↔
      Kottwitz.reductiveKottwitz F (UnramifiedClosure F) G
        E.isSimplyConnectedDerivedCover.isConnectedReductive
        (baseChangeCoeffEquiv (UnramifiedClosure F) (UnramifiedClosure F) G y) = 1 := by
  rw [Kottwitz.unramifiedZeroKernel F (UnramifiedClosure F) G
    E.isSimplyConnectedDerivedCover.isConnectedReductive]
  exact Iff.rfl

/-- **`G(K)^0` is the Kottwitz kernel on `G(K)`.** For every defining datum `E` of a group
`G` over `K = F^ur`, a rational point lies in `E.zeroPoints` exactly when the Kottwitz
homomorphism of `G` over `K` sends it to `1`. -/
theorem mem_zeroPoints_iff_reductiveKottwitz_eq_one
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [IsSepClosure (UnramifiedClosure F) (SeparableClosure F)]
    {G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
    (E : UnramifiedZeroDatum F G) (x : rationalPoints G) :
    x ∈ E.zeroPoints ↔
      Kottwitz.reductiveKottwitz F (UnramifiedClosure F) G
        E.isSimplyConnectedDerivedCover.isConnectedReductive
        (rationalCoeffEquiv (UnramifiedClosure F) G x) = 1 := by
  obtain ⟨y, rfl⟩ :=
    (rationalPoints.mapEquiv (selfBaseChangeIso (UnramifiedClosure F) G)).surjective x
  rw [rationalPoints.mapEquiv_apply, ← baseChangeCoeffEquiv_self,
    ← mem_selfBaseChange_zeroPoints_iff E y,
    ← (E.isoTransport (selfBaseChangeIso (UnramifiedClosure F) G).symm).map_zeroPoints_eq_of_iso E
      (selfBaseChangeIso (UnramifiedClosure F) G)]
  exact Subgroup.mem_map_iff_mem (rationalPoints.mapEquiv
    (selfBaseChangeIso (UnramifiedClosure F) G)).injective

/-- Naturality of the Kottwitz homomorphism over `K = F^ur` preserves its kernel on rational
points. -/
private theorem reductiveKottwitz_map_eq_one
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [IsSepClosure (UnramifiedClosure F) (SeparableClosure F)]
    {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} (f : G ⟶ H)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (x : rationalPoints G)
    (hx : Kottwitz.reductiveKottwitz F (UnramifiedClosure F) G hG
        (rationalCoeffEquiv (UnramifiedClosure F) G x) = 1) :
    Kottwitz.reductiveKottwitz F (UnramifiedClosure F) H hH
        (rationalCoeffEquiv (UnramifiedClosure F) H (rationalPoints.map f x)) = 1 := by
  rw [rationalCoeffEquiv_map]
  have hnat := (Kottwitz.reductiveKottwitzFunctoriality F (UnramifiedClosure F)).1 G H hG hH f
    (rationalCoeffEquiv (UnramifiedClosure F) G x)
  rw [hx, toAdd_one, map_zero] at hnat
  exact hnat

/-- **Functoriality of `G(K)^0`.** Every homomorphism of groups over `K = F^ur` maps each
zero subgroup of the source into each zero subgroup of the target, by the unramified
Kottwitz kernel identity (KP Proposition 11.5.4) and naturality of the Kottwitz homomorphism
(KP Lemma 11.5.1). -/
theorem unramifiedZeroPointsMap : UnramifiedZeroPointsMapStatement.{u} := by
  intro F _ _ _ _ G H f EG EH
  have := isSepClosure_unramifiedClosure F
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
  exact (mem_zeroPoints_iff_reductiveKottwitz_eq_one EH _).mpr
    (reductiveKottwitz_map_eq_one f _ _ x
      ((mem_zeroPoints_iff_reductiveKottwitz_eq_one EG x).mp hx))

end Langlands.Geometry.Building
