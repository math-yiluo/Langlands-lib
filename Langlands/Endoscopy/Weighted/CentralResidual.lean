import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.Weighted.ChartTopologyProof
import Langlands.Endoscopy.Weighted.GeometricExponentialSum
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.CentralizerGoodPosition
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.Endoscopy.Weighted.LocalExponentialProof

/-! # Integrality of a central residual exponential -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie CharZeroLocalField LeviCoverIndexProof
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open private Langlands.Endoscopy.Weighted.compact_of_power from
  Langlands.Endoscopy.Weighted.ChartTopologyProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Two rational exponentials, the second usually removing the covering
component of the first. Only their sum is assumed central. -/
structure CentralResidual (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] where
  X : Space G
  Y : Space G
  u : rationalPoints G
  v : rationalPoints G
  first : IsTopNilpotent G X ∧ IsLieExponential G X u
  second : IsTopNilpotent G Y ∧ IsLieExponential G Y v
  fixed : Lie.elementCentralizer G (X + Y).toMul = ⊤

namespace CentralResidual
variable (A : CentralResidual G)
local notation "Ω" => SeparableClosure F

theorem central (hG : IsConnectedReductive G) (hb : WaldspurgerGroupBound F G)
    (g : rationalPoints G) : Commute g (A.u * A.v) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨⟨E⟩, _, h⟩ := diagramGeometricExp G inferInstance
  let x := (GeometricLie.extend Ω G A.X).val
  let y := (GeometricLie.extend Ω G A.Y).val
  let f := twistRationalMap F G
  have hx : DiagramExpPair G x (f A.u) := ((h hG hb).1 _ _).mpr A.first
  have hy : DiagramExpPair G y (f A.v) := ((h hG hb).1 _ _).mpr A.second
  have fix (a : rationalPoints G) : f a • (x + y) = x + y := by
    have ha : a ∈ MulAction.stabilizer (rationalPoints G) (A.X + A.Y) := by
      rw [stabilizer_eq_elementCentralizer, A.fixed]
      trivial
    have he := GeometricLie.extend_smul Ω G a (A.X + A.Y)
    rw [MulAction.mem_stabilizer_iff.mp ha] at he
    change lieKernelMapLinear G (Algebra.ofId F Ω) (A.X + A.Y) =
      f a • lieKernelMapLinear G (Algebra.ofId F Ω) (A.X + A.Y) at he
    rw [map_add] at he
    exact he.symm
  obtain ⟨hd, he⟩ := (E.graph _ _).mp hy
  have hv : adjoint G Ω (f A.v) y = y := he ▸ DiagramExp.stabilizes E hd
  have hvx : f A.v • x = x := by
    have hf : adjoint G Ω (f A.v) (x + y) = x + y := fix _
    rw [map_add, hv, add_left_inj] at hf
    exact hf
  have hinj : Function.Injective f := pointExtend_injective (F := F) (K := Ω) G
  apply hinj
  simp only [map_mul]
  exact (DiagramExp.product_commutes hx hy hvx (fix g)).eq

theorem integral (M : LocalFieldIntegralModel F G) (hM : IsReductive M.group)
    (hb : WaldspurgerGroupBound F G) : A.u * A.v ∈ M.integralPoints := by
  have hG := isConnectedReductive_of_integralModel M hM
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  let := rationalPointTopology F G.X
  let := rationalPoint_isTopologicalGroup F G
  let := rationalPoint_t2Space F G
  have hc : Commute A.u A.v := by
    have h := (A.central hG hb A.u).eq
    rw [mul_assoc] at h
    exact mul_left_cancel h
  have hexp := (localExponential F G hG hb).1
  have hu := (hexp _ A.first.1).2 _ A.first.2
  have hv := (hexp _ A.second.1).2 _ A.second.2
  have hz : IsTopUnipotent (residueChar F) (A.u * A.v) := by
    simpa only [IsTopUnipotent, hc.mul_pow, one_mul] using hu.mul hv
  obtain ⟨n, hn⟩ := (hz.eventually (M.isOpen_integralPoints_localField.eventually_mem
    M.integralPoints.one_mem)).exists
  let S := Subgroup.zpowers (A.u * A.v)
  have hS : IsCompact (S.topologicalClosure : Set (rationalPoints G)) :=
    Langlands.Endoscopy.Weighted.compact_of_power (A.u * A.v) M.integralPoints
      M.isCompact_integralPoints_localField _ (pow_pos (residueChar_prime F).pos n) hn
  apply le_integralPoints_of_isCompact_of_commute M hM S.topologicalClosure hS _
    (S.le_topologicalClosure (Subgroup.mem_zpowers _))
  intro z hz' k _
  have hsub : (S : Set (rationalPoints G)) ⊆ {a | a * k = k * a} := by
    rintro _ ⟨l, rfl⟩
    exact ((A.central hG hb k).symm.zpow_left l).eq
  exact closure_minimal hsub
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hz'

end CentralResidual
end Langlands.Endoscopy.Weighted
