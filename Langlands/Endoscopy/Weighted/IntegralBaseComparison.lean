import Langlands.Endoscopy.Weighted.IntegralPositionClass
import Langlands.Endoscopy.Weighted.InducedClassChart
import Langlands.Endoscopy.Weighted.BaseCountTransfer

/-! # Base count comparison via integral centralizer cocycles -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality GeometricLie RationalLie Representation
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Δ] {π : UnramifiedQuotient F Δ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {X : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F

namespace LocalLieFamily
variable {τ : Δ →* D.datum.Aut} {C : LocalLevi π τ M} {U : LocalLieFamily C e}
  {b : RegularParameter π τ M} (A : U.OrdinaryChart b X)

theorem hasIntegralCoset_of_integral (U : LocalLieFamily C e) (b : RegularParameter π τ M)
    (N : C.ToralModel) (hy : U.y b ∈ lattice N.levi) : (U.family.data b).HasIntegralCoset := by
  obtain ⟨m, hm⟩ := U.baseEndpoint_distinguished b
  refine ⟨U.distinguished b, rationalPoints.map C.i m, ?_⟩
  change (rationalPoints.map C.i m)⁻¹ • Lie.targetMapLinear C.i F
    (U.baseEndpoint b (U.distinguished b)) ∈ lattice C.B
  rw [← hm, target_smul, inv_smul_smul]
  exact (N.mem_lattice_iff _).mp hy

namespace OrdinaryChart

/-- Coinvariants coming from integral unramified cocycles of the centralizer. -/
def integralIndices (N : C.ToralModel) : Set (Coinvariants (torusAction F K A.T)) :=
  (fun q : TorusH1 F K A.T => (A.d q).toAdd.val) ''
    {q | IntegralPositionClass (torusUnits A.j N.levi) q}

theorem image_index_baseSupport (h : U.Normalized) (N : C.ToralModel)
    (ho : UnramifiedIntegralOrbit N.levi (U.y b)) :
    A.index '' U.baseSupport h b = A.integralIndices N := by
  unfold integralIndices
  rw [← U.image_baseSupport h b N A.j A.hj ho, Set.image_image]
  rfl

theorem card_baseSupport (h : U.Normalized) (N : C.ToralModel)
    (ho : UnramifiedIntegralOrbit N.levi (U.y b)) :
    Nat.card (U.baseSupport h b) = (A.integralIndices N).ncard := by
  rw [← A.image_index_baseSupport h N ho, Set.ncard_image_of_injective _
    (A.ordinary_index h.levi).1, Nat.card_coe_set_eq]

end OrdinaryChart
end LocalLieFamily

namespace RootInduction
variable (E : RootInduction ρ σ S M) (f : Δ →* Γ)
  {C : LocalLevi π (σ.comp f) M} {U : LocalLieFamily C e}
  {b : RegularParameter π (ρ.comp f) S}
  (B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩)
  {Y₀ : B.AtPlace π e} (A : U.OrdinaryChart (E.localImage f b) X)
  (H : Y₀.U.OrdinaryChart (B.restrict.map b) (X.comp B.restrict.e.toLinearMap))

local notation "R" => E.inducedChart f B A H

/-- When the integral geometric orbits are transitive over the maximal unramified
extension, equality of the two integral centralizer subgroups gives transfer at exponent zero. -/
theorem countTransfer_of_integralOrbits (h : U.Normalized) (he : InvariantFrame σ e)
    (hx : toralOrbit S X = b.val) {n : ℕ}
    (hs : LocalField.algebraicExtensionAddValuation F K (X.productOn S) = ((n : ℝ) : WithTop ℝ))
    (N : C.ToralModel) (P : Y₀.C.ToralModel)
    (ho : UnramifiedIntegralOrbit N.levi (U.y (E.localImage f b)))
    (ho' : UnramifiedIntegralOrbit P.levi (Y₀.U.y (B.restrict.map b)))
    (hu : torusUnits A.j N.levi = torusUnits (R).j P.levi) :
    E.CountTransfer f U h Y₀ b 0 := by
  have hi : A.integralIndices N = (R).integralIndices P := by
    unfold LocalLieFamily.OrdinaryChart.integralIndices
    rw [hu]
    rfl
  have hχ : ∀ a ∈ U.baseSupport h (E.localImage f b), (E.local_character f U b).choose a = 1 := by
    intro a ha
    have hm := Set.mem_image_of_mem A.index ha
    rw [A.image_index_baseSupport h N ho, hi, ← (R).image_index_baseSupport Y₀.normalized P ho'] at hm
    obtain ⟨c, _, hc⟩ := hm
    exact E.local_character_of_inducedChart f B A H hx hc.symm
  refine ⟨(Y₀.stableCount_ne_zero_iff b ((he.twist E).along f) hx hs).mpr
    (Y₀.U.hasIntegralCoset_of_integral _ P ho'.integral), ?_⟩
  rw [pow_zero, one_mul, InducedDatum.AtPlace.stableCount,
    U.baseCount_eq_positionCount h _ N A.j A.hj A.hm.1 ho _ hχ,
    Y₀.U.baseCount_eq_positionCount Y₀.normalized _ P (R).j (R).hj (R).hm.1 ho' _ (fun _ _ => rfl),
    A.card_baseSupport h N ho, (R).card_baseSupport Y₀.normalized P ho', hi, hu]
  rfl

end RootInduction
end Langlands.Endoscopy.Weighted
