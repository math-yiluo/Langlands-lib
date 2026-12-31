import Langlands.Endoscopy.Weighted.PairPoleSum
import Langlands.Endoscopy.Weighted.RootPairCount

/-! # An ordinary chart at the exceptional pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard LocalDuality Representation
open scoped Classical
namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
variable {P} {d : ℝ} {n : ℤ}

namespace PairPositions

/-- A centralizer chart whose conjugating point is the specified diagonalizer. -/
structure CentralizerChart (P : U.PairPositions A b Z i) extends U.OrdinaryChart b Z where
  aligned : g = towerPoint (SeparableClosure F) C.M P.g

variable (P)
theorem centralizerChart_nonempty (hx : toralOrbit S Z = b.val) : Nonempty P.CentralizerChart := by
  obtain ⟨T, j, hm, hj, c, hc, -⟩ := P.diag.chart P.regular
  obtain ⟨d, hd, -⟩ := (torusDuality F Ω T hm.1).1.2.2.1
  have : IsClosedImmersion j.hom.hom.left := hm.2.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom j.hom.hom.left
  obtain ⟨ξ, hξ, hg⟩ := P.diag
  let z' : RegularCartan C.P.toSplitPinning := ⟨ξ, C.L.coordinates Z, hξ, fun a => by
    rw [← P.coordinates]
    exact P.z.regular a⟩
  exact ⟨⟨⟨hx, T, j, hj, hm, _, z', rfl, hg, c, hc, d, hd⟩, rfl⟩⟩

theorem oriented_index (ht : ToralPoint.OnePair F Z S i d) :
    (C.L.index P.a).val = i ∨ (C.L.index P.a).val = D.datum.reflectionPerm i i := by
  by_contra! hn
  exact P.exceptional.exceptional (P.value_eq ▸ ht.unit _ (C.L.index P.a).property hn.1 hn.2)

end PairPositions

namespace OrdinaryChart
variable (B : U.OrdinaryChart b Z)
    (hr : ∀ r ∈ S, ∀ s ∈ S, D.datum.reflectionPerm r s ∈ S)
    (ha : ∀ g, (ρ g).indexEquiv '' S = S)

include hr ha in
theorem action_coroot_pair (ht : ToralPoint.OnePair F Z S i d) (τ : Gal(Ω/F)) :
    torusAction F Ω B.T τ (B.cocharacters (D.datum.coroot i)) =
      if τ (Z (D.datum.root i)) = Z (D.datum.root i) then B.cocharacters (D.datum.coroot i)
      else -B.cocharacters (D.datum.coroot i) := by
  obtain ⟨⟨w, hw, he⟩, hv⟩ := B.chart (conjugateToralChart _ _ _ _ _) τ⁻¹
  rw [he] at hv
  obtain ⟨θ, hc, hθ⟩ := ToralPoint.GaloisCorrection.lift (a := ρ (π.proj τ⁻¹)) (Z := Z)
    (τ := τ⁻¹) hw hv
  have hi : (ρ (π.proj τ⁻¹)).indexEquiv i ∈ S :=
    (ha (π.proj τ⁻¹)) ▸ Set.mem_image_of_mem _ ht.mem
  have hh : θ.coweightEquiv (D.datum.coroot (θ.indexEquiv i)) = D.datum.coroot i := by
    change θ.coweightMap _ = _
    rw [RootPairing.Hom.coroot_coweightMap_apply, _root_.Equiv.symm_apply_apply]
  have hact : torusAction F Ω B.T τ (B.cocharacters (D.datum.coroot i)) =
      B.cocharacters (D.datum.coroot (θ.indexEquiv i)) := by
    apply B.cocharacters.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply D.datum.flip.toPerfPair.injective
    refine LinearMap.ext fun x => ?_
    change D.datum.toLinearMap x
      (cocharacterAction (torusAction F Ω B.T) B.cocharacters τ (D.datum.coroot i)) =
      D.datum.toLinearMap x (D.datum.coroot (θ.indexEquiv i))
    rw [B.dual_action, he, ← hθ, LinearEquiv.coe_coe, θ.toLinearMap_weightEquiv]
    rcases hc.index_pair hr hi ht with h|h
    · rw [h] at hh ⊢
      rw [hh]
    · rw [h, D.datum.coroot_reflectionPerm, D.datum.coreflection_apply_self, map_neg] at hh
      rw [h, D.datum.coroot_reflectionPerm, D.datum.coreflection_apply_self, neg_eq_iff_eq_neg.mp hh]
  have hval : τ⁻¹ (Z (D.datum.root i)) = Z (D.datum.root (θ.indexEquiv i)) := by
    have hx : θ.weightEquiv (D.datum.root i) = D.datum.root (θ.indexEquiv i) :=
      RootPairing.Hom.root_weightMap_apply _ _ _ _
    rw [← hc.values, hx]
  have hfix : τ (Z (D.datum.root i)) = Z (D.datum.root i) ↔
      τ⁻¹ (Z (D.datum.root i)) = Z (D.datum.root i) := by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, eq_comm]
  rw [hact, if_congr hfix rfl rfl, hval]
  rcases hc.index_pair hr hi ht with h|h
  · rw [h, ite_eq_left rfl]
  · rw [h, D.datum.coroot_reflectionPerm, D.datum.coreflection_apply_self, map_neg,
      D.datum.root_reflectionPerm, D.datum.reflection_apply_self, map_neg]
    rw [ite_eq_right]
    intro heq
    have h₂ : (2 : Ω) ≠ 0 := PinnedOrbit.two_ne_zero (p := C.Q.toSplitPinning) C.weylG
      (C.A.index.symm ⟨i, Set.mem_univ _⟩)
    have hz := (mul_eq_zero.mp ((two_mul _).trans (neg_eq_iff_add_eq_zero.mp heq))).resolve_left h₂
    have ho := ht.order
    rw [hz, AddValuation.map_zero] at ho
    exact WithTop.top_ne_coe ho

end OrdinaryChart

namespace PairPositions.CentralizerChart
variable (B : P.CentralizerChart)
    (hr : ∀ r ∈ S, ∀ s ∈ S, D.datum.reflectionPerm r s ∈ S)
    (ha : ∀ g, (ρ g).indexEquiv '' S = S)

theorem oriented_coroot (ht : ToralPoint.OnePair F Z S i d) :
    B.datum.coroot P.a = B.cocharacters (D.datum.coroot i) ∨
    B.datum.coroot P.a = -B.cocharacters (D.datum.coroot i) := by
  rw [← B.coroot]
  rcases P.oriented_index ht with h|h
  · exact Or.inl (by rw [h])
  · right
    rw [h, D.datum.coroot_reflectionPerm, D.datum.coreflection_apply_self, map_neg]

include hr ha in
theorem action_oriented (ht : ToralPoint.OnePair F Z S i d) (τ : Gal(Ω/F)) :
    torusAction F Ω B.T τ (B.datum.coroot P.a) =
      if τ (Z (D.datum.root i)) = Z (D.datum.root i) then B.datum.coroot P.a
      else -B.datum.coroot P.a := by
  rcases B.oriented_coroot ht with h|h
  · rw [h, B.action_coroot_pair hr ha ht]
  · rw [h, map_neg, B.action_coroot_pair hr ha ht]
    split <;> rfl

include hr ha in
theorem mk_neg_oriented (ht : ToralPoint.OnePair F Z S i d)
    (r : ToralPoint.RootSquare F Z i n) (hn : ¬ IsSquare r.value) :
    Coinvariants.mk (torusAction F Ω B.T) (-B.datum.coroot P.a) = B.corootClass i 1 := by
  have hh := B.two_smul_corootClass hr ha ht r hn
  rw [two_smul, OrdinaryChart.corootClass, one_smul] at hh
  rw [OrdinaryChart.corootClass, one_smul]
  rcases B.oriented_coroot ht with h|h
  · rw [h, map_neg]
    exact neg_eq_iff_add_eq_zero.mpr hh
  · rw [h, neg_neg]

end PairPositions.CentralizerChart
end LocalLieFamily
end Langlands.Endoscopy.Weighted
