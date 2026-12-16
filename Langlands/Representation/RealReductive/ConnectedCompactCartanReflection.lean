import Langlands.Representation.RealReductive.CompactRootWallChambers
import Langlands.Representation.RealReductive.CayleyLeviOrbit
import Langlands.Representation.RealReductive.CompactCartanReflectionWeylAction
import Langlands.Representation.RealReductive.CompactCartanTranslationSpectrum
import Langlands.Representation.RealReductive.FineLimitSingularCorootData
import Langlands.Representation.RealReductive.ReductiveRealizationLimitOfDiscreteSeries
import Langlands.Representation.RealReductive.IdentityComponentRegularCharacterTransferProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesEquivalence

/-! # Reflection obstructions at a compact Cartan in a connected group -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace RealReductiveGroup
open private im_apply_rootReflection_self from
  Langlands.Representation.RealReductive.CompactCartanReflectionWeylAction
open private exp_mem_compactCartan from Langlands.Representation.RealReductive.CompactCartanCharacterDataProof

set_option maxHeartbeats 200000 in
/-- On a compact Cartan the reflection of a noncompact root cannot be represented
by conjugation in a connected group. -/
theorem not_isRealizedReflection_of_not_isCompactRoot [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {β : t →ₗ[ℝ] ℂ} (ht : R.IsCompactCartan t)
    (hβ : R.IsRoot t β) (hn : ¬R.IsCompactRoot t β) : ¬ R.IsRealizedReflection R t β := by
  rintro ⟨g, hg⟩
  have had (Y : t) : R.adjoint g Y = (R.rootReflection t β Y : R.lieAlgebra) := by
    apply Subtype.ext
    rw [R.coe_adjoint_apply]
    exact hg Y
  have he : R.conjSubalgebra g t = t := conjSubalgebra_eq_of_mapsTo (fun Y hY => by
    rw [had ⟨Y, hY⟩]
    exact (R.rootReflection t β ⟨Y,hY⟩).property)
  have hk : g ∈ R.maximalCompact := R.mem_maximalCompact_of_compactCartan_normalizer ht
    ⟨by rw [connectedComponentOfOne_eq_top]; trivial,
      Subgroup.mem_normalizer_iff.mpr fun a => (R.mem_compactCartanSubgroup_conj_iff he a).symm⟩
  obtain ⟨S, _, _, ha, hb⟩ := exists_adjacent_positiveSystems ht hβ
  obtain ⟨X, hx, hr⟩ := exists_compactRegular_of_adjacent ht ha hb hn
  have hfix : R.adjoint g X = X := by rw [had, R.rootReflection_apply, hx]; simp
  obtain ⟨Y, hy⟩ := R.exists_cartan_exp_eq_of_compactRegular ht ha hr hk hfix
  have hg' : g ∈ R.compactCartanSubgroup t := hy ▸ exp_mem_compactCartan R t ht Y.property
  let N := R.compactCartanCorootGenerator β
  have hN : (β N).im = 2 := by rw [show β N = 2 * Complex.I from R.compactCartanCorootGenerator_value ht hβ]; simp
  have hnz : (β N).im ≠ 0 := by rw [hN]; norm_num
  have hpos := R.rootPairing_self_pos_of_im_ne_zero ht.2 hnz
  have hEq : R.rootReflection t β N = N := Subtype.ext
    ((had N).symm.trans ((R.mem_compactCartanSubgroup.mp hg').2 N N.property))
  have hf := im_apply_rootReflection_self R hpos.ne' N
  rw [hEq, hN] at hf
  norm_num at hf

/-- When the ambient group is connected, passing to the identity component in
the Cartan data introduces no additional reflection representatives. -/
theorem not_isRealizedReflection_identityComponent [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.identityComponent.lieAlgebra} {β : t →ₗ[ℝ] ℂ}
    (ht : R.identityComponent.IsCompactCartan t) (hβ : R.identityComponent.IsRoot t β)
    (hn : ¬R.identityComponent.IsCompactRoot t β) :
    ¬ R.identityComponent.IsRealizedReflection R t β := by
  let : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  rintro ⟨g,hg⟩
  apply not_isRealizedReflection_of_not_isCompactRoot ht hβ hn
  refine ⟨⟨g, by rw [connectedComponentOfOne_eq_top]; trivial⟩, fun X => ?_⟩
  simpa only [identityComponent_toUnits] using hg X

/-- No compact root of the Cartan pairs to zero with this parameter. -/
def IsRegularOnCompactRoots (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    (lam : t →ₗ[ℝ] ℂ) : Prop :=
  ∀ β, R.IsCompactRoot t β → R.rootPairing t lam β ≠ 0

theorem IsRegularOnCompactRoots.nondegenerate {t : LieSubalgebra ℝ R.lieAlgebra}
    {lam : t →ₗ[ℝ] ℂ} (hr : R.IsRegularOnCompactRoots lam) (Δ : Set (t →ₗ[ℝ] ℂ)) :
    R.IsNondegenerateParameter t lam Δ := fun β _ => hr β

set_option maxHeartbeats 1000000 in
/-- In a connected group, a limit regular on all compact roots is fine.
Use the whole space on the identity component and the transported parameter. -/
theorem IsRegularOnCompactRoots.isFineLimit [ConnectedSpace G] {t : LieSubalgebra ℝ R.lieAlgebra}
    {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v,w} G}
    (hr : R.IsRegularOnCompactRoots lam) (hl : R.IsLimitOfDiscreteSeries t lam Δ δ)
    (hi : δ.IsIrreducible) : R.IsFineLimit δ := by
  let H := Subgroup.connectedComponentOfOne G
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let S := R.identityComponent
  let e : G ≃ₜ* H := identityComponentContinuousMulEquiv.symm
  have he : ∀ g, S.toUnits (e g) = R.toUnits g := fun _ => rfl
  have hD : R.dagger = S.dagger := rfl
  let t' := R.subalgebraOfToUnitsEquiv S e he t
  let F := R.cartanFormEquivOfToUnitsEquiv S e he t
  have htr := R.isLimitOfDiscreteSeries_toUnitsEquiv S e he hD t hl
  have hr' : S.IsRegularOnCompactRoots (F lam) := by
    intro γ hc
    obtain ⟨α, rfl⟩ := F.surjective γ
    rw [R.rootPairing_cartanFormEquivOfToUnitsEquiv S e he t hl.1.1]
    exact hr α ((R.isCompactRoot_cartanFormEquivOfToUnitsEquiv_iff S e he t hD α).mp hc)
  let V : Submodule ℂ δ.Space := ⊤
  have hcl : IsClosed (V : Set δ.Space) := by simp [V]
  have hinv (g : G) (_ : g ∈ H) (x : δ.Space) (_ : x ∈ V) : δ.action g x ∈ V := Submodule.mem_top
  let b : V ≃ₗᵢ[ℂ] δ.Space := { Submodule.topEquiv with norm_map' := fun _ => rfl }
  have hEq : (δ.comapEquiv e.symm).IsEquivalent (δ.subrepresentation H V hcl hinv) := by
    refine ⟨b.symm.toContinuousLinearEquiv, fun g x => ?_⟩
    apply Subtype.ext
    rfl
  have hlim := S.isLimitOfDiscreteSeries_of_equivalent htr hEq
  have hnd := hr'.nondegenerate (F '' Δ)
  let W : Fin 1 → Submodule ℂ δ.Space := fun _ => V
  have hW : DirectSum.IsInternal W := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_subsingleton W) (by simp [W,V])
  let : Nontrivial δ.Space := hi.1
  refine ⟨⟨hi, 1, W, hW, fun _ => ⟨hcl, hinv, t', F lam, F '' Δ, hlim, hnd⟩⟩,
    V, hcl, hinv, t', F lam, F '' Δ, top_ne_bot, hlim, hnd, fun γ hγ hz => ?_⟩
  exact not_isRealizedReflection_identityComponent hlim.1 hγ (fun hc => hr' γ hc hz)

end RealReductiveGroup

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- In a connected zero Levi the noncompact roots of the compact Cartan
are exactly the roots with a reflection lattice obstruction. -/
theorem hasReflectionLatticeObstruction_iff_not_isCompactRoot [ConnectedSpace P.zeroLeviSubgroup]
    {t : LieSubalgebra ℝ P.zeroLevi.identityComponent.lieAlgebra} {β : t →ₗ[ℝ] ℂ}
    (hR : R.IsConnectedRealPoints) (ht : P.zeroLevi.identityComponent.IsCompactCartan t)
    (hβ : P.zeroLevi.identityComponent.IsRoot t β) :
    P.zeroLevi.identityComponent.HasReflectionLatticeObstruction P.zeroLevi t β ↔
      ¬ P.zeroLevi.identityComponent.IsCompactRoot t β := by
  rw [P.hasReflectionLatticeObstruction_iff_not_isRealizedReflection hR ht hβ]
  exact ⟨fun h hc => h ⟨P.zeroLevi.compactRootReflectionInFullGroup ht hc,
    P.zeroLevi.compactRootReflectionInFullGroup_spec ht hc⟩,
    RealReductiveGroup.not_isRealizedReflection_identityComponent ht hβ⟩

end ParabolicPair
end Langlands.RealReductive
