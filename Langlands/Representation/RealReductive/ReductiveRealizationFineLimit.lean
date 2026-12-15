import Langlands.Representation.RealReductive.ReductiveRealizationNondegenerateLimit
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.CartanLevi
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Fine limits and discrete series under changes of linear realization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory
open scoped Matrix
open private intertwinersLC from Langlands.Representation.RealReductive.Representation

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup A G) (S : RealReductiveGroup A H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)
  (hD : R.dagger = S.dagger) {δ : HilbertRepresentation.{v, z} G}

section Reflection

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

local notation "b" => R.subalgebraEquivOfToUnitsEquiv S e he 𝔱
local notation "𝔱'" => R.subalgebraOfToUnitsEquiv S e he 𝔱
local notation "F" => R.cartanFormEquivOfToUnitsEquiv S e he 𝔱

/-- The Cartan identification preserves root reflections, including their normalization. -/
theorem rootReflection_toUnitsEquiv (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) : S.rootReflection 𝔱' (F α) (b X) = b (R.rootReflection 𝔱 α X) := by
  have hvec : S.IsCorootVector 𝔱' (F α) (b (R.corootVector 𝔱 α)) := by
    intro Y
    obtain ⟨Z, rfl⟩ := (b).surjective Y
    change -traceForm ((b (R.corootVector 𝔱 α)).val : A) ((b Z).val : A) = (F α (b Z)).im
    rw [cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]
    exact R.isCorootVector_corootVector 𝔱 (R.existsUnique_isCorootVector h𝔱 α).exists Z
  obtain ⟨_, _, huniq⟩ := S.existsUnique_isCorootVector
    (R.isCartanSubalgebra_subalgebraOfToUnitsEquiv S e he 𝔱 h𝔱) (F α)
  have hc : S.corootVector 𝔱' (F α) = b (R.corootVector 𝔱 α) :=
    (huniq _ (S.isCorootVector_corootVector 𝔱' ⟨_, hvec⟩)).trans (huniq _ hvec).symm
  rw [rootReflection_apply, hc, cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv,
    cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv, rootReflection_apply, map_sub, map_smul]

end Reflection

include he hD

/-- The exclusion of reflections in the whole group survives the change of realization. -/
theorem isFineLimit_toUnitsEquiv (hδ : R.IsFineLimit δ) :
    S.IsFineLimit (δ.comapEquiv e.symm) := by
  obtain ⟨hnd, V, hClosed, hInv, 𝔱, lam, Δ, hV, hLimit, hNondegenerate, hFine⟩ := hδ
  let e₀ := identityComponentEquivOfContinuousMulEquiv e
  let he₀ := R.identityComponent_toUnits_equiv e S he
  have hInv' (g : H) (hg : g ∈ Subgroup.connectedComponentOfOne H) (x : δ.Space)
      (hx : x ∈ V) : (δ.comapEquiv e.symm).action g x ∈ V :=
    hInv (e.symm g) ((e₀.symm ⟨g, hg⟩).property) x hx
  have hG : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : G)))
  have hH : ConnectedSpace (Subgroup.connectedComponentOfOne H) :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : H)))
  let f := R.identityComponent.cartanFormEquivOfToUnitsEquiv S.identityComponent e₀ he₀ 𝔱
  refine ⟨R.isNondegenerateLimit_toUnitsEquiv S e he hD hnd, V, hClosed, hInv',
    R.identityComponent.subalgebraOfToUnitsEquiv S.identityComponent e₀ he₀ 𝔱,
    f lam, f '' Δ, hV, ?_, ?_, ?_⟩
  · exact R.identityComponent.isLimitOfDiscreteSeries_toUnitsEquiv S.identityComponent e₀ he₀ hD 𝔱
      hLimit
  · exact R.identityComponent.isNondegenerateParameter_cartanFormEquivOfToUnitsEquiv
      S.identityComponent e₀ he₀ 𝔱 hD hLimit.1.1 hNondegenerate
  intro β
  obtain ⟨α, rfl⟩ := f.surjective β
  intro hα hp hreal
  apply hFine α ((R.identityComponent.isRoot_cartanFormEquivOfToUnitsEquiv_iff
    S.identityComponent e₀ he₀ 𝔱 α).mp hα)
  · exact (R.identityComponent.rootPairing_cartanFormEquivOfToUnitsEquiv S.identityComponent
      e₀ he₀ 𝔱 hLimit.1.1 lam α).symm.trans hp
  obtain ⟨g, hg⟩ := hreal
  obtain ⟨k, rfl⟩ := e.surjective g
  refine ⟨k, fun X => ?_⟩
  specialize hg (R.identityComponent.subalgebraEquivOfToUnitsEquiv S.identityComponent e₀ he₀ 𝔱 X)
  rw [he, R.identityComponent.rootReflection_toUnitsEquiv S.identityComponent e₀ he₀ 𝔱
    hLimit.1.1 α X] at hg
  exact hg

/-- Admissibility is preserved by identifying the compact actions. -/
theorem isAdmissibleLC_toUnitsEquiv (hδ : IsAdmissibleLC δ.action R.maximalCompact) :
    IsAdmissibleLC (δ.comapEquiv e.symm).action S.maximalCompact := by
  intro d τ hτ
  let k := R.maximalCompactEquivOfToUnitsEquiv e S he hD
  let σ := τ.comp k.toMonoidHom
  have := hδ d σ (hτ.comp k.continuous)
  have hle : intertwinersLC (δ.comapEquiv e.symm).action S.maximalCompact d τ ≤
      intertwinersLC δ.action R.maximalCompact d σ := by
    intro T hT g x
    have h := hT (k g) x
    change T (σ g *ᵥ x) = δ.action (e.symm (e (g : G))) (T x) at h
    rwa [e.symm_apply_apply] at h
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Pull back the representation and push forward its slice Haar measure. -/
theorem isIrreducibleDiscreteSeries_toUnitsEquiv (hδ : R.IsIrreducibleDiscreteSeries δ) :
    S.IsIrreducibleDiscreteSeries (δ.comapEquiv e.symm) := by
  obtain ⟨hi, ha, m, hb, μ, hμ, hu, hl⟩ := hδ
  let : MeasurableSpace S.zeroGroup := borel _
  let : BorelSpace S.zeroGroup := ⟨rfl⟩
  let E := R.zeroGroupEquivOfToUnitsEquiv S e
  exact ⟨(δ.isIrreducible_comap_iff e.symm.toMonoidHom e.symm.continuous e.symm.surjective).mpr hi,
    R.isAdmissibleLC_toUnitsEquiv S e he hD ha, inferInstance, inferInstance, μ.map E,
    E.isHaarMeasure_map μ, R.isUnitaryOnZeroGroup_comapEquiv_symm S e δ hu,
    R.hasLpCoefficients_comapEquiv_symm S e he δ hD hl⟩

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup A G} {S : RealReductiveGroup A H}
  (P : ParabolicPair R) (Q : ParabolicPair S)
  (e : P.zeroLeviSubgroup ≃ₜ* Q.zeroLeviSubgroup)
  (he : ∀ g, Q.zeroLevi.toUnits (e g) = P.zeroLevi.toUnits g)
  (hD : R.dagger = S.dagger)

/-- The intrinsic identification of zero Levi groups identifies the two
trace-orthogonal Lie algebras in their ambient groups. -/
def zeroLeviLieEquivOfToUnitsEquiv : P.zeroLeviLieAlgebra ≃ₗ⁅ℝ⁆ Q.zeroLeviLieAlgebra :=
  ((P.zeroLeviLieEquiv Langlands.RealReductive.zeroLeviLieAlgebra).trans
    (P.zeroLevi.lieAlgEquivOfToUnitsEquiv e Q.zeroLevi he)).trans
    (Q.zeroLeviLieEquiv Langlands.RealReductive.zeroLeviLieAlgebra).symm

theorem coe_zeroLeviLieEquivOfToUnitsEquiv (X : P.zeroLeviLieAlgebra) :
    ((P.zeroLeviLieEquivOfToUnitsEquiv Q e he X : S.lieAlgebra) : A) = ((X : R.lieAlgebra) : A) := by
  rw [← Q.coe_zeroLeviLieEquiv Langlands.RealReductive.zeroLeviLieAlgebra]
  unfold zeroLeviLieEquivOfToUnitsEquiv
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]
  rfl

include he hD

/-- Transport the compact Cartan specifying cuspidality. -/
theorem isCuspidal_toUnitsEquiv (hp : P.IsCuspidal) : Q.IsCuspidal := by
  obtain ⟨T, ht, hk⟩ := hp
  let E := P.zeroLeviLieEquivOfToUnitsEquiv Q e he
  refine ⟨T.map E.toLieHom, LieSubalgebra.isCartanSubalgebra_map E T, ?_⟩
  rintro _ ⟨X, hx, rfl⟩
  change (E X : S.lieAlgebra) ∈ S.realKAlgebra
  rw [S.mem_realKAlgebra, P.coe_zeroLeviLieEquivOfToUnitsEquiv Q e he, ← hD]
  exact R.mem_realKAlgebra.mp (hk X hx)

/-- The fine basic predicate only uses the zero Levi realization and is
independent of the chosen exponent. -/
theorem isFineBasicData_toUnitsEquiv {δ : HilbertRepresentation.{v, z} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} (h : P.IsFineBasicData δ ν) (η : Q.ComplexDual) :
    Q.IsFineBasicData (δ.comapEquiv e.symm) η := by
  have hd : P.zeroLevi.dagger = Q.zeroLevi.dagger := by rw [zeroLevi_dagger, zeroLevi_dagger, hD]
  have hc := P.isCuspidal_toUnitsEquiv Q e he hD h.1.1
  have transfer := P.zeroLevi.isIrreducibleDiscreteSeries_toUnitsEquiv Q.zeroLevi e he hd (δ := δ)
  rcases h with ⟨⟨_, hs | ⟨_, hu⟩⟩, hf⟩
  · exact ⟨⟨hc, .inl (transfer hs)⟩, .inl (transfer hs)⟩
  rcases hf with hs | hf
  · exact ⟨⟨hc, .inl (transfer hs)⟩, .inl (transfer hs)⟩
  have hf' := P.zeroLevi.isFineLimit_toUnitsEquiv Q.zeroLevi e he hd hf
  exact ⟨⟨hc, .inr ⟨hf'.1, fun g => hu (e.symm g)⟩⟩, .inr hf'⟩

end Langlands.RealReductive.ParabolicPair
