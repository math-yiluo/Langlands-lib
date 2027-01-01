import Langlands.Endoscopy.Classification.LocalPrincipalMeasures
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.Representation.Aubert.GeneralLinearModulusCompatibilityProof
import Langlands.Group.GL.CountabilityProof

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory GeneralLinear BaseChange.TwistedVanDijk
universe g b

private def transport {X Z : Type*} [Group X] [Group Z] [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ* Z) (U : Subgroup X) : U ≃ₜ U.comap e.symm.toMonoidHom where
  toFun x := ⟨e x, show e.symm (e x) ∈ U by simp⟩
  invFun y := ⟨e.symm y, y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem target_na {X : Type*} [Group X] [TopologicalSpace X] [NonarchimedeanGroup X]
    {G : LocalGroup.{g}} (e : X ≃ₜ* G.X) : NonarchimedeanGroup G.X where
  is_nonarchimedean U hU := by
    have hV : e ⁻¹' U ∈ nhds (1 : X) := e.continuous.continuousAt.preimage_mem_nhds
      (by simpa using hU)
    obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean _ hV
    refine ⟨K.comap e.symm.toMonoidHom e.symm.continuous, ?_⟩
    intro x hx
    have : e (e.symm x) ∈ U := hK hx
    simpa using this

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} (H : E.TopologicalData)
  {n : ℕ} (S : BlockShape n)

/-- The product Levi with its own Haar measure. -/
def blockGroup : LocalGroup.{b} := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let := H.fieldT2
  have : ∀ j : Fin S.length, LocallyCompactSpace (Langlands.GeneralLinear (S.size j) E.Carrier) :=
    fun j => H.generalLinearLocallyCompactSpace (S.size j)
  have : ∀ j : Fin S.length, NonarchimedeanGroup (Langlands.GeneralLinear (S.size j) E.Carrier) :=
    fun j => H.generalLinearNonarchimedean (S.size j)
  let : MeasurableSpace (S.Levi E.Carrier) := borel _
  let : BorelSpace (S.Levi E.Carrier) := ⟨rfl⟩
  exact { X := S.Levi E.Carrier, haar := Measure.haar, identity := ⊤ }

set_option maxHeartbeats 1200000 in
/-- Transport the block parabolic and its integral compact factor to obtain
a normalized chart with the prescribed Levi and radical. -/
theorem exists_block {G : LocalGroup.{g}} (θ : G.X ≃ₜ* G.X) (hθ : Function.Involutive θ)
    (e : letI := H.topology; Langlands.GeneralLinear n E.Carrier ≃ₜ* G.X)
    (hl : letI := H.topology; ∀ x ∈ S.leviSubgroup E.Carrier, e.symm (θ (e x)) ∈ S.leviSubgroup E.Carrier)
    (hu : letI := H.topology; ∀ x ∈ S.unipotentSubgroup E.Carrier, e.symm (θ (e x)) ∈ S.unipotentSubgroup E.Carrier) :
    ∃ (τ : MulAut (blockGroup H S).X) (P : Descent G θ.toMulEquiv (blockGroup H S) τ),
      (∀ m, P.chart.i m = e (S.leviEmbedding E.Carrier m)) ∧
      (∀ u, e u ∈ P.chart.U ↔ u ∈ S.unipotentSubgroup E.Carrier) := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let := H.fieldT2
  let := H.generalLinearLocallyCompactSpace n
  let := H.generalLinearNonarchimedean n
  let := H.generalLinearSecondCountableTopology n
  have : ∀ j : Fin S.length, SecondCountableTopology (Langlands.GeneralLinear (S.size j) E.Carrier) :=
    fun j => H.generalLinearSecondCountableTopology (S.size j)
  let : SecondCountableTopology (blockGroup H S).X := inferInstanceAs (SecondCountableTopology (S.Levi E.Carrier))
  let : SecondCountableTopology G.X := e.symm.toHomeomorph.secondCountableTopology
  let : NonarchimedeanGroup G.X := target_na (G := G) e
  let i : (blockGroup H S).X →ₜ* G.X :=
    { toFun := fun m => e (S.leviEmbedding E.Carrier m)
      map_one' := (congrArg e (map_one (S.leviEmbedding E.Carrier))).trans (map_one e)
      map_mul' := fun x y => (congrArg e (map_mul (S.leviEmbedding E.Carrier) x y)).trans (map_mul e _ _)
      continuous_toFun := e.continuous.comp (S.leviEmbeddingContinuous E.Carrier).continuous }
  let U := (S.unipotentSubgroup E.Carrier).comap e.symm.toMonoidHom
  let Q := (S.parabolic E.Carrier).comap e.symm.toMonoidHom
  let K := (integralGL E.Carrier n).comap e.symm.toMonoidHom
  have hc : IsClosed (U : Set G.X) := (S.isClosed_unipotentSubgroup E.Carrier).preimage e.symm.continuous
  have hq : IsClosed (Q : Set G.X) := (S.isClosed_parabolic E.Carrier).preimage e.symm.continuous
  have hk : IsCompact (K : Set G.X) := e.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_integralGL n)
  have hn : ∀ m, i m ∈ Subgroup.normalizer (U : Set G.X) := by
    intro m y
    change e.symm y ∈ S.unipotentSubgroup E.Carrier ↔
      e.symm (e (S.leviEmbedding E.Carrier m) * y * (e (S.leviEmbedding E.Carrier m))⁻¹) ∈ S.unipotentSubgroup E.Carrier
    rw [map_mul, map_mul, map_inv, e.symm_apply_apply]
    exact S.generalSemidirectDecomposition.levi_le_normalizer (S.leviEquiv E.Carrier m).property _
  let F : (blockGroup H S).X × U ≃ₜ Q :=
    ((Homeomorph.refl (S.Levi E.Carrier)).prodCongr
      (transport e (S.unipotentSubgroup E.Carrier)).symm).trans
        ((parabolicProductHomeomorph (R := E.Carrier) S).trans (transport e (S.parabolic E.Carrier)))
  have hf : ∀ x, (F x).val = i x.1 * x.2.val := by
    intro x
    change e (S.leviEmbedding E.Carrier x.1 * e.symm x.2.val) = e _ * _
    rw [map_mul, e.apply_symm_apply]
  have hQK : ∀ g : G.X, ∃ q ∈ Q, ∃ k ∈ K, g = q * k := by
    intro g
    obtain ⟨q, hq', k, hk', he⟩ := exists_parabolic_mul_integralGL S (e.symm g)
    refine ⟨e q, show e.symm (e q) ∈ S.parabolic E.Carrier by simpa only [e.symm_apply_apply] using hq', e k,
      show e.symm (e k) ∈ integralGL E.Carrier n by simpa only [e.symm_apply_apply] using hk', ?_⟩
    rw [← map_mul, ← he, e.apply_symm_apply]
  obtain ⟨du, dk, hdu, hdk, hm⟩ := exists_iwasawa (G := G) (M := blockGroup H S) i U Q K hc hq hk hn F hf hQK
  have hp : Topology.IsClosedEmbedding (fun x : (blockGroup H S).X × U => i x.1 * x.2.val) := by
    rw [← funext hf]
    exact hq.isClosedEmbedding_subtypeVal.comp F.isClosedEmbedding
  have hi : Topology.IsEmbedding i := e.toHomeomorph.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal.comp (S.leviEquivContinuous E.Carrier).toHomeomorph.isEmbedding)
  have hL : ∀ m, ∃ n, i n = θ (i m) := by
    intro m
    obtain ⟨n, he⟩ := hl _ (S.leviEquiv E.Carrier m).property
    exact ⟨n, (congrArg e he).trans (e.apply_symm_apply _)⟩
  have hU : ∀ x ∈ U, θ x ∈ U := by
    intro x hx
    have h := hu (e.symm x) hx
    rw [e.apply_symm_apply] at h
    exact h
  obtain ⟨τ, P, hi', hu'⟩ := exists_descent (G := G) (M := blockGroup H S) θ hθ i hi hL U hc hU hn hp K hk du dk hm
  refine ⟨τ, P, fun m => by rw [hi']; rfl, fun u => ?_⟩
  rw [hu']
  change e.symm (e u) ∈ S.unipotentSubgroup E.Carrier ↔ _
  rw [e.symm_apply_apply]

end Langlands.Endoscopy.Classification.PrincipalCuts
