import Langlands.Endoscopy.TwistedAubert.CellRepresentatives
import Langlands.Representation.Aubert.General.GLOppositeTransport
import Langlands.Group.GL.BlockIwahoriBasis
import Langlands.Group.GL.OppositeBlockIntersection
import Langlands.Representation.Parabolic.QuotientCompactProof

/-! # Open-cell representatives in block coordinates -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CellMap
open GeneralLinear Aubert.General
universe u v w
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)
  {n : ℕ} (B : BlockShape n)

/-- The covariance action on the sections of the upper block induction. -/
abbrev covariance : letI := D.topology
    ∀ X : SmoothRep.{0,u,max u v} ℂ (B.Levi E.Carrier),
      Representation ℂ (B.parabolic E.Carrier) X :=
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  fun X => B.inducingRepresentation (D.leviHalfCharacter B) X.representation

private theorem levels : letI := D.topology
    ∀ W : OpenSubgroup (GeneralLinear n E.Carrier), ∃ K : OpenSubgroup (GeneralLinear n E.Carrier),
      IsCompact (K : Set (GeneralLinear n E.Carrier)) ∧
      IsOppositeCellLevel (B.parabolic E.Carrier) (B.oppositeUnipotentSubgroup E.Carrier) K ∧
      K ≤ W := by
  let := D.topology
  intro W
  obtain ⟨K,hK,hle,hf⟩ := B.exists_compactOpenSubgroup_hasBlockIwahoriFactorization D
    (W.isOpen.mem_nhds W.one_mem)
  refine ⟨K, hK, ?_, hle⟩
  intro k hk
  obtain ⟨⟨l,m,r⟩, e⟩ := hf.1.2 (⟨k⁻¹, K.inv_mem hk⟩ : K)
  have he : l.val * m.val * r.val = k⁻¹ := congrArg Subtype.val e
  refine ⟨r.val⁻¹ * m.val⁻¹, (B.parabolic E.Carrier).mul_mem
    ((B.parabolic E.Carrier).inv_mem (B.unipotentSubgroup_le_parabolic _ r.property.2))
    ((B.parabolic E.Carrier).inv_mem (B.leviSubgroup_le_parabolic _ m.property.2)),
    l.val⁻¹, (B.oppositeUnipotentSubgroup E.Carrier).inv_mem l.property.2,
    K.inv_mem l.property.1, ?_⟩
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using (congrArg Inv.inv he).symm

private theorem balance : letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    letI := D.fieldT2
    letI := D.generalLinearLocallyCompactSpace n
    letI := D.generalLinearNonarchimedean n
    ∀ m : B.leviSubgroup E.Carrier,
      HaarModulus.closedInverseHalfCharacter (B.oppositeUnipotentSubgroup E.Carrier)
        (B.isClosed_oppositeUnipotentSubgroup E.Carrier) (B.leviSubgroup E.Carrier)
        (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup E.Carrier) m =
      HaarModulus.closedHalfCharacter (B.unipotentSubgroup E.Carrier)
        (B.isClosed_unipotentSubgroup E.Carrier) (B.parabolic E.Carrier)
        B.generalSemidirectDecomposition.le_normalizer
        ⟨m,B.generalSemidirectDecomposition.levi_le m.property⟩ := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearNonarchimedean n
  intro m
  obtain ⟨l,rfl⟩ := (B.leviEquiv E.Carrier).surjective m
  let e := inverseTransposeContinuous n E.Carrier
  have hu : ∀ x, x ∈ B.oppositeUnipotentSubgroup E.Carrier ↔ e x ∈ B.unipotentSubgroup E.Carrier :=
    fun x => (B.inverseTranspose_mem_unipotentSubgroup_iff E.Carrier x).symm
  have hm : ∀ x, x ∈ B.leviSubgroup E.Carrier ↔ e x ∈ B.leviSubgroup E.Carrier :=
    fun x => (B.inverseTranspose_mem_leviSubgroup_iff E.Carrier x).symm
  rw [GroupTransport.closedInverseHalfCharacter_transport e hu hm
    (B.isClosed_unipotentSubgroup E.Carrier) _ B.generalSemidirectDecomposition.levi_le_normalizer]
  let q := B.oppositeToUpperInverseTranspose E.Carrier (B.oppositeLeviInParabolic E.Carrier l)
  let δ := HaarModulus.closedHalfCharacter (B.unipotentSubgroup E.Carrier)
    (B.isClosed_unipotentSubgroup E.Carrier) (B.parabolic E.Carrier)
    B.generalSemidirectDecomposition.le_normalizer
  change (δ q)⁻¹ = δ (B.leviInParabolic E.Carrier l)
  have heq : δ = D.parabolicHalfModulus B := B.generalHalfCharacter_eq (D.leviModulus B)
    (D.isOpen_ker_leviModulus B) (Parabolic.generalLinearModulusCompatibility E D B)
  rw [heq, D.parabolicHalfModulus_section, D.parabolicHalfModulus_oppositeToUpperInverseTranspose,
    D.oppositeParabolicHalfModulus_section, inv_inv]

set_option maxHeartbeats 1200000 in
/-- Use a map invariant by the lower radical to project open-cell sections
of the upper induction, retaining simultaneous representatives. -/
theorem blockRepresentatives : letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    ∀ (X : SmoothRep.{0,u,max u v} ℂ (B.Levi E.Carrier))
      (θ : GeneralLinear n E.Carrier ≃ₜ* GeneralLinear n E.Carrier),
      Function.Involutive θ → (∀ x, x ∈ B.parabolic E.Carrier ↔ θ x ∈ B.parabolic E.Carrier) →
      (∀ x, x ∈ B.oppositeUnipotentSubgroup E.Carrier ↔ θ x ∈ B.oppositeUnipotentSubgroup E.Carrier) →
      let P := B.parabolic E.Carrier
      let τ := covariance D B X
      let ρ := Induction.smoothInduced P τ
      ∀ (S : Induction.SmoothFunctions P τ ≃ₗ[ℂ] Induction.SmoothFunctions P τ) (A : X ≃ₗ[ℂ] X),
      (∀ f x, Induction.eval P τ (S f) (θ x) = A (Induction.eval P τ f x)) →
      ∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (q : Induction.SmoothFunctions P τ →ₗ[ℂ] V),
      (∀ (u : B.oppositeUnipotentSubgroup E.Carrier) y, q (ρ u y) = q y) →
      ∃ L : X →ₗ[ℂ] V,
        (∀ t, ∃ y, L t = q y ∧ L (A t) = q (S y) ∧
          ∀ m : B.Levi E.Carrier, L (X.representation m t) =
            (D.leviHalfModulus B m : ℂ) • q (ρ (B.leviEmbedding E.Carrier m) y)) ∧
        ∀ y, (∀ g, Induction.eval P τ y g ≠ 0 → ∃ p ∈ P,
          ∃ u ∈ B.oppositeUnipotentSubgroup E.Carrier, g = p * u) → ∃ t, L t = q y := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearNonarchimedean n
  intro X θ hθ hP hU P τ ρ S A hS V _ _ q hq
  let : CompactSpace (Induction.LeftQuotient P) := Parabolic.parabolicQuotientCompact E D B
  have hp : Continuous (B.generalSemidirectDecomposition (F := E.Carrier)).projection := by
    simp_rw [show ⇑(B.generalSemidirectDecomposition (F := E.Carrier)).projection =
      (B.leviEquivContinuous E.Carrier) ∘ (B.leviProjectionContinuous E.Carrier) from
        funext B.generalSemidirectDecomposition_projection]
    exact (B.leviEquivContinuous E.Carrier).continuous.comp (B.leviProjectionContinuous E.Carrier).continuous
  have hd (x : GeneralLinear n E.Carrier) (hx : x ∈ P)
      (hu : x ∈ B.oppositeUnipotentSubgroup E.Carrier) : x = 1 := by
    apply (inverseTranspose n E.Carrier).injective
    rw [map_one]
    exact B.eq_one_of_mem_oppositeParabolic_of_mem_unipotentSubgroup E.Carrier
      ((B.inverseTranspose_mem_oppositeParabolic_iff E.Carrier x).mpr hx)
      ((B.inverseTranspose_mem_unipotentSubgroup_iff E.Carrier x).mpr hu)
  have hc := Parabolic.generalLinearModulusCompatibility E D B
  obtain ⟨L,hl,hr⟩ := representatives B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup E.Carrier) (B.isClosed_oppositeUnipotentSubgroup E.Carrier)
    (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup E.Carrier)
    ((Parabolic.productToEmbeddedLevi B).obj X) hp hd (levels D B) (balance D B) θ hθ hP hU τ
    (B.generalInducingRepresentation_eq _ (D.isOpen_ker_leviModulus B) hc X).symm S A hS q hq
  refine ⟨L, ?_, hr⟩
  intro t
  obtain ⟨y,hy,hz,hm⟩ := hl t
  refine ⟨y,hy,hz,fun m => ?_⟩
  have h := hm (B.leviEquiv E.Carrier m)
  change L (X.representation ((B.leviEquiv E.Carrier).symm (B.leviEquiv E.Carrier m)) t) = _ at h
  rw [MulEquiv.symm_apply_apply, B.generalHalfCharacter_eq _ (D.isOpen_ker_leviModulus B) hc] at h
  rw [← D.parabolicHalfModulus_section B m]
  exact h

end Langlands.Endoscopy.TwistedAubert.CellMap
