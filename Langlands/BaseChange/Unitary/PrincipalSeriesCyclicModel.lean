import Langlands.BaseChange.Unitary.SimilitudeCyclicEmbedding
import Langlands.BaseChange.PseudoCoefficient

/-! # Transport of the cyclic action and of Weyl labels -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open MeasureTheory Langlands.HarmonicAnalysis

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {U : Type v} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U}
  {V : SmoothRep.{0,u,u} ℂ G} {σ : CyclicBorelAction B}

namespace CyclicBorelAction

/-- The generator on the original representation space, which can live in any universe. -/
structure Generator (σ : CyclicBorelAction B) (ρ : Representation ℂ G U) where
  op : U ≃ₗ[ℂ] U
  intertwine : ∀ g v, op (ρ g v) = ρ (σ.automorphism g) (op v)
  period : op.toLinearMap ^ σ.degree = 1

namespace Generator

variable (A : σ.Generator ρ) (e : ρ.Equiv V.representation)

/-- Transport the generator along an equivalence with a smooth model. -/
noncomputable def transport : σ.Intertwiner V where
  equiv := Representation.Equiv.mk
    (e.toLinearEquiv.symm.trans (A.op.trans e.toLinearEquiv)) fun g => by
      refine LinearMap.ext fun v => ?_
      change e (A.op (e.symm (V.representation g v))) = V.representation (σ.automorphism g)
        (e (A.op (e.symm v)))
      rw [show e.symm (V.representation g v) = ρ g (e.symm v) from
        DFunLike.congr_fun (e.symm.isIntertwining' g) v, A.intertwine]
      exact DFunLike.congr_fun (e.isIntertwining' _) _
  period := by
    change (e.toLinearEquiv.conjAlgEquiv ℂ A.op.toLinearMap) ^ σ.degree = 1
    rw [← map_pow, A.period, map_one]

theorem transport_apply (v : U) : (A.transport e).equiv (e v) = e (A.op v) := by
  change e (A.op (e.symm (e v))) = _
  rw [e.symm_apply_apply]

/-- The image of a nonzero fixed vector determines the intertwiner on an irreducible. -/
theorem congr_of_fixed (hirr : ρ.IsIrreducible)
    (hv : Nontrivial (fixedVectors ρ B.level.subgroup))
    (hA : ∀ v ∈ fixedVectors ρ B.level.subgroup, A.op v = v)
    (J : σ.Intertwiner V) (hJ : ∀ v ∈ fixedVectors V.representation B.level.subgroup,
      J.equiv v = v) (v : U) : e (A.op v) = J.equiv (e v) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.nontrivial_iff_ne_bot.mp hv)
  have he : e x ∈ fixedVectors V.representation B.level.subgroup :=
    (fixedVectorsEquiv e B.level.subgroup ⟨x, hx⟩).property
  have hspan : v ∈ Submodule.span ℂ (Set.range fun g => ρ g x) := by
    rw [FiniteIndexRestriction.span_orbit_eq_top ρ hirr hx0]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    have heq (g) : e (ρ g x) = V.representation g (e x) := DFunLike.congr_fun (e.isIntertwining' g) x
    have hj : J.equiv (V.representation g (e x)) =
        V.representation (σ.automorphism g) (J.equiv (e x)) :=
      DFunLike.congr_fun (J.equiv.isIntertwining' g) _
    rw [A.intertwine, hA _ hx, heq, heq, hj, hJ _ he]
  | zero => simp; exact (map_zero J.equiv.toLinearEquiv).symm
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul r y _ hy => simp only [map_smul, hy]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem trace_eq (μ : Measure G) [μ.IsHaarMeasure] (hρ : IsAdmissible ρ)
    (hV : V.IsAdmissible) (J : σ.Intertwiner V) (h : ∀ v, e (A.op v) = J.equiv (e v)) :
    twistedDistribution μ ρ hρ A.op.toLinearMap =
      twistedDistribution μ V.representation hV J.equiv.toLinearMap :=
  twistedDistribution_eq_of_equivariant μ ρ hρ V.representation hV _ _ e.toLinearEquiv
    (fun g v => DFunLike.congr_fun (e.isIntertwining' g) v) h

end Generator
end CyclicBorelAction

namespace BorelData

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Reindex a labelled filtration after changing its reference character within the orbit. -/
theorem HasWeylWeights.relabel {χ ψ : B.UnramifiedCharacter} {S : Finset B.W}
    (hw : B.HasWeylWeights χ V S) {w : B.W} (he : χ.weylCharacter w = ψ.toMonoidHom) :
    ∃ L : Finset B.W, B.HasWeylWeights ψ V L := by
  classical
  let p := Equiv.mulRight w⁻¹
  let L := S.map p.toEmbedding
  have hp (x : B.W) : ψ.weylCharacter (p x) = χ.weylCharacter x := by
    have h := map_mul (Group.RelativeWeyl.torusAction B.borel.M) w⁻¹ (p x)⁻¹
    rw [← mul_inv_rev, show p x * w = x from inv_mul_cancel_right x w] at h
    unfold UnramifiedCharacter.weylCharacter
    rw [← he]
    exact MonoidHom.ext fun t => congrArg χ.toMonoidHom (DFunLike.congr_fun h t).symm
  let f : (S : Set B.W) ≃ (L : Set B.W) := p.subtypeEquiv (by
    intro x
    change x ∈ S ↔ p x ∈ S.map p.toEmbedding
    simp)
  obtain ⟨m, e, s, h⟩ := hw
  refine ⟨L, m, e.trans f, s, fun i => ?_⟩
  change Nonempty ((s.gradedRepresentation i).ρ.Equiv
    (Langlands.characterRepresentation (B.borel.halfModulus * ψ.weylCharacter (p (e i).val))))
  rw [hp]
  exact h i

end BorelData
end Langlands.BaseChange.Unitary.PrincipalSeries
