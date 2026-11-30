import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.Representation.Character.TransportProof

/-! # The formal-degree integral of a conjugated finite-rank test operator -/

noncomputable section

namespace Langlands.JacquetLanglands.EllipticCoefficient

open MeasureTheory HarmonicAnalysis
open Langlands.BaseChange (IsCentralFormalDegree)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G ⧸ Subgroup.center G)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Schur orthogonality integrates a matrix coefficient of a conjugated
finite-rank test operator to the coefficient at the identity times the trace
of the operator, divided by the formal degree. -/
theorem exists_conjugatedTestIntegral (μ : Measure (G ⧸ Subgroup.center G))
    (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (π : Representation ℂ G V) (hπ : IsAdmissible π) {d : ℝ}
    (hd : IsCentralFormalDegree μ π d) (f : SchwartzBruhat G) (v : V) (ℓ : SmoothDual π) :
    ∃ a : G ⧸ Subgroup.center G → ℂ,
      (∀ x : G, a (QuotientGroup.mk x) = ℓ.val
        (π x⁻¹ (Hecke.integratedAction ν π hπ.1 f (π x v)))) ∧
      ∫ q, a q ∂μ = (d : ℂ)⁻¹ * ℓ.val v * Character.distribution ν π hπ f := by
  classical
  obtain ⟨K, -, -, hK⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  have hf := hK f (Finset.mem_singleton_self f)
  let S := fixedVectors π K.toSubgroup
  let : FiniteDimensional ℂ S := hπ.2 K
  let a := Hecke.integratedActionToFixed ν π hπ.1 hf
  let b := Module.finBasis ℂ S
  let I := Fin (Module.finrank ℂ S)
  let w (i : I) : V := (b i : V)
  have ha (k : K) (u : V) : a (π (k.val)⁻¹ u) = a u := by
    apply Subtype.ext
    change Hecke.integratedAction ν π hπ.1 f (π (k.val)⁻¹ u) = _
    rw [Character.integratedAction_right_input, inv_inv]
    exact congrArg (fun g => Hecke.integratedAction ν π hπ.1 g u)
      (((Hecke.TestFunction.mem_biInvariant_iff _ _ f).mp hf).2 k)
  let forms (i : I) : SmoothDual π :=
    ⟨(b.coord i).comp a, by
      change IsSmoothVector π.dual ((b.coord i).comp a)
      refine ⟨K, fun k => ?_⟩
      apply LinearMap.ext
      intro u
      change b.coord i (a (π (k.val)⁻¹ u)) = b.coord i (a u)
      rw [ha]⟩
  have hsum (u : V) : (Hecke.integratedAction ν π hπ.1 f) u =
      ∑ i : I, (forms i).val u • w i := by
    change S.subtype (a u) = _
    calc
      S.subtype (a u) = S.subtype (∑ i : I, b.coord i (a u) • b i) :=
        congrArg S.subtype (b.sum_repr (a u)).symm
      _ = _ := by simp only [map_sum, map_smul]; rfl
  choose ψ hψ hInt hval using fun i : I => hd.2 v (w i) (forms i) ℓ
  refine ⟨fun q => ∑ i : I, ψ i q, fun x => ?_, ?_⟩
  · simp only [hψ]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  · rw [integral_finsetSum Finset.univ (fun i _ => hInt i)]
    simp_rw [hval, ← Finset.mul_sum]
    congr 1
    rw [Character.distribution_eq_fixedVectors ν π hπ K hf,
      LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [forms, w, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
      LinearMap.comp_apply]
    rfl

end Langlands.JacquetLanglands.EllipticCoefficient
