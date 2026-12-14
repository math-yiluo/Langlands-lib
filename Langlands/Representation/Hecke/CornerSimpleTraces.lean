import Langlands.RingTheory.SimpleModuleTraceZero
import Langlands.Representation.Hecke.LevelHeckeCornerComparisonProof
import Langlands.Representation.Hecke.SimpleCornerRealizationProof
import Langlands.Representation.Character.CornerTrace

/-! # Simple modules and matrix traces at a compact open level -/

noncomputable section

namespace Langlands.Hecke.LevelCorner

open MeasureTheory HarmonicAnalysis Shimura.LevelHecke

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

local notation "B" => HeckeAlgebra.Corner μ K hK

/-- The normalized corner comparison as a unital algebra equivalence. -/
def algEquiv : LevelHeckeAlgebra ℂ K.toSubgroup ≃ₐ[ℂ] B := by
  let e := linearEquiv μ K hK
  have hm (a b) : e (a * b) = e a * e b := toCorner_mul μ K hK a b
  refine AlgEquiv.ofLinearEquiv e ?_ hm
  obtain ⟨b, hb⟩ := e.surjective 1
  simpa only [one_mul, hb, mul_one] using (hm 1 b).symm

theorem algEquiv_apply (a : LevelHeckeAlgebra ℂ K.toSubgroup) :
    algEquiv μ K hK a = toCorner μ K hK a := rfl

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- A uniform fixed-vector bound gives the corresponding rank bound on all
simple modules of the Haar corner. -/
theorem simple_rank_bound {d : ℕ}
    (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      IsSmooth ρ → ρ.IsIrreducible → Module.rank ℂ (fixedVectors ρ K.toSubgroup) ≤ d) :
    SimpleModuleRankBound ℂ B d := by
  intro W _ _ _ _ hs
  obtain ⟨P, hp, he⟩ := simpleCornerModuleRealization G μ K hK W hs
  let := cornerModule μ P.representation P.isSmooth K hK
  have := cornerModule_isScalarTower μ P.representation P.isSmooth K hK
  obtain ⟨e⟩ := he
  rw [← (e.restrictScalars ℂ).rank_eq]
  exact h _ P.representation P.isSmooth hp

/-- Vanishing of all admissible characters implies trace vanishing on simple
modules of a corner, provided smooth irreducibles are admissible. -/
theorem simple_trace_zero (a : B)
    (had : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      IsSmooth ρ → ρ.IsIrreducible → IsAdmissible ρ)
    (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (ha : IsAdmissible ρ), Character.distribution μ ρ ha (Character.cornerTestFunction μ K hK a) = 0) :
    SimpleModuleTraceZero ℂ a := by
  intro W _ _ _ _ _ hs
  obtain ⟨P, hp, he⟩ := simpleCornerModuleRealization G μ K hK W hs
  let := cornerModule μ P.representation P.isSmooth K hK
  have := cornerModule_isScalarTower μ P.representation P.isSmooth K hK
  obtain ⟨e⟩ := he
  have ha := had _ P.representation P.isSmooth hp
  have := ha.2 K
  have hz := h _ P.representation ha
  rw [Character.distribution_cornerTestFunction] at hz
  let b := cornerAction μ P.representation P.isSmooth K hK a
  have heq : (e.restrictScalars ℂ).conj b = DistribSMul.toLinearMap ℂ W a := by
    apply LinearMap.ext
    intro w
    change e (a • e.symm w) = a • w
    rw [e.map_smul, e.apply_symm_apply]
  rw [← heq, LinearMap.trace_conj']
  exact hz

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- The simple trace condition on a Haar corner suffices for arbitrary matrix
representations of the level algebra. -/
theorem matrix_trace_zero {a : LevelHeckeAlgebra ℂ K.toSubgroup}
    (h : SimpleModuleTraceZero ℂ (toCorner μ K hK a)) {m : ℕ}
    (φ : LevelHeckeAlgebra ℂ K.toSubgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    (φ a).trace = 0 := by
  let e := algEquiv μ K hK
  have he : SimpleModuleTraceZero ℂ (e a) := h
  simpa using he.matrix_trace (φ.comp e.symm.toAlgHom)

end Langlands.Hecke.LevelCorner
