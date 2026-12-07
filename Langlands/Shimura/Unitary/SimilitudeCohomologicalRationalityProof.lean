import Langlands.Shimura.Unitary.SimilitudeCohomologicalRationalityStatement
import Langlands.Shimura.Unitary.SimilitudeCohomologicalHeckeRationalityProof
import Langlands.Shimura.LevelHeckeNumberFieldModel

/-! # Proof of rationality of cohomological finite parts of the Harris similitude group

This file proves `SimilitudeCohomologicalRationalityStatement` for every Harris chart: the
rational Hecke structures of `SimilitudeCohomologicalHeckeRationalityStatement` on the fixed
vectors of `π_f` give a model of `π_f` over a number field. See
`SimilitudeCohomologicalRationalityProof.md`.
-/

noncomputable section

open scoped TensorProduct
open Topology NumberField _root_.Algebra

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Archimedean

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

omit [IsScalarTower E F A] in
/-- A nonzero smooth representation of the finite adelic similitude group has nonzero fixed
vectors under some compact open subgroup. -/
theorem exists_compactOpenLevel_fixedVectors_ne_bot {Vf : Type} [AddCommGroup Vf] [Module ℂ Vf]
    [Nontrivial Vf] (πf : Representation ℂ D.rationalInvolution.FiniteAdelicPoints Vf)
    (hπ : IsSmooth πf) :
    have : Module.Finite ℚ A := D.finite_rat
    ∃ U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
      fixedVectors πf U.subgroup ≠ ⊥ := by
  have : Module.Finite ℚ A := D.finite_rat
  have := t2Space_finiteAdeles ℚ
  have := Langlands.Global.finiteAdeles_locallyCompactSpace ℚ
  have := Langlands.Global.finiteAdeles_totallyDisconnectedSpace ℚ
  obtain ⟨v, hv⟩ := exists_ne (0 : Vf)
  obtain ⟨K, hvK⟩ := hπ v
  obtain ⟨H, hHc, hHK⟩ := D.rationalInvolution.exists_compact_openSubgroup_subset_points
    (Langlands.Global.FiniteAdeles ℚ) K.mem_nhds_one
  refine ⟨⟨H, hHc⟩, fun h => hv ?_⟩
  have hvH : v ∈ fixedVectors πf (⟨H, hHc⟩ : CompactOpenLevel _).subgroup :=
    fun g => hvK ⟨g, hHK g.2⟩
  rw [h] at hvH
  exact (Submodule.mem_bot ℂ).mp hvH

/-- Rational Hecke structures on the fixed vectors of cohomological finite parts give the
rationality of the finite parts. -/
theorem similitudeCohomologicalRationality_of_hecke
    (hA : D.SimilitudeCohomologicalHeckeRationalityStatement C) :
    D.SimilitudeCohomologicalRationalityStatement C := by
  intro hD K₀ _ _ j₀ W _ _ _ ρ₀ hρ₀ Vinf _ _ ρinf πinf hGK hirrGK Vf _ _ πf hπf hadm Ξ hΞ hKΞ
    hLΞ hFΞ i hi
  have hA' := hA hD j₀ ρ₀ hρ₀ Vinf ρinf πinf hGK hirrGK Vf πf hπf hadm Ξ hΞ hKΞ hLΞ hFΞ i hi
  have : Nontrivial Vf := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule πf).mp hπf
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ D.rationalInvolution.FiniteAdelicPoints)
      πf.asModule
  have : Module.Finite ℚ A := D.finite_rat
  obtain ⟨U, hU⟩ := D.exists_compactOpenLevel_fixedVectors_ne_bot πf hadm.1
  let : Algebra K₀ ℂ := j₀.toAlgebra
  obtain ⟨M, _, _, _, T, ι, hι, hT⟩ := hA' U
  exact LevelHecke.numberFieldModelOfHeckeEmbedding U πf hadm.1 hπf hU T ι hι hT

/-- **Rationality of cohomological finite parts** of the Harris similitude group, for every
Harris chart and every rank. -/
theorem similitudeCohomologicalRationality :
    D.SimilitudeCohomologicalRationalityStatement C :=
  D.similitudeCohomologicalRationality_of_hecke C (D.similitudeCohomologicalHeckeRationality C)

end CentralSimpleUnitaryData

end Langlands.Shimura
