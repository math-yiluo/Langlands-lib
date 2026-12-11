import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Normalized split exponents on ordinary parabolic coinvariants -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.GKModule

universe u v w x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R) (P : ParabolicPair R)

local notation "Q" => X.Space ⧸ X.nilradicalPower P 1

/-- The relations making the split action scalar with normalized exponent `ν`. -/
def splitCharacterRelations (ν : P.ComplexDual) : Submodule ℂ Q :=
  ⨆ H : P.splitPart, LinearMap.range
    (X.nilradicalQuotientSplit P H - (ν H + (P.rho H : ℂ)) • LinearMap.id)

/-- The ordinary coinvariant quotient on which the split action is prescribed by `ν`. -/
abbrev splitCharacterQuotient (ν : P.ComplexDual) : Type w :=
  Q ⧸ X.splitCharacterRelations P ν

theorem splitCharacterRelations_le_ker_iff (ν : P.ComplexDual)
    {W : Type x} [AddCommGroup W] [Module ℂ W] (f : Q →ₗ[ℂ] W) :
    X.splitCharacterRelations P ν ≤ LinearMap.ker f ↔
      ∀ H q, f (X.nilradicalQuotientSplit P H q) = (ν H + (P.rho H : ℂ)) • f q := by
  simp only [splitCharacterRelations, iSup_le_iff, LinearMap.range_le_iff_comap,
    Submodule.eq_top_iff', Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, sub_eq_zero]

/-- Normalized exponents that occur on nonzero scalar quotients of ordinary coinvariants. -/
def splitCoinvariantExponents : Set P.ComplexDual :=
  {ν | X.splitCharacterRelations P ν ≠ ⊤}

theorem mem_splitCoinvariantExponents_of_map (ν : P.ComplexDual)
    {W : Type x} [AddCommGroup W] [Module ℂ W] {f : Q →ₗ[ℂ] W}
    (hf : f ≠ 0)
    (hWeight : ∀ H q, f (X.nilradicalQuotientSplit P H q) =
      (ν H + (P.rho H : ℂ)) • f q) :
    ν ∈ X.splitCoinvariantExponents P := by
  have hLe := (X.splitCharacterRelations_le_ker_iff P ν f).mpr hWeight
  intro hTop
  rw [hTop, top_le_iff, LinearMap.ker_eq_top] at hLe
  exact hf hLe

theorem splitCharacterQuotient_scalar (ν : P.ComplexDual) :
    ∀ H q, (X.splitCharacterRelations P ν).mkQ (X.nilradicalQuotientSplit P H q) =
      (ν H + (P.rho H : ℂ)) • (X.splitCharacterRelations P ν).mkQ q :=
  (X.splitCharacterRelations_le_ker_iff P ν _).mp (by simp)

/-- Finiteness of the normalized split spectrum and its nonemptiness at a minimal pair. -/
def SplitCoinvariantSpectrumStatement : Prop :=
  FiniteDimensional ℂ Q →
    (X.splitCoinvariantExponents P).Finite ∧
      (P.IsMinimal → X.nilradicalPower P 1 ≠ ⊤ → (X.splitCoinvariantExponents P).Nonempty)

theorem splitCoinvariantSpectrum : X.SplitCoinvariantSpectrumStatement P := by
  intro hFin
  classical
  let b := Module.finBasis ℝ P.splitPart
  let values (ν : P.ComplexDual) (i : Fin (Module.finrank ℝ P.splitPart)) :=
    ν (b i) + (P.rho (b i) : ℂ)
  have hInj : Function.Injective values := by
    intro ν μ h
    change (show P.splitPart →ₗ[ℝ] ℂ from ν) = (show P.splitPart →ₗ[ℝ] ℂ from μ)
    exact b.ext fun i => add_right_cancel (congrFun h i)
  let T (i : Fin (Module.finrank ℝ P.splitPart)) : Module.End ℂ (Module.Dual ℂ Q) :=
    (X.nilradicalQuotientSplit P (b i)).dualMap
  have hFinite : {a : Fin (Module.finrank ℝ P.splitPart) → ℂ |
      ∀ i, (T i).HasEigenvalue (a i)}.Finite :=
    Set.Finite.pi' fun i => (T i).finite_hasEigenvalue
  constructor
  · refine (hFinite.preimage hInj.injOn).subset ?_
    intro ν hν i
    have hProper : X.splitCharacterRelations P ν ≠ ⊤ := hν
    obtain ⟨f, hf, hKer⟩ :=
      (X.splitCharacterRelations P ν).exists_dual_map_eq_bot_of_lt_top hProper.lt_top
        inferInstance
    have hLe : X.splitCharacterRelations P ν ≤ LinearMap.ker f := by
      rw [← Submodule.comap_bot, ← Submodule.map_le_iff_le_comap, hKer]
    have hWeight := (X.splitCharacterRelations_le_ker_iff P ν f).mp hLe
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨?_, hf⟩)
    exact Module.End.mem_eigenspace_iff.mpr (LinearMap.ext (hWeight (b i)))
  · intro hMin hN
    obtain ⟨U, μ, hU, _, _, hμ⟩ := X.exists_maximal_nilradicalQuotient P hMin hN
    let ν : P.ComplexDual := (show P.ComplexDual from μ) - ParabolicPair.ComplexDual.ofReal P P.rho
    have hν (H : P.splitPart) : ν H + (P.rho H : ℂ) = μ H := by
      change μ H - (P.rho H : ℂ) + (P.rho H : ℂ) = μ H
      exact sub_add_cancel _ _
    have hLe : X.splitCharacterRelations P ν ≤ U := by
      refine iSup_le fun H => (LinearMap.range_le_iff_comap.mpr ?_)
      apply Submodule.eq_top_iff'.mpr
      intro q
      rw [Submodule.mem_comap, hν, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      exact hμ H q
    exact ⟨ν, fun hTop => hU (top_le_iff.mp (hTop ▸ hLe))⟩

end Langlands.RealReductive.GKModule
