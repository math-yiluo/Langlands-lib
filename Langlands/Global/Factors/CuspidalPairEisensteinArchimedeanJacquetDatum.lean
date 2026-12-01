import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetStatement
import Langlands.Global.AdelicBlockScalarSections

/-! # Compact Levi averaging for the archimedean Jacquet integral

The compact Levi average builds covariant scalar data from a function on the compact variable
and a function on the Levi. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Classical Matrix.Norms.Operator ContDiff

namespace Langlands.Global

open MeasureTheory NumberField
open Automorphic (CuspidalOperatorRealization)
open RankinSelbergGlobal (IsStandardAdditiveCharacter)
open RankinSelbergGlobal.ArchimedeanWhittakerEvaluation (coefficient)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open AdelicBlockParabolic AdelicBlockDeterminantCharacter PrimitiveAdelicHeight

namespace CuspidalPairEisenstein.ArchimedeanJacquet

variable (F : Type u) [Field F] [NumberField F] (r t : ℕ)

/-- The compact subgroup `K_(M,∞) = K_∞^(r+1) × K_∞^(t+1)` of the archimedean Levi
`GL_(r+1)(F_∞) × GL_(t+1)(F_∞)`: both blocks in the standard orthogonal/unitary compact
subgroup. -/
def compactLevi : Subgroup (InfiniteLevi F (blockShape r t)) where
  carrier := {κ | ∀ i, κ i ∈ standardInfiniteCompact F ((blockShape r t).size i)}
  one_mem' := fun _ => (standardInfiniteCompact F _).one_mem
  mul_mem' := fun ha hb i => (standardInfiniteCompact F _).mul_mem (ha i) (hb i)
  inv_mem' := fun ha i => (standardInfiniteCompact F _).inv_mem (ha i)

omit [NumberField F] in
theorem isCompact_compactLevi :
    IsCompact (compactLevi F r t : Set (InfiniteLevi F (blockShape r t))) := by
  have h : (compactLevi F r t : Set (InfiniteLevi F (blockShape r t))) =
      Set.pi Set.univ fun i => (standardInfiniteCompact F ((blockShape r t).size i) : Set _) := by
    ext κ
    simp [compactLevi]
  rw [h]
  exact isCompact_univ_pi fun i => isCompact_standardInfiniteCompact F _

instance compactSpace_compactLevi : CompactSpace (compactLevi F r t) :=
  isCompact_iff_compactSpace.mp (isCompact_compactLevi F r t)

/-- The Haar probability measure on `K_(M,∞)`, for its Borel σ-algebra (which is not made an
instance). -/
def compactLeviHaar : @Measure (compactLevi F r t) (borel (compactLevi F r t)) :=
  letI : MeasurableSpace (compactLevi F r t) := borel _
  haveI : BorelSpace (compactLevi F r t) := ⟨rfl⟩
  Measure.haarMeasure ⊤

variable {F r t}

/-- The block-diagonal embedding of the archimedean Levi compact subgroup. -/
def compactLeviEmbedding : compactLevi F r t →* InfiniteAdelicGL F (r + t + 2) :=
  ((blockShape r t).leviEmbedding (InfiniteAdeleRing F)).comp (compactLevi F r t).subtype

/-- The compact datum `Φ_(a,w)(k)(m) = ∫_(K_(M,∞)) a(κ k_∞) w(m κ⁻¹) dκ` on the standard
maximal compact subgroup, for a function `a` on the archimedean matrices and a function `w`
on the adelic Levi. -/
def compactDatum (a : InfiniteAdelicGL F (r + t + 2) → ℂ) (w : FullLevi F (blockShape r t) → ℂ)
    (k : standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) : ℂ :=
  letI : MeasurableSpace (compactLevi F r t) := borel _
  ∫ κ, a (compactLeviEmbedding κ * AdelicGL.infinite F (r + t + 2) k.val) *
    w (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) ∂(compactLeviHaar F r t)

/-- A finite compact datum belongs to a finite-dimensional space of smooth functions on the
archimedean group that is stable under right translation by the standard maximal compact. -/
def IsFiniteCompactDatum (a : InfiniteAdelicGL F (r + t + 2) → ℂ) : Prop :=
  ∃ V : Submodule ℂ (InfiniteAdelicGL F (r + t + 2) → ℂ), FiniteDimensional ℂ V ∧ a ∈ V ∧
    (∀ b ∈ V, b ∈ ArchimedeanGL.smoothFunctions F (r + t + 2)) ∧
    (∀ b ∈ V, ∀ k : standardInfiniteCompact F (r + t + 2), (fun g => b (g * k.val)) ∈ V)

omit [NumberField F] in
theorem continuous_compactLeviEmbedding :
    Continuous (compactLeviEmbedding : compactLevi F r t → InfiniteAdelicGL F (r + t + 2)) :=
  ((blockShape r t).leviEmbeddingContinuous (InfiniteAdeleRing F)).continuous.comp
    continuous_subtype_val

theorem IsFiniteCompactDatum.continuous {a : InfiniteAdelicGL F (r + t + 2) → ℂ}
    (ha : IsFiniteCompactDatum a) : Continuous a := by
  obtain ⟨V, -, haV, hsmooth, -⟩ := ha
  exact ArchimedeanGL.continuous F _ ⟨a, hsmooth a haV⟩

end CuspidalPairEisenstein.ArchimedeanJacquet
end Langlands.Global
