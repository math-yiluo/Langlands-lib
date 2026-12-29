import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticWeights
import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticRecognition
import Langlands.Global.Arithmetic.CMHalfWeightCharacterProof

/-! # Globalizing odd real χ-data by a single CM Hecke character -/

noncomputable section
open Langlands.Global
open scoped Topology

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

section Pair

variable {L : Type} [Field L]

/-- Complete a choice of exponents at the representative embeddings by complementary
exponents at their conjugates. -/
def pairedInfinityType (p : NumberField.InfinitePlace L → ℤ) : InfinityType L :=
  open Classical in
  fun σ => if (NumberField.InfinitePlace.mk σ).embedding = σ then
    p (NumberField.InfinitePlace.mk σ) else 1 - p (NumberField.InfinitePlace.mk σ)

theorem pairedInfinityType_pure [NumberField.IsTotallyComplex L]
    (p : NumberField.InfinitePlace L → ℤ) :
    (pairedInfinityType p).IsPureOfWeight 1 := by
  classical
  intro σ
  have hn : NumberField.ComplexEmbedding.conjugate σ ≠ σ := fun h =>
    NumberField.IsTotallyComplex.complexEmbedding_not_isReal σ
      (NumberField.ComplexEmbedding.isReal_iff.mpr h)
  simp only [pairedInfinityType, NumberField.InfinitePlace.mk_conjugate_eq]
  rcases NumberField.InfinitePlace.embedding_mk_eq σ with h | h
  · rw [h, ite_eq_left rfl, ite_eq_right (Ne.symm hn)]
    omega
  · rw [h, ite_eq_right hn, ite_eq_left rfl]
    omega

end Pair

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] (m : I → ℤ)

/-- Exponents for the stored place representatives, corrected for orientation.
Unselected representatives get exponent one. -/
def quadraticExponents : InfinitePlace (Extension d) → ℤ :=
  open Classical in
  Function.extend (quadraticPlace r d)
    (fun i => if (quadraticPlace r d i).embedding = quadraticEmbedding r d i then
      m i else 1 - m i) (fun _ => 1)

theorem quadraticExponents_apply (i : I) :
    pairedInfinityType (quadraticExponents r d m) (quadraticEmbedding r d i) = m i := by
  classical
  have he : quadraticExponents r d m (quadraticPlace r d i) =
      if (quadraticPlace r d i).embedding = quadraticEmbedding r d i then m i else 1 - m i :=
    (quadraticPlace_injective r d).extend_apply _ _ i
  change (if (quadraticPlace r d i).embedding = quadraticEmbedding r d i then
    quadraticExponents r d m (quadraticPlace r d i) else
      1 - quadraticExponents r d m (quadraticPlace r d i)) = m i
  rw [he]
  split <;> omega

/-- The inverse restriction determined directly by the prescribed odd weights. -/
def oddTorus (i : I) : Torus (radicands r d i) →ₜ* ℂˣ where
  toMonoidHom := inverseRestriction (oddAngular (radicands r d i) (m i)).toMonoidHom
  continuous_toFun := ((oddAngular (radicands r d i) (m i)).continuous.comp
    (torus_val_continuous _)).inv

variable [NumberField.IsCMField (Extension d)]
  (P : Finset (FinitePlace (Extension d)))

/-- A conjugate-inverse global character, unramified at the indicated places, with
the prescribed odd components in the chosen real quadratic coordinates. -/
def QuadraticWeightRealization (ξ : HeckeCharacter (Extension d)) : Prop :=
  (∀ x, ξ (AdelicFunctoriality.ideleClassComplexConj x) = (ξ x)⁻¹) ∧
    (∀ w ∈ P, ξ.IsUnramifiedAt w) ∧
    ∀ i, quadraticReal r d ξ i = (oddAngular (radicands r d i) (m i)).toMonoidHom

theorem exists_quadraticWeightRealization
    (hP : Disjoint P (P.map (AdelicFunctoriality.finitePlaceEquiv
      (NumberField.IsCMField.complexConj (Extension d)).toRingEquiv).toEmbedding)) :
    ∃ ξ, QuadraticWeightRealization r d m P ξ := by
  let p := quadraticExponents r d m
  obtain ⟨ξ, hc, ht, hu⟩ := cmHalfWeightCharacter (Extension d)
    (pairedInfinityType p) (pairedInfinityType_pure p) P hP
  refine ⟨ξ, hc, hu, fun i => ?_⟩
  rw [quadraticReal_eq_oddAngular r d ξ _ (pairedInfinityType_pure p) ht]
  exact congrArg (fun n => (oddAngular (radicands r d i) n).toMonoidHom)
    (quadraticExponents_apply r d m i)

theorem exists_quadraticOddAngular :
    ∃ ξ, QuadraticWeightRealization r d m ∅ ξ :=
  exists_quadraticWeightRealization r d m ∅ (by simp)

variable {r d m P} {ξ : HeckeCharacter (Extension d)}

namespace QuadraticWeightRealization

theorem isChi (h : QuadraticWeightRealization r d m P ξ) (i : I) :
    IsChi (radicands r d i) (quadraticReal r d ξ i) := by
  rw [h.2.2 i]
  exact oddAngular_isChi _ _

theorem inverse_restriction (h : QuadraticWeightRealization r d m P ξ) :
    quadraticTorus r d ξ = oddTorus r d m := by
  funext i
  apply DFunLike.ext
  intro z
  change (quadraticReal r d ξ i z.val)⁻¹ = (oddAngular _ (m i) z.val)⁻¹
  rw [h.2.2 i]
  rfl

variable [Fintype I]

theorem square (h : QuadraticWeightRealization r d m P ξ) (x : (Extension d)ˣ) :
    quadraticComplement r d ξ x ^ 2 =
      ∏ i, oddTorus r d m i (atReal r (hilbertMap d x) i) := by
  rw [quadraticComplement_sq r d ξ h.isChi, h.inverse_restriction]

omit [Fintype I] in
theorem central (h : QuadraticWeightRealization r d m P ξ) (i : I) :
    oddTorus r d m i (torusMinusOne _) = -1 := by
  rw [← h.inverse_restriction]
  exact quadraticTorus_minusOne r d ξ h.isChi i

theorem comparison_iff [Nonempty I] (h : QuadraticWeightRealization r d m P ξ)
    {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
    (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w))
    (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ) :
    QuadraticSampleComparison r d ξ W θ ↔ θ = oddTorus r d m := by
  rw [← h.inverse_restriction]
  constructor
  · exact fun ht => ((quadraticSampleComparison_iff r d ξ w hW θ).mp ht).2
  · rintro rfl v x hx
    rw [quadraticComplement_sq r d ξ h.isChi, hx]

end QuadraticWeightRealization

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
