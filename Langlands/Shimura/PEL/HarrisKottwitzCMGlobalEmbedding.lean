import Langlands.Shimura.PEL.HarrisKottwitzCMUnramifiedEmbedding
import Langlands.Shimura.PEL.HarrisKottwitzCMRealEmbedding
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingProof

/-! # The rational regular similitude of a CM Frobenius field -/

noncomputable section
open NumberField Polynomial Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.CentralSimple Langlands.GroupScheme.SU3Root
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (T : CMFrobeniusField K n) (D : CentralSimpleUnitaryData E K A n)
  {p : ℕ} [Fact p.Prime] {Φ : (E →+* ℝ) → (K →+* ℂ)}

/-- A rational embedding of the Frobenius field preserving conjugation. -/
structure CMGlobalEmbedding where
  hom : T.carrier →ₐ[K] A
  involution : ∀ s, hom (IsCMField.complexConj T.carrier s) = D.involution (hom s)

namespace CMFrobeniusField

/-- The away embeddings suffice in the presence of the signature and unramified charts. -/
def globalEmbedding (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hΦ : IsCMSection E K Φ) (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (away : letI := T.realAlgebra E
            letI := T.realTower E
            ∀ (u : PrimeToFinitePlace p) (w : FinitePlacesAbove E u.1),
              CMPlaceEmbedding E K T.carrier A (FiniteCompletion E w.1)
                (frobeniusInvolution E K T.carrier) D.involution) : CMGlobalEmbedding T D := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  letI := T.realAlgebra E
  letI := T.realTower E
  let σ := frobeniusInvolution E K T.carrier
  have hcm : cmConjugation E K = conjugation E K :=
    conjugation_unique E K _ (cmConjugation_ne_one E K)
  have hτ (x : K) : D.involution (algebraMap K A x) = algebraMap K A (conjugation E K x) := by
    rw [D.onCenter, hcm]
  have hc (x : K) : σ (algebraMap K T.carrier x) =
      algebraMap K T.carrier (conjugation E K x) := by
    rw [← hcm]
    exact frobeniusConj_center E x
  have hdim : Module.finrank K A = Module.finrank K T.carrier ^ 2 := by rw [T.degree, D.dimension]
  have localEmb (v : Global.Place E) :
      Nonempty (CMPlaceEmbedding E K T.carrier A (Global.placeCompletion E v) σ D.involution) := by
    rcases v with w | w
    · exact ⟨T.infiniteEmbedding C hΦ w⟩
    · let r := Langlands.ClassFieldTheory.Global.placeBelow ℚ w
      have hw : w.asIdeal.LiesOver r.asIdeal := Langlands.ClassFieldTheory.Global.liesOver_placeBelow ℚ w
      by_cases hp : (p : 𝓞 ℚ) ∈ r.asIdeal
      · have hv : w.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := eq_rationalPrimePlace p hp ▸ hw
        exact ⟨T.unramifiedEmbedding c (Nat.zero_lt_of_lt D.rank_gt_one) ⟨w, hv⟩⟩
      · exact ⟨away ⟨r, hp⟩ ⟨w, hw⟩⟩
  have H := numberFieldUnitaryEmbedding E K A T.carrier (embeddingInvolution D.involution)
    (embeddingInvolution σ) hτ hc hdim (fun v => by
      obtain ⟨f⟩ := localEmb v
      exact ⟨f.hom, f.injective, f.center, f.involution⟩)
  exact ⟨H.choose, H.choose_spec⟩

end CMFrobeniusField

namespace CMGlobalEmbedding
variable {T D} (i : CMGlobalEmbedding T D)
local notation "σ" => D.toSecondKindInvolution.rationalInvolution
local notation "π₀" => T.generator.gen

/-- The rational similitude obtained by applying the embedding to the Weil generator. -/
def point : (σ).similitudes := by
  let u := Units.map i.hom.toMonoidHom (Units.mk0 π₀ T.generator.gen_ne_zero)
  refine ⟨(u, T.generator.multiplier), ((σ).mem_similitudes_iff _).mpr ?_⟩
  change i.hom π₀ * D.involution (i.hom π₀) = algebraMap ℚ A (T.generator.multiplier : ℚ)
  rw [← i.involution, ← map_mul, T.generator.gen_mul_complexConj]
  exact i.hom.toRingHom.toRatAlgHom.commutes _

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem multiplier : (σ).multiplier i.point = T.generator.multiplier := rfl

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem underlying : ((σ).underlyingUnit i.point : A) = i.hom π₀ := rfl

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- The field degree exhausts the reduced degree of the algebra. -/
theorem polynomial :
    letI := D.finite
    letI := D.central
    letI := D.simple
    reducedCharpoly K A ((σ).underlyingUnit i.point : A) = minpoly K π₀ := by
  let := D.finite
  let := D.central
  let := D.simple
  rw [i.underlying, ← minpoly.algHom_eq i.hom i.hom.injective]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (reducedCharpoly_monic _ _ _) (minpoly.dvd K _ (aeval_reducedCharpoly _)) ?_
  rw [reducedCharpoly_natDegree, reducedDegree, D.dimension, pow_two, Nat.sqrt_eq,
    minpoly.algHom_eq i.hom i.hom.injective, natDegree_minpoly_of_adjoin_eq_top T.generator.adjoin,
    T.degree]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem regular : IsRegularRational D i.point := by
  let := D.finite
  let := D.central
  let := D.simple
  change (reducedCharpoly K A ((σ).underlyingUnit i.point : A)).Separable
  rw [i.polynomial]
  exact Algebra.IsSeparable.isSeparable K _

end CMGlobalEmbedding
end Langlands.Shimura.PEL.KottwitzPointCount
