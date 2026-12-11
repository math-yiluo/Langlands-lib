import Langlands.BaseChange.KappaCharacterCovariance
import Langlands.BaseChange.KappaNormalizedJacquetLocalCharacter
import Langlands.LocalField.LocalFieldData
import Langlands.Representation.Jacquet.SplitIwahoriContraction

/-! # The determinant-twisted Jacquet character on a contracting chamber

At a conjugate of a standard Levi element in the contracting chamber, the
Jacquet character relation includes the scalar for the conjugating matrix.
The determinant covariance gives vanishing on both sides outside the
determinant character kernel. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands _root_.Topology
open scoped NNReal

universe u v uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

section Conjugate

variable {n : ℕ} (B : BlockShape n) [LocallyCompactSpace (B.Levi F)]
  {ρ : Representation ℂ (GeneralLinear n F) V} {κ : Fˣ →* Circle}

/-- Comparison for a conjugate of a Levi element with arbitrarily small
Iwahori contractions, including points outside the determinant character kernel. -/
theorem kappaNormalizedJacquetLocalCharacter_of_conjugate
    (hκ : Continuous κ) (hρ : IsAdmissible ρ) {A : Module.End ℂ V}
    (hA : IsKappaIntertwiner κ ρ A) (δ : B.Levi F →* ℝ≥0ˣ)
    (hδ : IsOpen (δ.ker : Set (B.Levi F)))
    (hJ : IsAdmissible (B.normalizedJacquetOf δ ρ))
    {g P : GeneralLinear n F} {m : B.Levi F}
    (hm : P⁻¹ * g * P = B.leviEmbedding F m)
    (hbasis : ∀ U : Set (GeneralLinear n F), IsOpen U → (1 : GeneralLinear n F) ∈ U →
      ∃ K : OpenSubgroup (GeneralLinear n F), IsCompact (K : Set (GeneralLinear n F)) ∧
        (K : Set (GeneralLinear n F)) ⊆ U ∧
        Jacquet.IsIwahoriContraction K (B.unipotentSubgroup F) (B.leviSubgroup F)
          (B.oppositeUnipotentSubgroup F) (B.leviEmbedding F m))
    {c d : ℂ} (hc : HasTwistedCharacterValue ρ hρ A g c)
    (hd : HasTwistedCharacterValue (B.normalizedJacquetOf δ ρ) hJ
      (kappaNormalizedJacquetEnd B hA) m d) :
    c = ↑((kappaDeterminantCharacter κ n P)⁻¹) * (((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) * d) := by
  let χ := kappaDeterminantCharacter κ n
  have hc' : HasTwistedCharacterValue ρ hρ A (B.leviEmbedding F m) ((χ P : ℂ) * c) := by
    simpa only [inv_inv, hm, map_inv] using hc.kappaConj (χ := χ) (hA.2 P⁻¹)
  have heq : (χ P : ℂ) * c = ((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) * d := by
    by_cases hmem : B.leviEmbedding F m ∈ χ.ker
    · exact kappaNormalizedJacquetLocalCharacter B hκ hρ A hA δ hδ hJ m hmem hbasis hc' hd
    · have hcz := hc'.eq_zero_of_not_mem_ker (χ := χ) (hA.2 _) hmem
      let ξ := χ.comp (B.leviEmbedding F)
      have hdz := hd.eq_zero_of_not_mem_ker (χ := ξ)
        (kappaNormalizedJacquetEnd_covariance B hA δ m) hmem
      rw [hcz, hdz, mul_zero]
  change c = (↑((χ P)⁻¹) : ℂ) * _
  rw [← heq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end Conjugate

section Split

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape (n + 1))
  [LocallyCompactSpace (B.Levi F)]

/-- Comparison with the normalized Jacquet module on the actual product Levi.
A split diagonalization with increasing block valuations supplies the cofinal
Iwahori contractions. The local values may be taken at an ambient conjugate
and at its Levi representative. -/
def KappaJacquetSlopeCharacterStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {E : Type v} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape (n + 1))
    [LocallyCompactSpace (B.Levi F)] (ρ : Representation ℂ (GeneralLinear (n + 1) F) V)
    (κ : Fˣ →* Circle) (φ : F →+* E) : Prop :=
  IsClosedEmbedding φ →
  ∀ (_hκ : Continuous κ) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (hA : IsKappaIntertwiner κ ρ A),
    let δ := (LocalFieldData.ofInstances F).leviModulus B
    ∀ (hJ : IsAdmissible (B.normalizedJacquetOf δ ρ)) (g P : GeneralLinear (n + 1) F)
      (m : B.Levi F), P⁻¹ * g * P = B.leviEmbedding F m →
      ∀ (s : GeneralLinear (n + 1) E), s ∈ B.leviSubgroup E →
        ∀ (a : Fin (n + 1) → Eˣ),
          s⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F m) * s =
            Iwasawa.diagonalUnits a →
          (∀ i j, B.coordinateBlock i = B.coordinateBlock j →
            ValuativeRel.valuation E (a i : E) = ValuativeRel.valuation E (a j : E)) →
          (∀ i j, B.coordinateBlock i < B.coordinateBlock j →
            ValuativeRel.valuation E (a i : E) < ValuativeRel.valuation E (a j : E)) →
          ∀ {c d : ℂ}, HasTwistedCharacterValue ρ hρ A g c →
            HasTwistedCharacterValue (B.normalizedJacquetOf δ ρ) hJ
              (kappaNormalizedJacquetEnd B hA) m d →
            c = ↑((kappaDeterminantCharacter κ (n + 1) P)⁻¹) *
              (((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) * d)

theorem kappaJacquetSlopeCharacter {ρ : Representation ℂ (GeneralLinear (n + 1) F) V}
    {κ : Fˣ →* Circle} {φ : F →+* E} : KappaJacquetSlopeCharacterStatement B ρ κ φ := by
  intro hφ hκ hρ A hA δ hJ g P m hm s hs a ha hblock hlt c d hc hd
  have hδ : IsOpen (δ.ker : Set (B.Levi F)) :=
    (LocalFieldData.ofInstances F).isOpen_ker_leviModulus B
  refine kappaNormalizedJacquetLocalCharacter_of_conjugate B hκ hρ hA δ hδ hJ hm ?_ hc hd
  intro U hU h1
  exact Jacquet.exists_iwahoriContraction_of_conj_diagonal φ hφ B (B.leviEmbedding F m)
    hs a ha hblock hlt (hU.mem_nhds h1)

end Split

end Langlands.BaseChange
