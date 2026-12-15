import Langlands.Covering.KazhdanPatterson.KPStarSignCommuting
import Langlands.Covering.KazhdanPatterson.KPSplitTorsionStarSign
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex

/-! # The quadratic star sign close to the identity -/

noncomputable section
namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands Filter LocalField LocalClassField UniqueFactorizationMonoid
open _root_.Polynomial _root_.Topology
open GeneralLinear (scalar determinant BlockShape)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}

/-- The irreducible factors contribute trivial signs for regular squares. -/
theorem kpStarSign_regular_square (g : GeneralLinear r F) (hr : IsRegularSemisimple (g ^ 2)) :
    kpStarSign (g ^ 2) = kpQuadraticEntrySign (-1) (kpRootSumDiscriminant (g ^ 2).val) := by
  classical
  let x := g ^ 2
  let χ := x.val.charpoly
  have h := regularMatrixCentralizerAlgebra F r x.val hr
  obtain ⟨z,hz⟩ := (h.2.2.2 g.val).mpr
    (((Commute.refl g).pow_right 2).map (Units.coeHom _))
  have he : z ^ 2 = AdjoinRoot.root χ := by
    apply h.2.2.1
    rw [map_pow, hz, charpolyRootEvaluation_root]
    rfl
  have hf : ((normalizedFactors χ).map (kpStarSignFactor r χ)).prod = 1 := by
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨hi, -, hd⟩ := (Polynomial.mem_normalizedFactors_iff
      (Matrix.charpoly_monic x.val).ne_zero).mp hP
    let E := AdjoinRoot P
    let : Fact (Irreducible P) := ⟨hi⟩
    let : FiniteDimensional F E := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let := LocalGalois.localNormedField F
    let := FiniteExtension.normedField F E
    let := FiniteExtension.normedAlgebra F E
    let := FiniteExtension.valuativeRel F E
    have := FiniteExtension.isLocalField F E
    have : NeZero (2 : E) :=
      ⟨fun h => two_ne_zero ((algebraMap F E).injective (by rw [map_ofNat, map_zero]; exact h))⟩
    let t := kpFactorProjection hd z
    have ht : t ^ 2 = AdjoinRoot.root P := by
      unfold t
      rw [← map_pow, he, kpFactorProjection_root]
    rw [kpStarSignFactor_eq_entrySign r χ P hi (AlgEquiv.refl : AdjoinRoot P ≃ₐ[F] E)]
    change kpQuadraticEntrySign (AdjoinRoot.root P) _ = 1
    unfold kpQuadraticEntrySign
    split
    · rename_i hne
      have ht' : t ≠ 0 := by
        intro h0
        exact hne.1 (by rw [← ht,h0]; simp)
      rw [show Units.mk0 _ hne.1 = (Units.mk0 t ht') ^ 2 from Units.ext ht.symm,
        hilbertSymbol_sq_left]
    · rfl
  let R := kpRootSumDiscriminant x.val
  change ((normalizedFactors χ).map (kpStarSignFactor r χ)).prod *
    (if h : R ≠ 0 then hilbertSymbol F (-1) (Units.mk0 R h) else 1) = kpQuadraticEntrySign (-1) R
  rw [hf, one_mul]
  by_cases hz : R = 0
  · simp [hz, kpQuadraticEntrySign]
  rw [dite_eq_left hz, kpQuadraticEntrySign, dite_eq_left ⟨neg_ne_zero.mpr one_ne_zero, hz⟩]
  rfl

private theorem at_one (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ) :
    let d := kpRootSumDiscriminant (1 : GeneralLinear r F).val
    d ≠ 0 ∧ kpQuadraticEntrySign (-1) d = 1 := by
  let a := Units.mk0 (2 : F) two_ne_zero
  let k := Fintype.card (KPIndexPair r)
  have h : kpRootSumDiscriminant (1 : GeneralLinear r F).val = (↑(a ^ k) : F) := by
    change kpRootSumDiscriminant (1 : Matrix (Fin r) (Fin r) F) = _
    rw [← Matrix.diagonal_one, kpRootSumDiscriminant_diagonal, Units.val_pow_eq_pow_val]
    simp [one_add_one_eq_two, k, a]
  have ha : hilbertSymbol F (-1) a = 1 := by
    apply (hilbertSymbol_eq_one_iff _ _).mpr
    exact ⟨1,1,by simp [a, one_add_one_eq_two]⟩
  rw [h]
  refine ⟨Units.ne_zero _, ?_⟩
  rw [kpQuadraticEntrySign, dite_eq_left ⟨neg_ne_zero.mpr one_ne_zero, Units.ne_zero _⟩]
  rw [show Units.mk0 (↑(a ^ k) : F) (Units.ne_zero _) = a ^ k from Units.ext rfl]
  change hilbertSymbol F (-1) (a ^ k) = 1
  rw [map_pow, ha, one_pow]

/-- The sign is one near the identity on the regular semisimple locus,
including at residue characteristic two. -/
def KPSmallStarSignStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ),
    ∀ᶠ g in 𝓝 (1 : GeneralLinear r F), IsRegularSemisimple g → kpStarSign g = 1

theorem kpSmallStarSign : KPSmallStarSignStatement := by
  intro F _ _ _ _ _ r
  obtain ⟨h0,h1⟩ := at_one F r
  have ht := ((continuous_kpRootSumDiscriminant r).comp Units.continuous_val).tendsto
    (1 : GeneralLinear r F)
  have hs : ∀ᶠ g in 𝓝 (1 : GeneralLinear r F), ∃ x : GeneralLinear r F, g = x ^ 2 := by
    rw [← show Filter.map (fun x : GeneralLinear r F => x ^ 2) (𝓝 1) = 𝓝 1 from
      localFieldPowerMapOpenAtOne_generalLinear 2 (by norm_num : (2 : ℕ) ≠ (0 : F)) r,
      eventually_map]
    exact Eventually.of_forall fun x => ⟨x,rfl⟩
  filter_upwards [hs, kpQuadraticEntrySign_eventually (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
    h0 tendsto_const_nhds ht] with g hg h hr
  obtain ⟨x,rfl⟩ := hg
  exact (kpStarSign_regular_square x hr).trans (h.trans h1)

#check KPSmallStarSignStatement
end Langlands.KazhdanPatterson
