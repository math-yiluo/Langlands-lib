import Langlands.Global.AdelicRelativeConeIntegralRecombination

/-! # The proper-face increment of the regularized pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace ArthurRelative ArthurTruncation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "T" => fam.T
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Vg" => fam.coroots.realCorootSpan
local notation "C[" I "]" => fam.relativeSimpleRoots I

private theorem regularized_reindex {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : τ ≃ σ) (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    negativeOrthantRegularizedIntegral (z ∘ e) (MvPolynomial.rename e.symm p) =
      negativeOrthantRegularizedIntegral z p := by
  unfold negativeOrthantRegularizedIntegral
  rw [MvPolynomial.support_rename_of_injective e.symm.injective,
    Finset.sum_image (fun _ _ _ _ h => Finsupp.mapDomain_injective e.symm.injective h)]
  apply Finset.sum_congr rfl
  intro k _
  rw [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
  congr 1
  apply Fintype.prod_equiv e
  intro j
  rw [← e.symm_apply_apply j, Finsupp.mapDomain_apply_of_injective e.symm.injective]
  simp

private theorem polynomialShift_reindex {σ τ : Type*} (e : τ ≃ σ) (t : σ → ℝ)
    (p : MvPolynomial σ ℂ) :
    polynomialShift (t ∘ e) (MvPolynomial.rename e.symm p) =
      MvPolynomial.rename e.symm (polynomialShift t p) := by
  unfold polynomialShift
  change (((MvPolynomial.aeval _) : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ).comp
      (MvPolynomial.rename e.symm)) p =
    ((MvPolynomial.rename e.symm).comp (MvPolynomial.aeval _)) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp

variable {fam} in
/-- The contribution of a starting expansion on `I` to the face indexed by `Q`.
The base measure is product Lebesgue measure in the complementary coroot coordinates. -/
def UnitaryPairingExpansion.relativeFaceIntegral {I Q : Idx}
    (data : fam.UnitaryPairingExpansion I) (hIQ : I ≤ Q) (Tp S : V T) : ℂ :=
  let e := (Fintype.equivFin (C[I] : Type)).symm
  ∑ lam ∈ data.exponents,
    regularizedAffineFaceIntegral (volume.restrict (fam.relativeConeFaceStrictBase I e hIQ Tp S))
      (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q))
      (fam.relativeConeFacePlacement I e hIQ Tp)
      (MvPolynomial.rename e.symm (data.coefficient lam)) (fam.corootValue I lam ∘ e)

private theorem regularizedConeIntegral_eq_finsum_relativeFaces {I : Idx}
    (data : fam.UnitaryPairingExpansion I) (Tp S : V T)
    (hT : Tp ∈ Vg) (hS : S ∈ Vg) (hdom : ∀ α ∈ Δ, 0 ≤ eval T α S)
    (hreg : data.IsRegular) :
    data.regularizedConeIntegral (Tp + S) =
      ∑ᶠ Q : {Q : Idx // I ≤ Q}, data.relativeFaceIntegral Q.property Tp S := by
  let : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype {Q : Idx // I ≤ Q} := Fintype.ofFinite _
  let e := (Fintype.equivFin (C[I] : Type)).symm
  let q := (Fintype.equivFin {Q : Idx // I ≤ Q}).symm
  unfold UnitaryPairingExpansion.regularizedConeIntegral UnitaryPairingExpansion.relativeFaceIntegral
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro lam hlam
  have h := fam.relativeConeIntegralRecombination I e q Tp S hT hS hdom
    (MvPolynomial.rename e.symm (data.coefficient lam)) (fam.corootValue I lam ∘ e)
    (fun j => hreg lam hlam (e j))
  dsimp only at h
  have hsum :
      (∑ j, (fam.corootValue I lam ∘ e) j * (fam.weightCoordinate I (Tp + S) (e j) : ℂ)) =
      ∑ a : C[I], (fam.weightCoordinate I (Tp + S) a : ℂ) * fam.corootValue I lam a :=
    Fintype.sum_equiv e _ _ (fun j => mul_comm _ _)
  rw [show (fun j => fam.weightCoordinate I (Tp + S) (e j)) =
    fam.weightCoordinate I (Tp + S) ∘ e from rfl, hsum,
    polynomialShift_reindex, regularized_reindex] at h
  rw [h]
  exact Fintype.sum_equiv q _ _ (fun _ => rfl)

omit [NumberField F] in
private theorem relativeFaceIntegral_top {I : Idx} (data : fam.UnitaryPairingExpansion I)
    (hIQ : I ≤ fam.top) (Tp S : V T) :
    data.relativeFaceIntegral hIQ Tp S = data.relativeFaceIntegral hIQ Tp 0 := by
  have hbase (e : Fin (Fintype.card (C[I] : Type)) ≃ C[I]) :
      fam.relativeConeFaceStrictBase I e hIQ Tp S = fam.relativeConeFaceStrictBase I e hIQ Tp 0 := by
    have he : Δ \ fam.top.val = ∅ := Set.sdiff_self
    unfold relativeConeFaceStrictBase characteristicSplitShell
    simp [he]
  simp only [UnitaryPairingExpansion.relativeFaceIntegral, hbase]

omit [NumberField F] in
private theorem fullWeight_pos_of_simple_nonneg {X : V T} {α : characterLattice T}
    (hα : α ∈ Δ) (hx : ∀ β ∈ Δ, 0 ≤ eval T β X) (hpos : 0 < eval T α X) :
    0 < weight fam.connectedReductive fam.maximalSplit fam.ν fam.coroots Δ α X := by
  let := finite_indivisibleRoots fam.connectedReductive fam.maximalSplit
  let α' : RelativeRoot.indivisibleRoots fam.i := ⟨α,
    simpleRelativeRoots_subset_indivisibleRoots fam.connectedReductive fam.maximalSplit fam.ν hα⟩
  let b := base fam.connectedReductive fam.maximalSplit fam.generic fam.coroots
  let P := rootPairing fam.connectedReductive fam.maximalSplit fam.coroots
  let Y := toCorootSpan fam.connectedReductive fam.maximalSplit fam.coroots X
  have heval (β : RelativeRoot.indivisibleRoots fam.i) : P.root' β Y = eval T β.val X := by
    have h := eval_sub_toCorootSpan fam.connectedReductive fam.maximalSplit fam.coroots β.2.1 X
    rw [map_sub, sub_eq_zero] at h
    change pair T ((P.root β : relativeRootSpanReal fam.i) : Vstar T) (Y : V T) = _
    rw [rootPairing_root, ← eval_eq_pair, h]
  rw [show α = α'.val from rfl, weight_coe]
  exact ArthurCombinatorics.weightCoordinate_pos b
    (standardIndex_subset_support fam.connectedReductive fam.maximalSplit fam.coroots fam.generic Δ)
    ((mem_standardIndex fam.connectedReductive fam.maximalSplit fam.ν).mpr ⟨hα, hα⟩)
    (fun β hβ => (heval β).symm ▸ hx β.val ((mem_standardIndex _ _ _).mp hβ).1)
    ((heval α').symm ▸ hpos)

omit [NumberField F] in
private theorem properCharacteristicSplitShell_zero {Q : Idx} (hQ : Q ≠ fam.top) (Tp : V T) :
    characteristicSplitShell fam.connectedReductive fam.maximalSplit fam.coroots Q Tp 0 = ∅ := by
  have hout : ∃ α ∈ Δ, α ∉ Q.val := by
    by_contra! h
    exact hQ (Subtype.ext (Subset.antisymm Q.property h))
  obtain ⟨α, hα, hαQ⟩ := hout
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Y hY
  let π := levelProjection fam.connectedReductive fam.maximalSplit fam.ν fam.coroots Q.val
  have hroot (β : characterLattice T) (hβ : β ∈ Δ) : 0 ≤ eval T β (Y - π Tp) := by
    by_cases hβQ : β ∈ Q.val
    · have hπ := levelProjection_mem_rootAnnihilator fam.connectedReductive fam.maximalSplit
        fam.coroots fam.generic Q.property Tp
      rw [map_sub, (mem_rootAnnihilator _ _).mp hY.1.2.1 β hβQ,
        (mem_rootAnnihilator _ _).mp hπ β hβQ, sub_zero]
    · exact (hY.1.2.2 β ⟨hβ, hβQ⟩).le
  have hle := hY.2 α ⟨hα, hαQ⟩
  rw [add_zero] at hle
  exact (not_lt_of_ge hle) (fam.fullWeight_pos_of_simple_nonneg hα hroot (hY.1.2.2 α ⟨hα, hαQ⟩))

omit [NumberField F] in
private theorem relativeFaceIntegral_zero_of_ne_top {I Q : Idx}
    (data : fam.UnitaryPairingExpansion I) (hIQ : I ≤ Q) (hQ : Q ≠ fam.top) (Tp : V T) :
    data.relativeFaceIntegral hIQ Tp 0 = 0 := by
  simp [UnitaryPairingExpansion.relativeFaceIntegral, relativeConeFaceStrictBase,
    fam.properCharacteristicSplitShell_zero hQ, regularizedAffineFaceIntegral]

/-- The increment in the full regularized pairing is the sum of its proper outer faces.
Each face retains the Haar factor of the starting parabolic before the sum over nested
parabolics is interchanged. -/
def RegularizedPairingIncrementStatement : Prop :=
  have := ‹NumberField F›;
  ∀ (vol : Idx → ℝ) (data : ∀ I : Idx, fam.UnitaryPairingExpansion I) (Tp S : V T),
    Tp ∈ Vg → S ∈ Vg → (∀ α ∈ Δ, 0 ≤ eval T α S) →
    (∀ I, (data I).IsRegular) →
    fam.regularizedPairing vol data (Tp + S) - fam.regularizedPairing vol data Tp =
      ∑ᶠ Q : {Q : Idx // Q ≠ fam.top}, ∑ᶠ I : {I : Idx // I ≤ Q.val},
        (vol I.val : ℂ) * (data I.val).relativeFaceIntegral I.property Tp S

set_option maxHeartbeats 2600000 in
theorem regularizedPairingIncrement : fam.RegularizedPairingIncrementStatement := by
  intro vol data Tp S hT hS hdom hreg
  let : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  let face (I Q : Idx) (hIQ : I ≤ Q) (Y : V T) :=
    (vol I : ℂ) * (data I).relativeFaceIntegral hIQ Tp Y
  let outer (Q : Idx) (Y : V T) := ∑ᶠ I : {I : Idx // I ≤ Q}, face I.val Q I.property Y
  let swap : (Σ I : Idx, {Q : Idx // I ≤ Q}) ≃ (Σ Q : Idx, {I : Idx // I ≤ Q}) :=
    ⟨fun a => ⟨a.2.val, a.1, a.2.property⟩, fun a => ⟨a.2.val, a.1, a.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hsum (Y : V T) (hY : Y ∈ Vg) (hy : ∀ α ∈ Δ, 0 ≤ eval T α Y) :
      fam.regularizedPairing vol data (Tp + Y) = ∑ Q, outer Q Y := by
    unfold regularizedPairing outer
    simp only [finsum_eq_sum_of_fintype, fam.regularizedConeIntegral_eq_finsum_relativeFaces
      _ Tp Y hT hY hy (hreg _), Finset.mul_sum, ← Fintype.sum_sigma']
    exact Fintype.sum_equiv swap _ _ (fun _ => rfl)
  have htop : outer fam.top S = outer fam.top 0 := by
    unfold outer face
    simp only [fam.relativeFaceIntegral_top]
  have hzero (Q : Idx) (hQ : Q ≠ fam.top) : outer Q 0 = 0 := by
    unfold outer face
    simp only [fam.relativeFaceIntegral_zero_of_ne_top _ _ hQ Tp, mul_zero, finsum_zero]
  have hsum₀ := hsum 0 (Submodule.zero_mem _) (by simp)
  rw [add_zero, Finset.sum_eq_single fam.top (fun Q _ hQ => hzero Q hQ) (by simp)] at hsum₀
  rw [hsum S hS hdom, hsum₀, ← htop]
  change (∑ Q, outer Q S) - outer fam.top S = ∑ᶠ Q : {Q : Idx // Q ≠ fam.top}, outer Q.val S
  rw [finsum_eq_sum_of_fintype, ← Finset.subtype_univ (fun Q : Idx => Q ≠ fam.top),
    Finset.sum_subtype_eq_sum_filter (fun Q : Idx => outer Q S)]
  have he : Finset.univ.filter (fun Q : Idx => Q ≠ fam.top) = Finset.univ.erase fam.top := by
    ext Q
    simp
  rw [he, ← Finset.sum_erase_add _ _ (Finset.mem_univ fam.top), add_sub_cancel_right]

end Langlands.Global.StandardParabolicFamily
