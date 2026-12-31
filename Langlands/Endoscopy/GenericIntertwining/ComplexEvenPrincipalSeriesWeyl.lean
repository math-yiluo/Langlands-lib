import Langlands.Endoscopy.GenericIntertwining.ComplexSpecialConnected
import Langlands.Endoscopy.GenericIntertwining.ComplexDiagonalInduction
import Langlands.Endoscopy.GenericIntertwining.ComplexInductionCharacterComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAngularPositions
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

/-! # Weyl equivalence of principal series for complex even special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.RealReductive _root_.MeasureTheory
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open ArchimedeanClassical.RelativeGrading (exponent_eq_iff radialUnit_value)
open scoped _root_.Matrix

private theorem weyl_plane : EvenPrincipalSeriesWeylStatement 0 := by
  intro d d' _ h
  obtain ⟨σ, ε, he, heq⟩ := h
  let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hε : ∀ i, ε i = false := by
    intro i
    cases hi : ε i with
    | false => rfl
    | true =>
      have h : ∀ j, ε j = true := fun j => (congrArg ε (Subsingleton.elim j i)).trans hi
      simp [h] at he
  have hc : dataCharacter d' = dataCharacter d := by
    funext i
    apply ContinuousMonoidHom.ext
    intro z
    simpa [hε, Subsingleton.elim (σ i) i] using heq i z
  have hs (i) : (d' i).exponent = (d i).exponent := by
    apply (exponent_eq_iff _ _).mpr
    intro t
    rw [show (d' i).character = (d i).character from congrFun hc i, radialUnit_value]
  have hν : evenExponent 0 d' = evenExponent 0 d := by
    unfold evenExponent
    simp_rw [hs]
  let δ (χ : TorusCharacter 1) := HilbertRepresentation.ofCharacter (evenInducing 0 χ)
    (continuous_evenInducing 0 χ)
  change IsUnitaryEquivalent ((evenBorel 0).pair.normalizedInduction (δ (dataCharacter d))
    (evenExponent 0 d)) ((evenBorel 0).pair.normalizedInduction (δ (dataCharacter d'))
      (evenExponent 0 d'))
  rw [hν, hc]
  exact IsUnitaryEquivalent.refl _

variable (m : ℕ)

private theorem gram_symm : (evenGram m true ℂ).val.IsSymm := by
  rw [evenGram_eq]
  ext x y
  change (if x = y.rev then (1 : ℂ) else 0) = (if y = x.rev then 1 else 0)
  simp only [show x = y.rev ↔ y = x.rev by constructor <;> rintro rfl <;> simp]

private theorem special_range : (specialComplex m).toUnits.range =
    (specialComplex m).hull ⊓ GeneralLinear.determinant.ker :=
  Subgroup.range_subtype (evenSO m true ℂ)

private abbrev evenConnected := detOneGroup (specialComplex m) (special_range m)
private abbrev evenPair := detOnePair (specialComplex m) (special_range m) (evenBorel m).pair

private theorem evenConnected_realPoints : (evenConnected m).IsConnectedRealPoints :=
  detOneGroup_connected _ (special_range m) (evenGram m true ℂ) (gram_symm m) rfl

private theorem flip_mem (ε : Fin (m + 1) → Bool)
    (he : Even (Finset.univ.filter fun i => ε i = true).card) :
    monomial (signedPerm .sp 1 ε) (1 : Index .sp (m + 1) → ℂˣ) ∈ evenSO m true ℂ := by
  apply mem_evenSO_of
  · exact monomial_transpose_mul_mul _ _ (fun _ => (1 : ℂ))
      (signedPerm_rev .sp 1 ε) fun _ => by simp
  · rw [SelfDualBlocks.det_monomial, sign_signedPerm_sp, he.neg_one_pow]
    simp

private theorem split_center_reverse (hm : m ≠ 0) (X : (specialComplex m).lieAlgebra)
    (hx : X ∈ (specialComplex m).lieSplitComponent) (hd : (X : evenMat m ℂ).IsDiag)
    (i : Fin (m + 1)) :
    (X : evenMat m ℂ) (row .sp i) (row .sp i) =
      (X : evenMat m ℂ) (row .sp i).rev (row .sp i).rev := by
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  let ε : Fin (m + 1) → Bool := fun k => decide (k = i ∨ k = j)
  have he : Even (Finset.univ.filter fun k => ε k = true).card := by
    have heq : (Finset.univ.filter fun k => ε k = true) = {i,j} := by
      ext k
      simp [ε]
    rw [heq, Finset.card_pair hj.symm]
    exact even_two
  let g : evenSO m true ℂ := ⟨_, flip_mem m ε he⟩
  let R := specialComplex m
  let : ConnectedSpace (evenSO m true ℂ) := connectedSpace_special _ (gram_symm m)
  have hc := ((R.adjoint_eq_self_iff_commute g X).mp
    (R.adjoint_eq_self_of_mem_lieSplitComponent R.isInnerType_of_connectedSpace g hx)).eq
  let p := signedPerm .sp 1 ε
  let M : evenMat m ℂ := (monomial p (1 : Index .sp (m + 1) → ℂˣ)).val
  change M * (X : evenMat m ℂ) = (X : evenMat m ℂ) * M at hc
  let f := fun k => (X : evenMat m ℂ) k k
  have hd' : (X : evenMat m ℂ) = Matrix.diagonal f := by
    ext x y : 1
    by_cases h : x = y
    · subst x
      exact (Matrix.diagonal_apply_eq f y).symm
    · rw [hd h, Matrix.diagonal_apply_ne _ h]
  rw [hd'] at hc
  have e := congrArg (fun A : evenMat m ℂ => A (p (row .sp i)) (row .sp i)) hc
  have hp : p (row .sp i) = (row .sp i).rev := by
    simp [p, signedPerm_apply, revExtend_row, signedMap, ε]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, M, monomial_apply, ite_true,
    Pi.one_apply, Units.val_one, one_mul, mul_one] at e
  rw [hp] at e
  exact e

private theorem split_center_bot (hm : m ≠ 0) : (evenConnected m).lieSplitComponent = ⊥ := by
  change (specialComplex m).lieSplitComponent = ⊥
  apply eq_bot_iff.mpr
  intro X hX
  obtain ⟨hfix, hc⟩ := (specialComplex m).mem_lieSplitComponent_iff_commute.mp hX
  have hs := (evenBorel m).pair.mem_splitPart _ X.2 hfix fun Y hY _ => (hc ⟨Y,hY⟩).eq
  have hd := (evenBorel_scalar m _ hs).1
  have hr (i : Index .sp (m + 1)) :
      (X : evenMat m ℂ) i.rev i.rev + (X : evenMat m ℂ) i i = 0 := by
    have hh := ((specialLie m true ℂ (isPositive_ofStar_complexMatrix _)).mem X).mp X.2 i i
    change (X : evenMat m ℂ) i.rev i.rev * 1 + 1 * (X : evenMat m ℂ) i i = 0 at hh
    simpa only [mul_one, one_mul] using hh
  have hz (i : Fin (m + 1)) : (X : evenMat m ℂ) (row .sp i) (row .sp i) = 0 := by
    have h := hr (row .sp i)
    rw [← split_center_reverse m hm X hX hd i] at h
    exact (add_self_eq_zero.mp h)
  change X = 0
  apply Subtype.ext
  change (X : evenMat m ℂ) = 0
  ext x y : 1
  by_cases h : x = y
  · subst y
    rcases coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨a, b⟩
    · exact hz i
    · exact (split_center_reverse m hm X hX hd i).symm.trans (hz i)
    · exact (sp_not_middle x a b).elim
  · exact hd h

/-! ### The Borel Levi and the diagonal torus -/

private theorem levi_diag : ∀ g ∈ (evenPair m).leviSubgroup,
    ∀ x y : Index .sp (m + 1), x ≠ y →
      ((g : GeneralLinear (size .sp (m + 1)) ℂ) : evenMat m ℂ) x y = 0 :=
  fun _ hg _ _ h => evenBorel_levi_offDiag m hg h

private abbrev entries := diagonalUnits (evenPair m).leviSubgroup (levi_diag m)

private def torusElement (t : Fin (m + 1) → ℂˣ) : (evenPair m).leviSubgroup :=
  ⟨⟨diagonal .sp t, diagonal_mem_evenSO m t⟩, by
    apply ((evenBorel m).mem_levi_iff_of_scalar (evenBorel_scalar m) _).mpr
    intro x y h
    exact Matrix.diagonal_apply_ne (fun k => (weight .sp k t : ℂ))
      (fun he => h (congrArg _ he))⟩

private theorem entries_torusElement (t : Fin (m + 1) → ℂˣ) (i : Fin (m + 1)) :
    entries m (torusElement m t) (row .sp i) = t i := by
  apply Units.ext
  change (Matrix.diagonal fun k => (weight .sp k t : ℂ)) (row .sp i) (row .sp i) = _
  rw [Matrix.diagonal_apply_eq, weight_row_eq]

private theorem entries_rev (x : (evenPair m).leviSubgroup) (i : Index .sp (m + 1)) :
    entries m x i.rev = (entries m x i)⁻¹ := by
  let g := (x : evenSO m true ℂ).val
  have hg : g ∈ evenO m true ℂ := x.val.property.1
  rw [mem_isometries, evenGram_eq] at hg
  have hd : g.val = Matrix.diagonal (fun k => (entries m x k : ℂ)) := by
    ext j k : 1
    by_cases h : j = k
    · subst k
      rw [Matrix.diagonal_apply_eq]
      rfl
    · rw [Matrix.diagonal_apply_ne _ h]
      exact levi_diag m _ x.2 _ _ h
  rw [hd, Matrix.diagonal_transpose] at hg
  have h := congrArg (fun a : evenMat m ℂ => a i i.rev) hg
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, evenForm, Matrix.of_apply,
    ite_true, mul_one] at h
  exact eq_inv_of_mul_eq_one_right (Units.ext h)

private theorem exists_torusElement (x : (evenPair m).leviSubgroup) :
    ∃ t, x = torusElement m t := by
  refine ⟨fun i => entries m x (row .sp i), Subtype.ext (Subtype.ext (Units.ext ?_))⟩
  change x.val.val.val = Matrix.diagonal
    (fun k => (weight .sp k (fun i => entries m x (row .sp i)) : ℂ))
  ext j k : 1
  by_cases h : j = k
  · subst k
    rw [Matrix.diagonal_apply_eq]
    change (entries m x j : ℂ) = _
    rcases coord_cases .sp j with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨a, b⟩
    · rw [weight_row_eq]
    · rw [weight_rev_row, entries_rev]
    · exact (sp_not_middle j a b).elim
  · rw [Matrix.diagonal_apply_ne _ h]
    exact levi_diag m _ x.2 _ _ h

private def lineTrace (d : Fin (m + 1) → ComplexCharacterData)
    (g : (evenPair m).zeroLevi.zeroGroup) : ℂ :=
  evenInducing m (dataCharacter d) g.val

private theorem inducingTerm_torus (d : Fin (m + 1) → ComplexCharacterData)
    (t : Fin (m + 1) → ℂˣ) :
    (evenPair m).inducingCharacterTerm (lineTrace m d) (evenExponent m d) (torusElement m t) =
      (Real.sqrt |(evenPair m).leviGroup.weylDiscriminant 1| : ℂ) *
        ((∏ i, dataCharacter d i (t i) : ℂˣ) : ℂ) := by
  have h := inducingCharacterTerm_diagonal (evenPair m) (levi_diag m)
    (evenBorel_zeroLevi_offDiag m) rfl (fun X => (evenBorel_scalar m _ X.2).1)
    (evenBorel_splitPart_im m) (row .sp) d (torusElement m t)
  refine h.trans ?_
  have he : torusProduct (dataCharacter d) (row .sp) (entries m (torusElement m t)) =
      ∏ i, dataCharacter d i (t i) := by
    change (∏ i, dataCharacter d i (entries m (torusElement m t) (row .sp i))) = _
    simp_rw [entries_torusElement]
  rw [← he]

private theorem conjugate_terms (d d' : Fin (m + 1) → ComplexCharacterData)
    (h : EvenWeylRelated (dataCharacter d) (dataCharacter d')) :
    ∃ w : evenSO m true ℂ, ∀ x : (evenPair m).leviSubgroup,
      ∃ y : (evenPair m).leviSubgroup, (y : evenSO m true ℂ) = w * (x : evenSO m true ℂ) * w⁻¹ ∧
        (evenPair m).inducingCharacterTerm (lineTrace m d) (evenExponent m d) x =
          (evenPair m).inducingCharacterTerm (lineTrace m d') (evenExponent m d') y := by
  obtain ⟨σ, ε, he, hχ⟩ := h
  obtain ⟨g, -, hg, hg'⟩ := exists_even_semiconj m σ ε
  refine ⟨(⟨g, hg he⟩ : evenSO m true ℂ)⁻¹, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := exists_torusElement m x
  refine ⟨torusElement m (signedTorus σ ε t), ?_, ?_⟩
  · apply Subtype.ext
    change diagonal .sp (signedTorus σ ε t) = g⁻¹ * diagonal .sp t * g⁻¹⁻¹
    rw [inv_inv, mul_assoc, ← hg', inv_mul_cancel_left]
  · rw [inducingTerm_torus, inducingTerm_torus]
    have hp : (∏ i, dataCharacter d' i (signedTorus σ ε t i)) =
        ∏ i, dataCharacter d i (t i) := by
      rw [← Equiv.prod_comp σ (fun i => dataCharacter d i (t i))]
      apply Finset.prod_congr rfl
      intro i _
      rw [hχ, signedTorus]
      cases hi : ε i <;> simp
    rw [hp]

set_option maxHeartbeats 2400000 in
/-- Even signed permutations preserve the unitary equivalence class of normalized
principal series of the complex even special orthogonal group, including singular data. -/
theorem evenPrincipalSeriesWeyl : EvenPrincipalSeriesWeylStatement m := by
  by_cases hm : m = 0
  · subst m
    exact weyl_plane
  intro d d' hu hw
  have hu' : IsUnitary (dataCharacter d') := by
    apply hu.of_weylRelated
    obtain ⟨σ, ε, -, h⟩ := hw
    exact ⟨σ, ε, h⟩
  obtain ⟨w, h⟩ := conjugate_terms m d d' hw
  let P := evenPair m
  let := P.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure P.zeroLevi.zeroGroup := Measure.haar
  let χ (a : Fin (m + 1) → ComplexCharacterData) : P.zeroLeviSubgroup →* ℂˣ :=
    evenInducing m (dataCharacter a)
  have hχ (a) : Continuous (χ a) := continuous_evenInducing m (dataCharacter a)
  have hc : ∀ x y : P.leviSubgroup, Commute x y := commute_of_diagonal _ (levi_diag m)
  have hb (a) := isBasicData_ofCharacter P (χ a) (hχ a) hc (evenExponent m a)
  have ht (a) := isRegularCharacterFunction_ofCharacter P (χ a) (hχ a) μ
  have he := isUnitaryEquivalent_of_conj_inducingCharacterTerm P (evenConnected_realPoints m)
    (split_center_bot m hm) hc (hb d) (hb d') (evenExponent_re m d hu)
    (evenExponent_re m d' hu') (ht d) (ht d') w h
  exact he

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
