import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentCoordinates
import Langlands.Representation.Parabolic.OrderedRefinementInduction

/-! # Evaluation in stages for the adjacent integral -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {N : ℕ}
  (B : BlockShape N) {i j : Fin B.length}

/-- The point of the merged Levi used in the standard adjacent integral. -/
def adjacentInversionLeviPoint (hij : i.val + 1 = j.val)
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier) :
    (B.adjacentMerge i.val (hij ▸ j.isLt)).Levi F.Carrier := by
  let C := B.adjacentMerge i.val (hij ▸ j.isLt)
  let w : C.leviSubgroup F.Carrier :=
    ⟨weylRepresentative B (Equiv.swap i j), weylRepresentative_mem_adjacentMergeLevi B hij⟩
  let u : C.leviSubgroup F.Carrier :=
    ⟨adjacentRectangleRadical B hij Y, inversionRadical_mem_adjacentMergeLevi B hij _⟩
  exact (C.leviEquiv F.Carrier).symm (w⁻¹ * u)

/-- The merged Levi's embedding recovers the matrix in the integrand. -/
theorem leviEmbedding_adjacentInversionLeviPoint (hij : i.val + 1 = j.val)
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier) :
    (B.adjacentMerge i.val (hij ▸ j.isLt)).leviEmbedding F.Carrier
      (adjacentInversionLeviPoint B hij Y) =
      (weylRepresentative B (Equiv.swap i j))⁻¹ * adjacentRectangleRadical B hij Y := by
  let C := B.adjacentMerge i.val (hij ▸ j.isLt)
  let w : C.leviSubgroup F.Carrier :=
    ⟨weylRepresentative B (Equiv.swap i j), weylRepresentative_mem_adjacentMergeLevi B hij⟩
  let u : C.leviSubgroup F.Carrier :=
    ⟨adjacentRectangleRadical B hij Y, inversionRadical_mem_adjacentMergeLevi B hij _⟩
  exact congrArg (fun q : C.leviSubgroup F.Carrier => (q : GeneralLinear N F.Carrier))
    ((C.leviEquiv F.Carrier).apply_symm_apply (w⁻¹ * u))

variable {T : F.TopologicalData}

private theorem inverseTranspose_weylRepresentative (σ : Equiv.Perm (Fin B.length)) :
    inverseTranspose N F.Carrier (weylRepresentative B σ) = weylRepresentative B σ := by
  rw [weylRepresentative, titsLift, map_mul, inverseTranspose_permutation]
  congr 1
  apply Units.ext
  rw [inverseTranspose_coe]
  exact Matrix.diagonal_transpose _

private theorem radicalMatrix_unitriangular (C : BlockShape N)
    (X : C.RadicalCoordinates F.Carrier) :
    (C.radicalMatrix F.Carrier X).val.IsUpperTriangular ∧
      ∀ a, C.radicalMatrix F.Carrier X a a = 1 := by
  constructor
  · intro a b hab
    obtain ⟨⟨k, r⟩, rfl⟩ := C.indexEquiv.surjective a
    obtain ⟨⟨l, s⟩, rfl⟩ := C.indexEquiv.surjective b
    change C.index l s < C.index k r at hab
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact (hab.not_gt (C.index_lt_index_of_block_lt hkl r s)).elim
    · exact (C.radicalMatrix_apply_same F.Carrier X k r s).trans
        (ite_eq_right (fun h => hab.ne (congrArg (C.index k) h.symm)))
    · exact C.radicalMatrix_apply_lower F.Carrier X hlk r s
  · intro a
    obtain ⟨⟨k, r⟩, rfl⟩ := C.indexEquiv.surjective a
    change C.radicalMatrix F.Carrier X (C.index k r) (C.index k r) = 1
    simpa only [ite_true] using C.radicalMatrix_apply_same F.Carrier X k r r

private theorem blockDeterminantNorm_of_inverseTranspose_eq (C : BlockShape N)
    (w : C.leviSubgroup F.Carrier)
    (hw : inverseTranspose N F.Carrier w.val = w.val) (k : Fin C.length) :
    T.blockDeterminantNorm C k ((C.leviEquiv F.Carrier).symm w) = 1 := by
  let m := (C.leviEquiv F.Carrier).symm w
  let v := m k
  have htrans : v⁻¹.val = v.val.transpose := by
    ext a b
    change (m⁻¹ k) a b = m k b a
    rw [← map_inv]
    exact congrArg (fun g : GeneralLinear N F.Carrier => g (C.index k b) (C.index k a)) hw
  have hdet : determinant v⁻¹ = determinant v := by
    apply Units.ext
    change (v⁻¹).val.det = v.val.det
    rw [htrans, Matrix.det_transpose]
  let d := T.determinantNorm (C.size k) v
  have hinv : d⁻¹ = d := by
    change (T.normalizedAbsUnits (determinant v))⁻¹ = T.normalizedAbsUnits (determinant v)
    simpa only [map_inv] using congrArg T.normalizedAbsUnits hdet
  have hsq : d * d = 1 :=
    (congrArg (fun x => x * d) hinv.symm).trans (inv_mul_cancel d)
  apply Units.ext
  change d.val = 1
  apply (mul_self_inj (show (0 : NNReal) ≤ d.val from zero_le)
    (show (0 : NNReal) ≤ 1 from zero_le)).1
  simpa only [one_mul, Units.val_mul, Units.val_one] using
    congrArg (fun x : NNRealˣ => x.val) hsq

private theorem blockDeterminantNorm_of_unitriangular (C : BlockShape N)
    (u : C.leviSubgroup F.Carrier)
    (hu : u.val.val.IsUpperTriangular ∧ ∀ a, u.val a a = 1) (k : Fin C.length) :
    T.blockDeterminantNorm C k ((C.leviEquiv F.Carrier).symm u) = 1 := by
  let v := (C.leviEquiv F.Carrier).symm u k
  have hv : v.val.IsUpperTriangular := fun a b hab => hu.1 (index_strictMono C k hab)
  have hd : determinant v = 1 := by
    apply Units.ext
    change v.val.det = 1
    rw [Matrix.det_of_isUpperTriangular hv]
    exact Finset.prod_eq_one fun a _ => hu.2 (C.index k a)
  change T.normalizedAbsUnits (determinant v) = 1
  rw [hd, map_one]

/-- Every diagonal block has determinant of norm one at the point of integration,
so the outer normalization contributes a factor of one. -/
theorem leviHalfModulus_adjacentInversionLeviPoint (hij : i.val + 1 = j.val)
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier) :
    T.leviHalfModulus (B.adjacentMerge i.val (hij ▸ j.isLt))
      (adjacentInversionLeviPoint B hij Y) = 1 := by
  let C := B.adjacentMerge i.val (hij ▸ j.isLt)
  let w : C.leviSubgroup F.Carrier :=
    ⟨weylRepresentative B (Equiv.swap i j), weylRepresentative_mem_adjacentMergeLevi B hij⟩
  let u : C.leviSubgroup F.Carrier :=
    ⟨adjacentRectangleRadical B hij Y, inversionRadical_mem_adjacentMergeLevi B hij _⟩
  have hunit (k : Fin C.length) :
      T.blockDeterminantNorm C k (adjacentInversionLeviPoint B hij Y) = 1 := by
    change T.blockDeterminantNorm C k ((C.leviEquiv F.Carrier).symm (w⁻¹ * u)) = 1
    rw [map_mul, map_inv, map_mul, map_inv,
      blockDeterminantNorm_of_inverseTranspose_eq C w
        (inverseTranspose_weylRepresentative B (Equiv.swap i j)),
      blockDeterminantNorm_of_unitriangular C u (radicalMatrix_unitriangular _ _)]
    simp
  apply (T.leviHalfModulus_eq_one C _).2
  rw [T.leviModulus_apply]
  simp only [← PadicField.TopologicalData.blockDeterminantNorm_apply, hunit,
    one_pow, div_one, Finset.prod_const_one]

/-- First induce inside the merged Levi, then induce to the ambient group. -/
abbrev adjacentIteratedInduced (k : ℕ) (hk : k + 1 < B.length)
    (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :=
  letI := T.topology
  Parabolic.orderedRefinementIteratedInduced F T B
    (B.adjacentMerge k hk) (B.adjacentRefinement k hk) (B.adjacentBlockEquiv k hk)
    (B.adjacentBlock_size k hk) (leviTensor T B π s).representation

/-- The standard induction in stages for the refinement consisting of two
blocks in the merged slot and one in every other slot. -/
def adjacentInductionEquiv (k : ℕ) (hk : k + 1 < B.length)
    (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    (adjacentIteratedInduced B k hk π s).Equiv (induced T B π s).representation :=
  letI := T.topology
  Parabolic.orderedRefinementInductionEquiv F T B
    (B.adjacentMerge k hk) (B.adjacentRefinement k hk) (B.adjacentBlockEquiv k hk)
    (B.adjacentBlock_size k hk) (B.adjacent_index k hk)
    (leviTensor T B π s).representation (leviTensor T B π s).isSmooth

/-- In the iterated model, values on the Levi retain the inverse outer
half-modulus from normalized induction in stages. -/
theorem adjacentInductionEquiv_symm_eval (k : ℕ) (hk : k + 1 < B.length)
    (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier)
      (l : (B.adjacentMerge k hk).Levi F.Carrier),
      Induction.eval _ _ (Induction.eval _ _ ((adjacentInductionEquiv B k hk π s).symm f) g) l =
        (T.leviHalfModulus (B.adjacentMerge k hk) l : ℂ)⁻¹ •
          inducedEval (T := T) (B := B) (π := π) (s := s) f
            ((B.adjacentMerge k hk).leviEmbedding F.Carrier l * g) := by
  let := T.topology
  exact Parabolic.orderedRefinementInductionEquiv_symm_eval F T B
    (B.adjacentMerge k hk) (B.adjacentRefinement k hk) (B.adjacentBlockEquiv k hk)
    (B.adjacentBlock_size k hk) (B.adjacent_index k hk)
    (leviTensor T B π s).representation (leviTensor T B π s).isSmooth

set_option maxHeartbeats 1300000 in
/-- The rectangular weak integral evaluates the inner section along the merged Levi. -/
theorem intertwiningIntegral_adjacentStages
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure)
    (hij : i.val + 1 = j.val) (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    {A : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π)
        (permutedParameter (Equiv.swap i j) s)} :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    letI := borel F.Carrier
    let t := Equiv.swap i j
    IsIntertwiningIntegral (T := T) (B := B) ν.measure t π s A →
      ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier),
        let inner := Induction.eval _ _
          ((adjacentInductionEquiv B i.val (hij ▸ j.isLt) π s).symm f) g
        SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
          (rectangularMeasure ν (B.size j) (B.size i))
          (fun Y =>
            let v := Induction.eval _ _ inner (adjacentInversionLeviPoint B hij Y)
            v)
          ((tensorReindex π t).symm (inducedEval (T := T) (B := permutedShape B t)
            (π := permutedBlocks t π) (s := permutedParameter t s) (A f) g)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro t hA f g
  have hi := intertwiningIntegral_adjacentRectangle (T := T) B ν hν hij π s hA f g
  refine (congrArg (fun integrand =>
    SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
      (rectangularMeasure ν (B.size j) (B.size i)) integrand _) ?_).mp hi
  funext Y
  rw [adjacentInductionEquiv_symm_eval B i.val (hij ▸ j.isLt) π s f g,
    leviEmbedding_adjacentInversionLeviPoint, leviHalfModulus_adjacentInversionLeviPoint,
    Units.val_one, inv_one]
  exact (one_smul ℂ (_ : BlockTensor T B π)).symm

end Langlands.NormalizedIntertwining
