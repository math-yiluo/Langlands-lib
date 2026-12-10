import Langlands.Representation.NormalizedIntertwining.SegmentRunStart
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableRefinement

/-!
# The end of the recursion: the full segments

For the arrangement of the full segments in their order, the item images are the blocks `J`
of the segments, the arrangement embedding is the factorization of the segment reversal `w`,
and the items invariant gives the equality of the ranges of `N(w, ρ)` and `N(w w', π')` at `t₀`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section FinSigma

/-- `finSigmaFinEquiv` is compatible with equal reindexings of the blocks. -/
theorem finSigmaFinEquiv_symm_cast {a b : ℕ} (h : a = b) {L : Fin a → ℕ} {L' : Fin b → ℕ}
    (hL : ∀ i, L i = L' (Fin.cast h i)) (hs : ∑ i, L' i = ∑ i, L i) (p : Fin (∑ i, L' i)) :
    ((finSigmaFinEquiv.symm (Fin.cast hs p)).1 : ℕ) = (finSigmaFinEquiv.symm p).1 ∧
      ((finSigmaFinEquiv.symm (Fin.cast hs p)).2 : ℕ) = (finSigmaFinEquiv.symm p).2 := by
  subst h
  obtain rfl : L = L' := funext hL
  exact ⟨rfl, rfl⟩

end FinSigma

section End

variable {m : ℕ} (n k : Fin m → ℕ)

/-- The arrangement of the full segments in their order. -/
def endArr : List (Fin m × ℕ × ℕ) := (List.finRange m).map fun i => (i, 0, k i)

theorem endArr_length : (endArr k).length = m := by simp [endArr]

theorem endArr_get (g : Fin (endArr k).length) :
    (endArr k)[g] = (Fin.cast (endArr_length k) g, 0, k (Fin.cast (endArr_length k) g)) := by
  have hg : (g : ℕ) < ((List.finRange m).map fun i => (i, 0, k i)).length := g.isLt
  show ((List.finRange m).map fun i => (i, 0, k i))[(g : ℕ)]'hg = _
  rw [List.getElem_map, List.getElem_finRange]
  rfl

theorem isArrangement_endArr : IsArrangement k (endArr k) where
  valid g := by
    rw [endArr_get]
    exact ⟨Nat.zero_le _, le_rfl⟩
  injective := by
    rintro ⟨g, r⟩ ⟨g', r'⟩ h
    have hr := r.isLt
    have hr' := r'.isLt
    simp only [memberMap, endArr_get, Prod.mk.injEq] at h hr hr'
    unfold itemLen at hr hr'
    simp only at hr hr'
    obtain ⟨h1, h2⟩ := h
    have hg : g = g' := Fin.ext (by simpa using congrArg Fin.val h1)
    subst hg
    have hrr : (r : ℕ) = r' := by
      rw [h1] at h2
      omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hrr))
  surjective i j hj := by
    let g : Fin (endArr k).length := Fin.cast (endArr_length k).symm i
    have hgi : Fin.cast (endArr_length k) g = i := Fin.ext rfl
    have hlt : k i - j < itemLen (endArr k)[g] := by
      rw [endArr_get, hgi]
      unfold itemLen
      simp only
      omega
    refine ⟨⟨g, ⟨k i - j, hlt⟩⟩, ?_⟩
    simp only [memberMap, endArr_get, hgi, Prod.mk.injEq, true_and]
    omega

theorem endArr_refinement_length (g : Fin (endArr k).length) :
    (arrRefinement n (isArrangement_endArr k) g).length =
      (fun i => k i + 1) (Fin.cast (endArr_length k) g) := by
  change itemLen (endArr k)[g] = _
  rw [endArr_get]
  unfold itemLen
  simp

theorem finSigmaFinEquiv_cast {a b : ℕ} (h : a = b) {L : Fin a → ℕ} {L' : Fin b → ℕ}
    (hL : ∀ i, L i = L' (Fin.cast h i)) (hs : ∑ i, L i = ∑ i, L' i) (g : Fin a) (r : Fin (L g)) :
    Fin.cast hs (finSigmaFinEquiv ⟨g, r⟩) = finSigmaFinEquiv ⟨Fin.cast h g, Fin.cast (hL g) r⟩ := by
  subst h
  obtain rfl : L = L' := funext hL
  rfl

theorem endArr_position_cast (g : Fin (endArr k).length)
    (r : Fin (arrRefinement n (isArrangement_endArr k) g).length) :
    Fin.cast (flatten_arrShape_length n (isArrangement_endArr k))
        ((arrShape n (isArrangement_endArr k)).flattenBlockEquiv
          (arrRefinement n (isArrangement_endArr k)) ⟨g, r⟩) =
      segmentPosition k ⟨Fin.cast (endArr_length k) g,
        Fin.cast (endArr_refinement_length n k g) r⟩ :=
  finSigmaFinEquiv_cast (L := fun g => (arrRefinement n (isArrangement_endArr k) g).length)
    (L' := fun i => k i + 1) (endArr_length k) (endArr_refinement_length n k) _ g r

theorem endArr_get_fst (g : Fin (endArr k).length) :
    (endArr k)[g].1 = Fin.cast (endArr_length k) g := by
  rw [endArr_get]

theorem endArr_get_lo (g : Fin (endArr k).length) : (endArr k)[g].2.1 = 0 := by
  rw [endArr_get]

theorem endArr_get_hi (g : Fin (endArr k).length) :
    (endArr k)[g].2.2 = k (Fin.cast (endArr_length k) g) := by
  rw [endArr_get]

theorem memberEquiv_endArr (g : Fin (endArr k).length)
    (r : Fin (arrRefinement n (isArrangement_endArr k) g).length) :
    memberEquiv (isArrangement_endArr k) ⟨g, r⟩ =
      (Equiv.sigmaCongrRight fun _ => Fin.revPerm).symm
        (⟨Fin.cast (endArr_length k) g, Fin.cast (endArr_refinement_length n k g) r⟩ :
          Σ i, Fin (k i + 1)) := by
  have hr : (r : ℕ) < k (Fin.cast (endArr_length k) g) + 1 :=
    lt_of_lt_of_eq r.isLt (endArr_refinement_length n k g)
  refine Sigma.ext (endArr_get_fst k g)
    ((Fin.heq_ext_iff (congrArg (fun i => k i + 1) (endArr_get_fst k g))).mpr ?_)
  change (endArr k)[g].2.2 - (r : ℕ) = ((Fin.revPerm.symm
    (Fin.cast (endArr_refinement_length n k g) r) : Fin (k (Fin.cast (endArr_length k) g) + 1)) : ℕ)
  rw [endArr_get_hi, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
  omega

theorem srcPosition_endArr (g : Fin (endArr k).length)
    (r : Fin (arrRefinement n (isArrangement_endArr k) g).length) :
    srcPosition n (isArrangement_endArr k)
        ((arrShape n (isArrangement_endArr k)).flattenBlockEquiv
          (arrRefinement n (isArrangement_endArr k)) ⟨g, r⟩) =
      ⟨Fin.cast (endArr_length k) g, Fin.cast (endArr_refinement_length n k g) r⟩ := by
  have hs := srcPosition_flattenBlockEquiv n (isArrangement_endArr k) g r
  have h1 : (srcPosition n (isArrangement_endArr k)
      ((arrShape n (isArrangement_endArr k)).flattenBlockEquiv
        (arrRefinement n (isArrangement_endArr k)) ⟨g, r⟩)).1 = Fin.cast (endArr_length k) g :=
    hs.1.trans (endArr_get_fst k g)
  refine Sigma.ext h1 ((Fin.heq_ext_iff (by rw [h1])).mpr ?_)
  refine hs.2.trans ?_
  rw [endArr_get_lo, zero_add]
  rfl

/-- The positions of the arrangement of the full segments: the segment reversal. -/
theorem arrPerm_endArr : arrPerm n (isArrangement_endArr k) = segmentReversal k := by
  rw [← inv_inj]
  refine Equiv.ext fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, p = Fin.cast (flatten_arrShape_length n (isArrangement_endArr k)) q :=
    ⟨Fin.cast (flatten_arrShape_length n (isArrangement_endArr k)).symm p, Fin.ext rfl⟩
  obtain ⟨⟨g, r⟩, rfl⟩ := ((arrShape n (isArrangement_endArr k)).flattenBlockEquiv
    (arrRefinement n (isArrangement_endArr k))).surjective q
  have h1 := arrPerm_spec n (isArrangement_endArr k)
    ((arrShape n (isArrangement_endArr k)).flattenBlockEquiv
      (arrRefinement n (isArrangement_endArr k)) ⟨g, r⟩)
  rw [Equiv.symm_apply_eq, arrPosition_flattenBlockEquiv] at h1
  rw [h1, endArr_position_cast]
  change _ = segmentPosition k ((Equiv.sigmaCongrRight fun _ => Fin.revPerm).symm
    ((segmentPosition k).symm (segmentPosition k _)))
  rw [Equiv.symm_apply_apply]
  exact congrArg (segmentPosition k) (memberEquiv_endArr n k g r)

/-- The source positions of the arrangement of the full segments: the segment order. -/
theorem srcPerm_endArr : srcPerm n (isArrangement_endArr k) = 1 := by
  rw [← inv_eq_one]
  refine Equiv.ext fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, p = Fin.cast (flatten_arrShape_length n (isArrangement_endArr k)) q :=
    ⟨Fin.cast (flatten_arrShape_length n (isArrangement_endArr k)).symm p, Fin.ext rfl⟩
  obtain ⟨⟨g, r⟩, rfl⟩ := ((arrShape n (isArrangement_endArr k)).flattenBlockEquiv
    (arrRefinement n (isArrangement_endArr k))).surjective q
  have h1 := srcPerm_spec n (isArrangement_endArr k)
    ((arrShape n (isArrangement_endArr k)).flattenBlockEquiv
      (arrRefinement n (isArrangement_endArr k)) ⟨g, r⟩)
  rw [Equiv.symm_apply_eq] at h1
  rw [h1, Equiv.Perm.one_apply, endArr_position_cast]
  exact congrArg (segmentPosition k) (srcPosition_endArr n k g r)

end End

section RangeEnd

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))
  (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))

local notation "𝕋" => F.canonicalTopologicalData

theorem arrY_endArr :
    (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        arrY n (isArrangement_endArr k) w'⁻¹) =
      (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        segmentReversal k * w') := by
  unfold arrY
  rw [arrPerm_endArr]
  change segmentReversal k * w'⁻¹⁻¹ = segmentReversal k * w'
  rw [inv_inv]

set_option maxHeartbeats 4000000 in
/-- The values at `t₀` of `N(w w', π')` take values in, and cover, the image of the reversal
embedding of the full segments, under the items invariant of the full segments. -/
theorem endRange_value (t₀ : Fin m → ℂ)
    (hinv : SegmentRunInvariant.{uF, uV} ψ ν n k π Qi (isArrangement_endArr k) w'⁻¹ t₀
      (arrY n (isArrangement_endArr k) w'⁻¹) (arrY_spec n (isArrangement_endArr k) w'⁻¹))
    (A₃ : InducedMap 𝕋 (permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀))
      (permutedBlocks (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        segmentReversal k * w') (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (permutedParameter (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        segmentReversal k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀))))
    (hA₃ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (segmentShape n k) w'⁻¹)
        (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
          segmentReversal k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t₀ A₃) :
    (∀ f, ∃ g, HEq (A₃ f) (reversalEmb.{uF, uV} 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
      (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k))
      (fun g => Qi (endArr k)[g]) (arrCentre k t₀) g)) ∧
    (∀ g, ∃ f, HEq (A₃ f) (reversalEmb.{uF, uV} 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
      (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k))
      (fun g => Qi (endArr k)[g]) (arrCentre k t₀) g)) := by
  have hy := arrY_endArr n k w'
  have hX := hinv.choose_spec.1
  have hXreg := hinv.choose_spec.2.1
  have hXr := hinv.choose_spec.2.2.1
  have hXv := hinv.choose_spec.2.2.2
  have hexX := exists_restrictedPresentation_heq.{uF, uV} ψ ν rfl HEq.rfl (heq_of_eq hy) HEq.rfl
    hinv.choose hX
  have hnum (t : Fin m → ℂ) (f) := RationalFamily.heq_num (κ := Fin m) rfl
    (permutedShape_heq_of_heq rfl (heq_of_eq hy)) HEq.rfl
    (permutedBlocks_heq_of_heq rfl HEq.rfl (heq_of_eq hy)) HEq.rfl
    (permutedParameterFun_heq_of_heq rfl HEq.rfl (heq_of_eq hy)) hexX.choose_spec.2 t
    (x₁ := f) (x₂ := f) HEq.rfl
  have hval (f) := RationalFamily.heq_value (κ := Fin m) rfl
    (permutedShape_heq_of_heq rfl (heq_of_eq hy)) HEq.rfl
    (permutedBlocks_heq_of_heq rfl HEq.rfl (heq_of_eq hy)) HEq.rfl
    (permutedParameterFun_heq_of_heq rfl HEq.rfl (heq_of_eq hy)) hexX.choose_spec.2 t₀
    (x₁ := f) (x₂ := f) HEq.rfl
  have hreg : hexX.choose.IsRegularAt t₀ := by
    change hexX.choose.denAt t₀ ≠ 0
    rw [← (hnum t₀ 0).1]
    exact hXreg
  have hA := restrictedNormalizedValue_unique.{uF, uV} ψ ν hA₃
    ⟨hexX.choose, hexX.choose_spec.1, hreg, rfl⟩
  subst hA
  refine ⟨fun f => ?_, fun g => ?_⟩
  · have hvn : hinv.choose.value t₀ f = hinv.choose.num t₀ ((hinv.choose.denAt t₀)⁻¹ • f) := by
      rw [map_smul]
      rfl
    have hg := (hXr t₀ ((hinv.choose.denAt t₀)⁻¹ • f)).choose_spec
    exact ⟨_, (hval f).symm.trans ((heq_of_eq (hvn.trans hg)).trans
      (arrNested_reversalEmb_heq.{uF, uV} n k π Qi w'⁻¹ (isArrangement_endArr k)
        (arrY n (isArrangement_endArr k) w'⁻¹) (arrY_spec n (isArrangement_endArr k) w'⁻¹) t₀ _))⟩
  · have hf := (hXv g).choose_spec
    exact ⟨_, (hval _).symm.trans ((heq_of_eq hf).trans
      (arrNested_reversalEmb_heq.{uF, uV} n k π Qi w'⁻¹ (isArrangement_endArr k)
        (arrY n (isArrangement_endArr k) w'⁻¹) (arrY_spec n (isArrangement_endArr k) w'⁻¹) t₀ g))⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The values at `t₀` of `N(w, ρ)` take values in, and cover, the image of the reversal
embedding of the full segments. -/
theorem endRange_reversal
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (t₀ : Fin m → ℂ)
    (A₂ : InducedMap 𝕋 (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀)))
      (permutedBlocks (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentReversal k) (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))))
      (permutedParameter (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentReversal k) (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀)))))
    (hA₂ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (segmentReversal k)
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))))
      (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) t₀ A₂) :
    (∀ h, ∃ g, HEq (A₂ h) (reversalEmb.{uF, uV} 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
      (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k))
      (fun g => Qi (endArr k)[g]) (arrCentre k t₀) g)) ∧
    (∀ g, ∃ h, HEq (A₂ h) (reversalEmb.{uF, uV} 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
      (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k))
      (fun g => Qi (endArr k)[g]) (arrCentre k t₀) g)) := by
  have hE := isArrangement_endArr k
  have hδ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (arrBlocks 𝕋 n k π (isArrangement_endArr k) g j).representation ∧
        (arrBlocks 𝕋 n k π (isArrangement_endArr k) g j).IsAdmissible :=
    fun g j => ⟨(hπ _).1, (hπ _).2.1⟩
  have hP := exists_blockDiagonal_regular.{uF, uV} ψ ν (arrShape n (isArrangement_endArr k))
    (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
    (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k)) hδ
    (fun g => Qi (endArr k)[g]) (fun g => hQi _) (fun g => hQv _) (arrCentre k t₀)
  have hR₁ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (blockDiagonalPermutation (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (fun _ => Fin.revPerm))
      (Parabolic.flattenedSmoothFamily F 𝕋 (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))))
      (fun t => refinedParameter (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrSourceOffsets n k (isArrangement_endArr k))
        (arrCentre k t))
      (hP.choose.affineRestrict (fun t => refinedParameter (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrSourceOffsets n k (isArrangement_endArr k))
        (arrCentre k t)) _ _
        (refinedParameter_comp_affine (arrShape n (isArrangement_endArr k))
          (arrRefinement n (isArrangement_endArr k)) (arrSourceOffsets n k (isArrangement_endArr k))
          (arrCentre k) (arrCentreConst k) arrCentreCoeff (arrCentre_affine k))
        ⟨t₀, hP.choose_spec.2⟩) :=
    ⟨hP.choose, hP.choose_spec.1, hP.choose.isRestrictionOf_affineRestrict _ _ _ _ _⟩
  have hsp : srcPerm n (isArrangement_endArr k) = w' * w'⁻¹ :=
    (srcPerm_endArr n k).trans (mul_inv_cancel _).symm
  have hB : (arrShape n (isArrangement_endArr k)).flatten (arrRefinement n (isArrangement_endArr k)) =
      permutedShape (permutedShape (segmentShape n k) w'⁻¹) w' :=
    (srcShape_eq n (isArrangement_endArr k) _ (srcPerm_spec n (isArrangement_endArr k))).trans
      (congrArg (permutedShape (segmentShape n k)) hsp)
  have hπB : HEq (Parabolic.flattenedSmoothFamily F 𝕋 (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k)))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))) := by
    refine (srcBlocks_heq.{uF, max uF uV} n (isArrangement_endArr k) _
      (srcPerm_spec n (isArrangement_endArr k)) 𝕋 π).trans ?_
    rw [hsp]
    rfl
  have hσ : HEq (blockDiagonalPermutation (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (fun _ => Fin.revPerm))
      (show Equiv.Perm (Fin (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w').length)
        from segmentReversal k) := by
    have h := blockDiagonalPermutation_arr_heq n (isArrangement_endArr k)
    rw [arrPerm_endArr, srcPerm_endArr, inv_one, mul_one] at h
    exact h
  have hθ : HEq (fun t => refinedParameter (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrSourceOffsets n k (isArrangement_endArr k))
        (arrCentre k t))
      (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) :=
    Function.hfunext rfl fun t t' ht => by
      cases ht
      refine (srcParam_heq n (isArrangement_endArr k) _ (srcPerm_spec n (isArrangement_endArr k))
        t).trans ?_
      rw [hsp]
      rfl
  have hexR := exists_restrictedPresentation_heq.{uF, uV} ψ ν hB hπB hσ hθ _ hR₁
  have hnum (t : Fin m → ℂ) (x) := RationalFamily.heq_num (κ := Fin m) hB
    (permutedShape_heq_of_heq hB hσ) hπB (permutedBlocks_heq_of_heq hB hπB hσ) hθ
    (permutedParameterFun_heq_of_heq hB hθ hσ) hexR.choose_spec.2 t (x₁ := x)
    (x₂ := inducedCast 𝕋 hB hπB (heq_apply_of_heq hB hθ t) x)
    (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).symm
  have hval (x) := RationalFamily.heq_value (κ := Fin m) hB
    (permutedShape_heq_of_heq hB hσ) hπB (permutedBlocks_heq_of_heq hB hπB hσ) hθ
    (permutedParameterFun_heq_of_heq hB hθ hσ) hexR.choose_spec.2 t₀ (x₁ := x)
    (x₂ := inducedCast 𝕋 hB hπB (heq_apply_of_heq hB hθ t₀) x)
    (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).symm
  have hreg : hexR.choose.IsRegularAt t₀ := by
    change hexR.choose.denAt t₀ ≠ 0
    rw [← (hnum t₀ 0).1, RationalFamily.denAt_affineRestrict]
    exact hP.choose_spec.2
  have hA := restrictedNormalizedValue_unique.{uF, uV} ψ ν hA₂
    ⟨hexR.choose, hexR.choose_spec.1, hreg, rfl⟩
  subst hA
  have hfac (f : induced 𝕋 (arrShape n (isArrangement_endArr k))
      (refinedBlocks 𝕋 (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
        (arrSourceOffsets n k (isArrangement_endArr k))) (arrCentre k t₀)) :=
    blockDiagonal_value_localImage.{uF, uV} ψ ν (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
      (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k)) hδ
      (fun g => Qi (endArr k)[g]) (fun g => hQi _) (fun g => hQv _) hP.choose hP.choose_spec.1
      (arrCentre k t₀) hP.choose_spec.2 f
  refine ⟨fun h => ?_, fun g => ?_⟩
  · let x := inducedCast 𝕋 hB.symm hπB.symm (heq_apply_of_heq hB.symm hθ.symm t₀) h
    have hx : HEq (inducedCast 𝕋 hB hπB (heq_apply_of_heq hB hθ t₀) x) h :=
      (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).trans (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _)
    obtain ⟨f, hf⟩ := (refinementSourceEquiv 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k))
      (refinedBlocks 𝕋 (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
        (arrSourceOffsets n k (isArrangement_endArr k)))
      (arrBlocks 𝕋 n k π (isArrangement_endArr k)) (arrSourceOffsets n k (isArrangement_endArr k))
      (arrCentre k t₀) (fun _ => Iso.refl _)).surjective x
    refine ⟨localImageQuotMap.{uF, uV} 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
      (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k))
      (fun g => Qi (endArr k)[g]) (arrCentre k t₀) f, ?_⟩
    have hv := hval x
    rw [RationalFamily.value_affineRestrict] at hv
    refine (heq_of_eq (congrArg _ (eq_of_heq hx.symm))).trans hv.symm |>.trans ?_
    rw [← hf]
    exact heq_of_eq (hfac f)
  · obtain ⟨f, rfl⟩ := localImageQuotMap_surjective.{uF, uV} 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
      (fun _ => Fin.revPerm) (arrSourceOffsets n k (isArrangement_endArr k))
      (fun g => Qi (endArr k)[g]) (arrCentre k t₀) g
    let x := refinementSourceEquiv 𝕋 (arrShape n (isArrangement_endArr k))
      (arrRefinement n (isArrangement_endArr k))
      (refinedBlocks 𝕋 (arrShape n (isArrangement_endArr k))
        (arrRefinement n (isArrangement_endArr k)) (arrBlocks 𝕋 n k π (isArrangement_endArr k))
        (arrSourceOffsets n k (isArrangement_endArr k)))
      (arrBlocks 𝕋 n k π (isArrangement_endArr k)) (arrSourceOffsets n k (isArrangement_endArr k))
      (arrCentre k t₀) (fun _ => Iso.refl _) f
    refine ⟨inducedCast 𝕋 hB hπB (heq_apply_of_heq hB hθ t₀) x, ?_⟩
    have hv := hval x
    rw [RationalFamily.value_affineRestrict] at hv
    exact hv.symm.trans (heq_of_eq (hfac f))

set_option maxHeartbeats 4000000 in
/-- Under the items invariant of the full segments, `N(w, ρ)` and `N(w w', π')` have the same
range at `t₀`. -/
theorem endRange_eq (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (t₀ : Fin m → ℂ)
    (hinv : SegmentRunInvariant.{uF, uV} ψ ν n k π Qi (isArrangement_endArr k) w'⁻¹ t₀
      (arrY n (isArrangement_endArr k) w'⁻¹) (arrY_spec n (isArrangement_endArr k) w'⁻¹))
    (A₂ : InducedMap 𝕋 (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀)))
      (permutedBlocks (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentReversal k) (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))))
      (permutedParameter (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentReversal k) (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀)))))
    (hA₂ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (segmentReversal k)
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))))
      (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) t₀ A₂)
    (A₃ : InducedMap 𝕋 (permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀))
      (permutedBlocks (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        segmentReversal k * w') (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (permutedParameter (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        segmentReversal k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀))))
    (hA₃ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (segmentShape n k) w'⁻¹)
        (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
          segmentReversal k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t₀ A₃) :
    (∀ f, ∃ h, ∀ g, inducedEval (A₂ h) g = inducedEval (A₃ f) g) ∧
      (∀ h, ∃ f, ∀ g, inducedEval (A₂ h) g = inducedEval (A₃ f) g) := by
  have e3 := endRange_value.{uF, uV} ψ ν n k π Qi w' t₀ hinv A₃ hA₃
  have e2 := endRange_reversal.{uF, uV} ψ ν n k π Qi w' hπ hQi hQv t₀ A₂ hA₂
  refine ⟨fun f => ?_, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := e3.1 f
    obtain ⟨h, hh⟩ := e2.2 g
    have he : A₂ h = A₃ f := eq_of_heq (hh.trans hg.symm)
    exact ⟨h, fun x => by rw [he]; rfl⟩
  · obtain ⟨g, hg⟩ := e2.1 h
    obtain ⟨f, hf⟩ := e3.2 g
    have he : A₂ h = A₃ f := eq_of_heq (hg.trans hf.symm)
    exact ⟨f, fun x => by rw [he]; rfl⟩

end RangeEnd

end Langlands.NormalizedIntertwining
