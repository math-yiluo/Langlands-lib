import Langlands.Endoscopy.Tempered.EvenNilContractionStatement
import Langlands.Endoscopy.Tempered.GradedContractionProof
import Langlands.Endoscopy.Tempered.EvenNilConvergenceProof
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Contraction through the split torus in even special orthogonal type -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix Tempered Generic MatrixModel MatrixModel.Comparison EvenCompact
open Filter ValuativeRel
open scoped _root_.Matrix _root_.Topology

namespace NilContraction
variable {F : Type} [Field F] {m : ℕ} {d : Fˣ}

private theorem det_scale {N : ℕ} (p : Fˣ) (b : Fin N → ℤ)
    (hb : ∀ i, b i.rev = -b i) : (weightDiagonal F p b).det = 1 := by
  have hz : ∑ i, b i = 0 := by
    have h : ∑ i, -b i = ∑ i, b i :=
      Fintype.sum_equiv Fin.revPerm _ _ fun i => (hb i).symm
    rw [Finset.sum_neg_distrib] at h
    omega
  have prod (s : Finset (Fin N)) :
      ∏ i ∈ s, (p : F) ^ b i = (p : F) ^ (∑ i ∈ s, b i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (Units.ne_zero p)]
  rw [weightDiagonal, det_diagonal]
  change ∏ i, (p : F) ^ b i = 1
  rw [prod, hz, zpow_zero]

private theorem preserves {A : Matrix (Index m) (Index m) F}
    (h : ∀ x y, (A *ᵥ x) ⬝ᵥ gram m d *ᵥ (A *ᵥ y) = x ⬝ᵥ gram m d *ᵥ y) :
    Aᵀ * gram m d * A = gram m d := by
  have hh (x y : Space m F) : x ⬝ᵥ (Aᵀ * gram m d * A) *ᵥ y = x ⬝ᵥ gram m d *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, h]
  ext i j
  simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using
    hh (Pi.single i 1) (Pi.single j 1)

variable {H : Type} [Group H] {r : ℕ} {τ : _root_.RingInvo F} {ε : ℤˣ}

private theorem lift (B : IsotropicFlagCoordinates H F (SplitBC.size .sp (m+1)) r τ ε)
    (T : Space m F ≃ₗ[F] (Coord m → F))
    (C : Matrix (Index m) (Index m) F ≃ₐ[F] Matrix (Coord m) (Coord m) F)
    (hv : ∀ A v, T (A *ᵥ v) = C A *ᵥ T v)
    (hf : ∀ x y, B.B (T x) (T y) = x ⬝ᵥ gram m d *ᵥ y)
    (hc : ∀ A, (C A).det = A.det) (p : Fˣ) (b : Coord m → ℤ)
    (hb : ∀ i, b i.rev = -b i)
    (hs : ∀ x y, B.B (weightDiagonal F p b *ᵥ x) (weightDiagonal F p b *ᵥ y) = B.B x y)
    (k : H) :
    ∃ g : evenPoints m d, (B.ρ k).val * C g.val.val = weightDiagonal F p b * (B.ρ k).val := by
  let D := weightDiagonal F p b
  let U := B.ρ k
  let A := C.symm ((U⁻¹).val * D * U.val)
  have he : C A = (U⁻¹).val * D * U.val := C.apply_symm_apply _
  have hd : A.det = 1 := by rw [← hc, he, det_units_conj', det_scale p b hb]
  have hu : IsUnit A := (isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)
  have hmul : U.val * C A = D * U.val := by
    rw [he, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨⟨hu.unit, ?_, hd⟩, hmul⟩
  change Aᵀ * gram m d * A = gram m d
  apply preserves
  intro x y
  have hT (v : Space m F) : (B.ρ k).val *ᵥ T (A *ᵥ v) = D *ᵥ (U.val *ᵥ T v) := by
    rw [hv, mulVec_mulVec, mulVec_mulVec, hmul]
  rw [← hf, ← B.invariant k, hT, hT, hs, B.invariant, hf]

private theorem scale_pair (p : Fˣ) (b : Coord m → ℤ) (hb : ∀ i, b i.rev = -b i)
    (x y : Coord m → F) (i : Coord m) :
    (weightDiagonal F p b *ᵥ x) i * (weightDiagonal F p b *ᵥ y) i.rev = x i * y i.rev := by
  rw [weightDiagonal, mulVec_diagonal, mulVec_diagonal, hb, _root_.zpow_neg, mul_mul_mul_comm,
    ← map_mul, mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero p)), map_one, one_mul]

private theorem gram_iso [NeZero (2 : F)] (p : Fˣ) (b : Coord m → ℤ) (hb : ∀ i, b i.rev = -b i)
    (hm : ∀ i, m ≤ i.val → m ≤ i.rev.val → b i = 0) (x y : Coord m → F) :
    gramForm m d (weightDiagonal F p b *ᵥ x) (weightDiagonal F p b *ᵥ y) =
      gramForm m d x y := by
  have hpair (u v : Coord m → F) :
      halfPair m (weightDiagonal F p b *ᵥ u) (weightDiagonal F p b *ᵥ v) = halfPair m u v := by
    simp only [halfPair, scale_pair p b hb]
  have h := hm (mid m) le_rfl (by rw [rev_mid, val_mid']; omega)
  have h' := hm (mid' m) (by rw [val_mid']; omega) (by rw [rev_mid', val_mid])
  rw [gramForm_eq, gramForm_eq, hpair, hpair]
  simp only [weightDiagonal, mulVec_diagonal, h, h', zpow_zero, map_one, one_mul]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private def planeOrder (m : ℕ) (d : Fˣ) (hd : ∀ a : F, a ^ 2 ≠ d.val) :
    Subring (Matrix (Coord m) (Coord m) F) where
  __ := normEndomorphisms m d.val hd
  zero_mem' v _ := by rw [zero_mulVec]; exact (normVectors m d.val hd).zero_mem
  add_mem' {A B} ha hb v hv := by
    rw [add_mulVec]
    exact (normVectors m d.val hd).add_mem (ha v hv) (hb v hv)
  neg_mem' {A} ha v hv := by
    rw [neg_mulVec]
    exact (normVectors m d.val hd).neg_mem (ha v hv)

private theorem plane_projector (hd : ∀ a : F, a ^ 2 ≠ d.val) (b : Coord m → ℤ)
    (hm : ∀ i, m ≤ i.val → m ≤ i.rev.val → b i = 0) (t : ℤ) :
    degreeProjector F b t ∈ planeOrder m d hd := by
  intro v hv
  refine ⟨fun i h h' => ?_, ?_⟩
  · rw [degreeProjector, mulVec_diagonal]
    split
    · rw [one_mul]; exact hv.1 i h h'
    · rw [zero_mul]; exact (valuation F).integer.zero_mem
  · have h := hm (mid m) le_rfl (by rw [rev_mid, val_mid']; omega)
    have h' := hm (mid' m) (by rw [val_mid']; omega) (by rw [rev_mid', val_mid])
    simp only [degreeProjector, mulVec_diagonal, h, h']
    split
    · rw [one_mul, one_mul]; exact hv.2
    · rw [zero_mul, zero_mul]; exact normPlane.zero_mem _

private theorem integral (p : Fˣ)
    (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0)) :
    (p : F) ∈ (valuation F).integer := by
  have ho : IsOpen ((valuation F).integer : Set F) := (valuation F).isOpen_integer
  obtain ⟨n, hn, hx⟩ := ((eventually_gt_atTop 0).and
    (hp.eventually (ho.mem_nhds (Subring.zero_mem _)))).exists
  change valuation F ((p : F) ^ n) ≤ 1 at hx
  rw [map_pow] at hx
  exact le_of_not_gt fun h => (one_lt_pow₀ h hn.ne').not_ge hx

variable [CharZero F]

private def HasLattice (m : ℕ) (d : Fˣ) : Prop :=
  let G := evenPoints m d
  let Y := lieSpace m d
  letI := evenAdjoint m d
  ∃ L : AddSubgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
    ∀ p : Fˣ, Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
      ∀ x : Y, x ∈ L → IsNilpotent x.val →
        ∃ g : G, p⁻¹ • g • x ∈ L ∧
          ∀ s : Y, s ∈ L → ∃ u y : Y, u - g⁻¹ • s ∈ L ∧
            u.val = y.val * x.val - x.val * y.val

set_option maxHeartbeats 1200000 in
private theorem fromAxes (B : IsotropicFlagCoordinates H F (SplitBC.size .sp (m+1)) r τ ε)
    (K : Subgroup H) (T : Space m F ≃ₗ[F] (Coord m → F))
    (C : Matrix (Index m) (Index m) F ≃ₐ[F] Matrix (Coord m) (Coord m) F)
    (M : Subring (Matrix (Coord m) (Coord m) F))
    (hv : ∀ A v, T (A *ᵥ v) = C A *ᵥ T v)
    (hf : ∀ x y, B.B (T x) (T y) = x ⬝ᵥ gram m d *ᵥ y)
    (hc : ∀ A, (C A).det = A.det)
    (hk : B.ReducesLines K) (hnd : B.B.Nondegenerate)
    (hm : ∀ z : Coord m → F, B.B z z = 0 →
      (∀ j : Coord m, j.val < r → z j = 0 ∧ z j.rev = 0) → z = 0)
    (hopen : IsOpen (M : Set (Matrix (Coord m) (Coord m) F)))
    (hcomp : IsCompact (M : Set (Matrix (Coord m) (Coord m) F)))
    (hM : ∀ a ∈ (valuation F).integer, ∀ z ∈ M, a • z ∈ M)
    (hK : ∀ k : K, (B.ρ k.val).val ∈ M)
    (hd : ∀ b : Coord m → ℤ, (∀ i, b i.rev = -b i) →
      (∀ i, r ≤ i.val → r ≤ i.rev.val → b i = 0) →
      (∀ t, degreeProjector F b t ∈ M) ∧ ∀ (p : Fˣ) x y,
        B.B (weightDiagonal F p b *ᵥ x) (weightDiagonal F p b *ᵥ y) = B.B x y) :
    HasLattice m d := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := evenAdjoint m d
  let Y := lieSpace m d
  let J := C.toLinearMap.comp Y.subtype
  let L := M.toAddSubgroup.comap J.toAddMonoidHom
  have hiJ : Function.Injective J := C.injective.comp Y.subtype_injective
  have emb := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hiJ)
  refine ⟨L, hopen.preimage emb.continuous, emb.isCompact_preimage hcomp, ?_⟩
  intro p hp x hx hn
  have hinj : Function.Injective fun j : ℤ => (p : F) ^ j := by
    have h := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp
    intro i j hij
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr (Units.ne_zero p)) h).injective
    simpa only [norm_zpow] using congrArg norm hij
  obtain ⟨h, hh, -, ht, hi, hr, ho, hp'⟩ := skewGrading (gram m d) x.val
    (EvenLowerRank.gram_unit m d) (.inl (EvenLowerRank.gram_symm m d)) hn x.property
  let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : F)
  obtain ⟨-, hlift⟩ := weightFiltration h x.val Y (NilConvergence.comm h hh)
    NilConvergence.nondegenerate ht hp'
  refine gradedContraction (evenPoints m d) Y B K T C M p (fun _ _ => rfl) hv hk hnd hm
    hinj (hM _ (integral p hp)) hK ?_ W ht hi ?_ x hx ?_ ?_
  · intro b hb hmid
    obtain ⟨hproj, hiso⟩ := hd b hb hmid
    exact ⟨hproj, fun k => lift B T C hv hf hc p b hb (hiso p) k.val⟩
  · intro i j hij u hu v hv'
    exact (hf u v).trans (ho i j hij u hu v hv')
  · intro a
    change gradeAtLeast W a ≤ (gradeAtLeast W (a + 2)).comap x.val.mulVecLin
    refine iSup_le fun i v hv' => ?_
    exact (le_iSup (fun j : {j : ℤ // a + 2 ≤ j} => W j.val)
      ⟨i.val + 2, add_le_add_left i.property _⟩) (hr i.val v hv')
  · intro z hpos
    obtain ⟨y, hy, -, heq⟩ := hlift 1 (by decide) z.val z.property hpos
    exact ⟨⟨y,hy⟩,heq⟩

private theorem nonsplit (m : ℕ) (d : Fˣ) (hd : ∀ a : F, a ^ 2 ≠ d.val) :
    HasLattice m d := by
  refine fromAxes (flagCoordinates m d) _ (transport m F)
    (reindexAlgEquiv F F (coordEquiv m)) (planeOrder m d hd) reindex_mul reindex_form
    (det_reindexAlgEquiv F F _) (reducesLines hd) anisotropic_nondeg
    (anisotropic_middle hd) (isOpen_normEndomorphisms d.val hd)
    (isCompact_normEndomorphisms d.val hd) ?_ (fun k => k.property.1) ?_
  · intro a ha z hz v hv
    rw [smul_mulVec]
    exact smul_mem_normVectors hd ha (hz v hv)
  · intro b hb hm
    exact ⟨plane_projector hd b hm, fun p => gram_iso p b hb hm⟩

set_option maxHeartbeats 800000 in
private theorem split (m : ℕ) (d : Fˣ) (s : {s : F // s ^ 2 = d.val}) :
    HasLattice m d := by
  let A := wingBasis m s.val (wing_ne_zero s)
  let T := (transport m F).trans (GeneralLinearGroup.toLin A⁻¹).toLinearEquiv
  let R := reindexAlgEquiv F F (coordEquiv m)
  let J : Matrix (Coord m) (Coord m) F ≃ₐ[F] Matrix (Coord m) (Coord m) F :=
    MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct A⁻¹)
  let C := R.trans J
  let O := (valuation F).integer
  have ho : IsOpen (O : Set F) := (valuation F).isOpen_integer
  have hc : IsCompact (O : Set F) := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have hT (v : Space m F) : T v = (A⁻¹).val *ᵥ transport m F v := rfl
  have hC (X : Matrix (Index m) (Index m) F) : C X = (A⁻¹).val * R X * A.val := by
    change (A⁻¹).val * R X * ((A⁻¹)⁻¹).val = _
    rw [inv_inv]
  refine fromAxes (axes m F) _ T C (O.matrix (n := Coord m)) ?_ ?_ ?_
    (hyperbolic_reduce (valuation F)) hyperbolic_nondeg (fun z _ => hyperbolic_middle z)
    ho.matrix hc.matrix ?_ (fun k => k.property.1) ?_
  · intro X v
    rw [hT, hC, hT, reindex_mul, mulVec_mulVec, mulVec_mulVec, mul_assoc _ A.val,
      Units.mul_inv, mul_one]
    rfl
  · intro x y
    exact (wing_form s (transport m F x) (transport m F y)).trans (reindex_form x y)
  · intro X
    rw [hC, det_units_conj']
    exact det_reindexAlgEquiv F F _ _
  · intro a ha z hz i j
    exact O.mul_mem ha (hz i j)
  · intro b hb _
    constructor
    · intro t i j
      by_cases hij : i = j
      · subst j
        rw [degreeProjector, diagonal_apply_eq]
        split
        · exact O.one_mem
        · exact O.zero_mem
      · rw [degreeProjector, diagonal_apply_ne _ hij]
        exact O.zero_mem
    · intro p x y
      change splitForm F m _ _ = splitForm F m x y
      rw [splitForm_apply, splitForm_apply]
      exact Finset.sum_congr rfl fun i _ => scale_pair p b hb x y i

end NilContraction

theorem evenNilContraction : EvenNilContractionStatement := by
  intro F _ _ _ _ _ m d
  by_cases hs : ∃ s : F, s ^ 2 = d.val
  · exact NilContraction.split m d ⟨hs.choose, hs.choose_spec⟩
  · exact NilContraction.nonsplit m d (not_exists.mp hs)

end Langlands.Endoscopy.EvenOrthogonal
