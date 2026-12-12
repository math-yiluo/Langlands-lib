import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.BaseChange.Unitary.SimilitudeIwahori
import Langlands.Group.GL.LeviCongruenceSubgroup
import Langlands.Group.GL.UpperCorrectionHaar

/-! # Diagonal congruence factorization for similitudes -/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Conductor Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm
  Langlands.Shimura Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

section MatrixFactors

variable {k : Type*} [Field k] {n : ℕ}

/-- The singleton Levi consists of the invertible diagonal matrices. -/
theorem mem_singletonLevi_iff_isDiag (x : GeneralLinear n k) :
    x ∈ (BlockShape.singletons n).leviSubgroup k ↔ Matrix.IsDiag x.val := by
  constructor
  · intro hx
    obtain ⟨d, hd⟩ := exists_diagonal_of_mem_singletons_leviSubgroup k hx
    rw [hd]
    exact Matrix.isDiag_diagonal _
  · intro hx
    obtain ⟨d, hd⟩ := exists_diagonalUnits_of_isDiag hx
    apply mem_singletons_leviSubgroup_of_diagonal k (t := d)
    rw [hd]
    rfl

/-- The opposite radical for the singleton blocks is the lower unitriangular group. -/
theorem singleton_opposite_eq_lower :
    (BlockShape.singletons n).oppositeUnipotentSubgroup k = lowerUnipotent n k := by
  ext x
  rw [BlockShape.mem_oppositeUnipotentSubgroup_iff, BlockShape.mem_oppositeParabolic_iff,
    mem_lowerUnipotent_iff]
  have hindex (i : Fin ((BlockShape.singletons n).length))
      (a : Fin ((BlockShape.singletons n).size i)) : (BlockShape.singletons n).index i a = i :=
    BlockShape.singletons_index i a
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨fun i j hij => by simpa only [hindex] using hl i j 0 0 hij,
      fun i => by simpa only [hindex, eq_self, ite_true] using hd i 0 0⟩
  · rintro ⟨hl, hd⟩
    exact ⟨fun i j a b hij => by rw [hindex, hindex]; exact hl i j hij,
      fun i a b => by
        have hab : a = b := Subsingleton.elim _ _
        rw [hindex, hindex, ite_eq_left hab]
        exact hd i⟩

private theorem diagonal_factors_unique
    {l m u l' m' u' : GeneralLinear n k}
    (hl : l ∈ lowerUnipotent n k) (hm : Matrix.IsDiag m.val) (hu : u ∈ upperUnipotent n k)
    (hl' : l' ∈ lowerUnipotent n k) (hm' : Matrix.IsDiag m'.val) (hu' : u' ∈ upperUnipotent n k)
    (he : l * m * u = l' * m' * u') : l = l' ∧ m = m' ∧ u = u' := by
  let B := BlockShape.singletons n
  let K : Subgroup (GeneralLinear n k) := ⊤
  have low {x : GeneralLinear n k} (h : x ∈ lowerUnipotent n k) : x ∈ B.iwahoriLower k K :=
    ⟨trivial, (singleton_opposite_eq_lower (k := k) (n := n)).symm ▸ h⟩
  have mid {x : GeneralLinear n k} (h : Matrix.IsDiag x.val) : x ∈ B.iwahoriLevi k K :=
    ⟨trivial, (mem_singletonLevi_iff_isDiag x).2 h⟩
  have up {x : GeneralLinear n k} (h : x ∈ upperUnipotent n k) : x ∈ B.iwahoriUpper k K :=
    ⟨trivial, (BlockShape.singletons_unipotentSubgroup k).symm ▸ h⟩
  have h := B.iwahoriProduct_injective k K (a₁ := (⟨l, low hl⟩, ⟨m, mid hm⟩, ⟨u, up hu⟩))
    (a₂ := (⟨l', low hl'⟩, ⟨m', mid hm'⟩, ⟨u', up hu'⟩)) (Subtype.ext he)
  exact ⟨congrArg (fun x => x.1.val) h, congrArg (fun x => x.2.1.val) h,
    congrArg (fun x => x.2.2.val) h⟩

end MatrixFactors

universe s z w

variable {S : Type s} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{z, w} S n)

theorem mem_oppositeRadical_iff_toPi (x : C.G) :
    x ∈ C.oppositeRadical ↔ C.toPi x ∈ piLower n C.unitary.B := by
  change C.linearMatrix x ∈ lowerUnipotent n C.M ↔ _
  rw [mem_lowerUnipotent_iff, Subgroup.mem_pi]
  constructor
  · rintro ⟨h, hd⟩ w _
    rw [mem_lowerUnipotent_iff]
    exact ⟨fun i j hij => congrFun (h i j hij) w, fun i => congrFun (hd i) w⟩
  · intro h
    refine ⟨fun i j hij => funext fun w => ?_, fun i => funext fun w => ?_⟩
    · exact ((mem_lowerUnipotent_iff _ _ _).1 (h w trivial)).1 i j hij
    · exact ((mem_lowerUnipotent_iff _ _ _).1 (h w trivial)).2 i

private theorem twistPi_isDiag {x : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hx : ∀ w, Matrix.IsDiag (x w).val) (w : C.unitary.W) :
    Matrix.IsDiag (C.twistPi x w).val := by
  intro i j hij
  rw [C.twistPi_entry]
  have hd := (mem_singletonLevi_iff_isDiag (x (C.unitary.bar w))).2 (hx _)
  have hi := (mem_singletonLevi_iff_isDiag ((x (C.unitary.bar w))⁻¹)).1 (inv_mem hd)
  rw [hi (fun h => hij (Fin.rev_injective h.symm)), map_zero]

private theorem scalarPi_isDiag (s : Sˣ) (w : C.unitary.W) :
    Matrix.IsDiag (MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) s) w).val := by
  intro i j hij
  change C.scalarMatrix (s : S) w i j = _
  rw [C.scalarMatrix_apply, ite_eq_right hij]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- A componentwise lower–diagonal–upper factorization descends to similitudes. -/
theorem exists_diagonalFactors
    (J : ∀ w, Subgroup (GeneralLinear n (C.unitary.B w)))
    (hJ : ∀ (w : C.unitary.W) (x : GeneralLinear n (C.unitary.B w)), x ∈ J w →
      ∃ l ∈ J w ⊓ lowerUnipotent n (C.unitary.B w), ∃ m ∈ J w, Matrix.IsDiag m.val ∧
        ∃ u ∈ J w ⊓ upperUnipotent n (C.unitary.B w), x = l * m * u)
    {g : C.G} (hg : ∀ w, C.toPi g w ∈ J w) :
    ∃ l ∈ C.oppositeRadical, (∀ w, C.toPi l w ∈ J w) ∧
      ∃ m ∈ C.T, (∀ w, C.toPi m w ∈ J w) ∧
        ∃ u ∈ C.N, (∀ w, C.toPi u w ∈ J w) ∧ g = l * m * u := by
  choose l hl m hm hd u hu he using fun w => hJ w (C.toPi g w) (hg w)
  have hl' : l ∈ piLower n C.unitary.B := (Subgroup.mem_pi _).2 fun w _ => (hl w).2
  have hu' : u ∈ piUpper n C.unitary.B := (Subgroup.mem_pi _).2 fun w _ => (hu w).2
  let c : ∀ w, GeneralLinear n (C.unitary.B w) :=
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier g)⁻¹)
  have hg' : C.toPi g = l * m * u := funext he
  have hθ : C.twistPi l * C.twistPi m * C.twistPi u = l * (c * m) * u := by
    rw [← map_mul, ← map_mul, ← hg', C.twistPi_toPi]
    change c * (C.toPi g) = _
    rw [hg', ← mul_assoc c, ← mul_assoc c]
    have hc : c * l = l * c := C.scalar_comm (C.multiplier g)⁻¹ l
    rw [hc, mul_assoc l]
  have hfixed (w : C.unitary.W) :
      C.twistPi l w = l w ∧ C.twistPi m w = (c * m) w ∧ C.twistPi u w = u w := by
    refine diagonal_factors_unique ((Subgroup.mem_pi _).1 (C.twistPi_mem_piLower hl') w trivial)
      (C.twistPi_isDiag hd w) ((Subgroup.mem_pi _).1 (C.twistPi_mem_piUpper hu') w trivial)
      (hl w).2 ?_ (hu w).2 (congrFun hθ w)
    exact (mem_singletonLevi_iff_isDiag _).1 (mul_mem
      ((mem_singletonLevi_iff_isDiag _).2 (C.scalarPi_isDiag (C.multiplier g)⁻¹ w))
      ((mem_singletonLevi_iff_isDiag _).2 (hd w)))
  have hone (x : ∀ w, GeneralLinear n (C.unitary.B w)) (h : C.twistPi x = x) :
      C.twistPi x = MulEquiv.piUnits
        (AlgebraInvolution.scalarUnits (A := C.unitary.R) (1 : Sˣ)⁻¹) * x := by
    rw [h, inv_one, map_one, map_one, one_mul]
  let lG : C.G := ⟨(MulEquiv.piUnits.symm l, 1), C.mem_similitudes_of_twistPi
    (hone l (funext fun w => (hfixed w).1))⟩
  let mG : C.G := ⟨(MulEquiv.piUnits.symm m, C.multiplier g),
    C.mem_similitudes_of_twistPi (funext fun w => (hfixed w).2.1)⟩
  let uG : C.G := ⟨(MulEquiv.piUnits.symm u, 1), C.mem_similitudes_of_twistPi
    (hone u (funext fun w => (hfixed w).2.2))⟩
  have el : C.toPi lG = l := by
    change MulEquiv.piUnits (MulEquiv.piUnits.symm l) = l
    exact MulEquiv.apply_symm_apply _ _
  have em : C.toPi mG = m := by
    change MulEquiv.piUnits (MulEquiv.piUnits.symm m) = m
    exact MulEquiv.apply_symm_apply _ _
  have eu : C.toPi uG = u := by
    change MulEquiv.piUnits (MulEquiv.piUnits.symm u) = u
    exact MulEquiv.apply_symm_apply _ _
  refine ⟨lG, (C.mem_oppositeRadical_iff_toPi _).2 (el ▸ hl'), by rw [el]; exact fun w => (hl w).1,
    mG, (C.mem_T_iff_toPi _).2 (em ▸ hd), em ▸ hm,
    uG, (C.mem_N_iff_toPi_mem_piUpper _).2 (eu ▸ hu'), by rw [eu]; exact fun w => (hu w).1, ?_⟩
  apply C.isClosedEmbedding_toPi.injective
  rw [map_mul, map_mul, el, em, eu]
  exact hg'

section Levels

variable {d : ℕ} (D : SimilitudeModel.{z, w} S (d + 1))

/-- The principal congruence level in all coefficient components. -/
def productPrincipalLevel (a : ℕ) : Subgroup D.G :=
  (Subgroup.pi Set.univ (fun w => principalLevelSubgroup (D.unitary.B w) d a)).comap D.toPi

/-- The level that reduces to the diagonal in each coefficient component. -/
def diagonalCongruence : Subgroup D.G :=
  (Subgroup.pi Set.univ (fun w =>
    (BlockShape.singletons (d + 1)).leviCongruenceSubgroup (D.unitary.B w))).comap D.toPi

omit [IsTopologicalRing S] [T2Space S] in
theorem mem_principalLevel (a : ℕ) (g : D.G) :
    g ∈ D.productPrincipalLevel a ↔
      ∀ w, D.toPi g w ∈ principalLevelSubgroup (D.unitary.B w) d a := by
  simp [productPrincipalLevel, Subgroup.mem_pi]

omit [IsTopologicalRing S] [T2Space S] in
theorem mem_diagonalCongruence (g : D.G) :
    g ∈ D.diagonalCongruence ↔
      ∀ w, D.toPi g w ∈ (BlockShape.singletons (d + 1)).leviCongruenceSubgroup (D.unitary.B w) := by
  simp [diagonalCongruence, Subgroup.mem_pi]

theorem principalLevel_zero : D.productPrincipalLevel 0 = D.K.subgroup := by
  ext g
  rw [D.mem_principalLevel, D.mem_K_iff_integral]
  simp only [principalLevelSubgroup_zero, mem_integralSubgroup]
  exact ⟨fun h => ⟨fun w => (h w).1, fun w => (h w).2⟩,
    fun h w => ⟨h.1 w, h.2 w⟩⟩

omit [IsTopologicalRing S] [T2Space S] in
theorem productPrincipalLevel_antitone : Antitone D.productPrincipalLevel := by
  intro a b hab g hg
  exact (D.mem_principalLevel _ _).2 fun w =>
    principalLevelSubgroup_antitone (D.unitary.B w) d hab ((D.mem_principalLevel _ _).1 hg w)

omit [IsTopologicalRing S] [T2Space S] in
theorem principalLevel_one_le_diagonalCongruence : D.productPrincipalLevel 1 ≤ D.diagonalCongruence := by
  intro g hg
  exact (D.mem_diagonalCongruence _).2 fun w =>
    BlockShape.principalLevel_le_leviCongruenceSubgroup (D.unitary.B w) _
      ((D.mem_principalLevel _ _).1 hg w)

theorem diagonalCongruence_le_K : D.diagonalCongruence ≤ D.K.subgroup := by
  rw [← D.principalLevel_zero]
  intro g hg
  exact (D.mem_principalLevel _ _).2 fun w =>
    BlockShape.leviCongruenceSubgroup_le_integral (D.unitary.B w) _
      ((D.mem_diagonalCongruence _).1 hg w)

theorem K_le_normalizer_principalLevel (a : ℕ) :
    D.K.subgroup ≤ Subgroup.normalizer (D.productPrincipalLevel a : Set D.G) := by
  intro g hg
  have h := (D.mem_principalLevel 0 g).1 (D.principalLevel_zero.symm ▸ hg)
  have hn (w : D.unitary.W) := Subgroup.mem_normalizer_iff.1
    (BlockShape.integral_le_normalizer_principalLevel (D.unitary.B w) a (h w))
  refine Subgroup.mem_normalizer_iff.2 fun x => ?_
  rw [D.mem_principalLevel, D.mem_principalLevel]
  simpa only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using
    (forall_congr' fun w => hn w (D.toPi x w))

theorem diagonalCongruence_inf_torus : D.diagonalCongruence ⊓ D.T = D.K.subgroup ⊓ D.T := by
  refine le_antisymm (inf_le_inf_right _ D.diagonalCongruence_le_K) ?_
  rintro g ⟨hg, ht⟩
  refine ⟨(D.mem_diagonalCongruence g).2 fun w => ?_, ht⟩
  have h0 := (D.mem_principalLevel 0 g).1 (D.principalLevel_zero.symm ▸ hg) w
  have hd := (mem_singletonLevi_iff_isDiag _).2 ((D.mem_T_iff_toPi g).1 ht w)
  let B := BlockShape.singletons (d + 1)
  have h : D.toPi g w ∈ principalLevelSubgroup (D.unitary.B w) d 0 ⊓ B.leviSubgroup (D.unitary.B w) :=
    ⟨h0, hd⟩
  exact (show _ ≤ B.leviCongruenceSubgroup (D.unitary.B w) from le_sup_left) h

omit [IsTopologicalRing S] [T2Space S] in
theorem diagonalCongruence_inf_upper :
    D.diagonalCongruence ⊓ D.N = D.productPrincipalLevel 1 ⊓ D.N := by
  refine le_antisymm ?_ (inf_le_inf_right _ D.principalLevel_one_le_diagonalCongruence)
  rintro g ⟨hg, hu⟩
  refine ⟨(D.mem_principalLevel 1 g).2 fun w => ?_, hu⟩
  have hb := (Subgroup.mem_pi _).1 ((D.mem_N_iff_toPi_mem_piUpper g).1 hu) w trivial
  rw [← BlockShape.singletons_unipotentSubgroup] at hb
  let B := BlockShape.singletons (d + 1)
  have h : D.toPi g w ∈ B.leviCongruenceSubgroup (D.unitary.B w) ⊓
      B.unipotentSubgroup (D.unitary.B w) := ⟨(D.mem_diagonalCongruence g).1 hg w, hb⟩
  rw [BlockShape.leviCongruenceSubgroup_inf_upper] at h
  exact h.1

omit [IsTopologicalRing S] [T2Space S] in
theorem diagonalCongruence_inf_lower :
    D.diagonalCongruence ⊓ D.oppositeRadical = D.productPrincipalLevel 1 ⊓ D.oppositeRadical := by
  refine le_antisymm ?_ (inf_le_inf_right _ D.principalLevel_one_le_diagonalCongruence)
  rintro g ⟨hg, hl⟩
  refine ⟨(D.mem_principalLevel 1 g).2 fun w => ?_, hl⟩
  have hb := (Subgroup.mem_pi _).1 ((D.mem_oppositeRadical_iff_toPi g).1 hl) w trivial
  rw [← singleton_opposite_eq_lower] at hb
  let B := BlockShape.singletons (d + 1)
  have h : D.toPi g w ∈ B.leviCongruenceSubgroup (D.unitary.B w) ⊓
      B.oppositeUnipotentSubgroup (D.unitary.B w) := ⟨(D.mem_diagonalCongruence g).1 hg w, hb⟩
  rw [BlockShape.leviCongruenceSubgroup_inf_lower] at h
  exact h.1

theorem isOpen_productPrincipalLevel (a : ℕ) : IsOpen (D.productPrincipalLevel a : Set D.G) :=
  (isOpen_set_pi Set.finite_univ (fun w _ => (principalLevelOpenSubgroup (D.unitary.B w) d a).isOpen)).preimage
    D.isClosedEmbedding_toPi.continuous

theorem isOpen_diagonalCongruence : IsOpen (D.diagonalCongruence : Set D.G) :=
  Subgroup.isOpen_mono D.principalLevel_one_le_diagonalCongruence (D.isOpen_productPrincipalLevel 1)

/-- The levels starting at the diagonal reduction, followed by principal congruences. -/
def diagonalFiltration : ℕ → Subgroup D.G
  | 0 => D.diagonalCongruence
  | a + 1 => D.productPrincipalLevel (a + 1)

theorem exists_diagonalFiltration_factors (j : ℕ) {g : D.G} (hg : g ∈ D.diagonalFiltration j) :
    ∃ l ∈ D.diagonalFiltration j ⊓ D.oppositeRadical, ∃ m ∈ D.diagonalFiltration j ⊓ D.T,
      ∃ u ∈ D.diagonalFiltration j ⊓ D.N, g = l * m * u := by
  let B := BlockShape.singletons (d + 1)
  let J (w : D.unitary.W) : Subgroup (GeneralLinear (d + 1) (D.unitary.B w)) :=
    match j with
    | 0 => B.leviCongruenceSubgroup (D.unitary.B w)
    | a + 1 => principalLevelSubgroup (D.unitary.B w) d (a + 1)
  have hj (g : D.G) : g ∈ D.diagonalFiltration j ↔ ∀ w, D.toPi g w ∈ J w := by
    cases j
    · exact D.mem_diagonalCongruence g
    · exact D.mem_principalLevel _ g
  have hJ (w : D.unitary.W) (x : GeneralLinear (d + 1) (D.unitary.B w)) (hx : x ∈ J w) :
      ∃ l ∈ J w ⊓ lowerUnipotent (d + 1) (D.unitary.B w),
        ∃ m ∈ J w, Matrix.IsDiag m.val ∧
          ∃ u ∈ J w ⊓ upperUnipotent (d + 1) (D.unitary.B w), x = l * m * u := by
    have hf :
        ∃ l ∈ J w ⊓ B.oppositeUnipotentSubgroup (D.unitary.B w),
          ∃ m ∈ J w ⊓ B.leviSubgroup (D.unitary.B w),
            ∃ u ∈ J w ⊓ B.unipotentSubgroup (D.unitary.B w), x = l * m * u := by
      cases j with
      | zero => exact B.exists_leviCongruence_factor (D.unitary.B w) hx
      | succ a => exact B.exists_principalLevel_factor (D.unitary.B w) (a + 1) a.succ_pos hx
    obtain ⟨l, hl, m, hm, u, hu, he⟩ := hf
    change l ∈ J w ⊓ (BlockShape.singletons (d + 1)).oppositeUnipotentSubgroup _ at hl
    change u ∈ J w ⊓ (BlockShape.singletons (d + 1)).unipotentSubgroup _ at hu
    rw [singleton_opposite_eq_lower] at hl
    rw [BlockShape.singletons_unipotentSubgroup] at hu
    exact ⟨l, hl, m, hm.1, (mem_singletonLevi_iff_isDiag _).1 hm.2, u, hu, he⟩
  obtain ⟨l, hl, hl', m, hm, hm', u, hu, hu', he⟩ :=
    D.exists_diagonalFactors J hJ ((hj g).1 hg)
  exact ⟨l, ⟨(hj l).2 hl', hl⟩, m, ⟨(hj m).2 hm', hm⟩, u, ⟨(hj u).2 hu', hu⟩, he⟩

theorem exists_pos_principalLevel_subset {U : Set D.G} (hU : U ∈ 𝓝 (1 : D.G)) :
    ∃ a : ℕ, 0 < a ∧ (D.productPrincipalLevel a : Set D.G) ⊆ U := by
  classical
  let : Fintype D.unitary.W := Fintype.ofFinite _
  rw [D.isClosedEmbedding_toPi.isEmbedding.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.1 hU
  rw [map_one, nhds_pi] at hV
  obtain ⟨I, -, W, hW, hWV⟩ := Filter.mem_pi.1 hV
  choose a ha hsub using fun w => exists_pos_principalLevelOpenSubgroup_subset (D.unitary.B w) d (hW w)
  let b := max 1 (Finset.univ.sup a)
  refine ⟨b, lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun g hg => hVU (hWV ?_)⟩
  intro w _
  apply hsub w
  apply principalLevelSubgroup_antitone (D.unitary.B w) d ?_ ((D.mem_principalLevel b g).1 hg w)
  exact (Finset.le_sup (f := a) (Finset.mem_univ w)).trans (le_max_right _ _)

end Levels

end Langlands.BaseChange.Unitary.SimilitudeModel
