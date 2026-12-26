import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanResidualPlane
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof

/-! # Archimedean even orthogonal Levi subgroups as products

For cuts `c : EvenOrthogonal.Cuts m`, the Levi subgroup of the standard flag pair of `SO_{2m+2}`
over `ℝ` or `ℂ` with the labels `cutLabel .sp c.widen` is
`∏_k GL_{width k} × SO_{2(m - c.last) + 2}`, the residual group having the same form
(`specialFlag_leviSubgroup`, `evenLeviEquiv`). Its irreducible unitary Hilbert representations
are completed tensor products of irreducible unitary representations of the factors
(`specialReal_exists_isHilbertBlockModel`, `specialComplex_exists_isHilbertBlockModel`). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel SplitBC

section EvenMatrix

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

theorem size_residual : size .sp (m - c.last + 1) = size .sp (m + 1 - c.widen.last) := by
  have := SplitBC.last_le c
  simp only [size, EvenOrthogonal.Cuts.last_widen]
  omega

/-- The coordinates of the residual even orthogonal group among the middle coordinates. -/
def resCoord : EvenOrthogonal.MatrixModel.Coord (m - c.last) ≃ Index .sp (m + 1 - c.widen.last) :=
  finCongr (size_residual c)

theorem resCoord_val (x : EvenOrthogonal.MatrixModel.Coord (m - c.last)) :
    (resCoord c x : ℕ) = x := rfl

variable (K : Type*) [Field K]

/-- The residual group in the middle coordinates of the Levi decomposition. -/
def resEquiv : GeneralLinear (size .sp (m - c.last + 1)) K ≃*
    GeneralLinear (size .sp (m + 1 - c.widen.last)) K :=
  Units.mapEquiv (Matrix.reindexAlgEquiv K K (resCoord c)).toRingEquiv.toMulEquiv

theorem continuous_resEquiv [TopologicalSpace K] : Continuous (resEquiv c K) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_reindex _ _, Units.continuous_coe_inv.matrix_reindex _ _⟩

theorem continuous_resEquiv_symm [TopologicalSpace K] : Continuous (resEquiv c K).symm := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · change Continuous fun x : GeneralLinear (size .sp (m + 1 - c.widen.last)) K =>
      Matrix.reindex (resCoord c).symm (resCoord c).symm
        (x : Matrix (Index .sp (m + 1 - c.widen.last)) (Index .sp (m + 1 - c.widen.last)) K)
    exact Units.continuous_val.matrix_reindex _ _
  · change Continuous fun x : GeneralLinear (size .sp (m + 1 - c.widen.last)) K =>
      Matrix.reindex (resCoord c).symm (resCoord c).symm
        ((x⁻¹ : GeneralLinear (size .sp (m + 1 - c.widen.last)) K) :
          Matrix (Index .sp (m + 1 - c.widen.last)) (Index .sp (m + 1 - c.widen.last)) K)
    exact Units.continuous_coe_inv.matrix_reindex _ _

variable {K}

theorem resEquiv_apply (h : GeneralLinear (size .sp (m - c.last + 1)) K)
    (x y : Index .sp (m + 1 - c.widen.last)) :
    (resEquiv c K h : Matrix (Index .sp (m + 1 - c.widen.last))
      (Index .sp (m + 1 - c.widen.last)) K) x y =
      (h : Matrix (EvenOrthogonal.MatrixModel.Coord (m - c.last))
        (EvenOrthogonal.MatrixModel.Coord (m - c.last)) K) ((resCoord c).symm x)
        ((resCoord c).symm y) := rfl

/-- The even permutation in the coordinates of the Levi decomposition. -/
def evenSwap (split : Bool) : LeviBlocks.Coord .sp c.widen → LeviBlocks.Coord .sp c.widen
  | .inl s => .inr (.inr s)
  | .inr (.inl x) => .inr (.inl (resCoord c (evenPerm (m - c.last) split ((resCoord c).symm x))))
  | .inr (.inr s) => .inl s

theorem val_pairPerm (k : ℕ) (y : EvenOrthogonal.MatrixModel.Coord k) :
    ((pairPerm k y : EvenOrthogonal.MatrixModel.Coord k) : ℕ) =
      if (y : ℕ) = k ∨ (y : ℕ) = k + 1 then (y : ℕ) else 2 * k + 1 - (y : ℕ) := by
  by_cases h : y = mid k
  · subst h
    rw [pairPerm_mid]
    simp [val_mid]
  by_cases h' : y = mid' k
  · subst h'
    rw [pairPerm_mid']
    simp [val_mid']
  rw [pairPerm_of_ne h h', Fin.val_rev]
  have h1 : (y : ℕ) ≠ k := fun e => h (Fin.ext e)
  have h2 : (y : ℕ) ≠ k + 1 := fun e => h' (Fin.ext e)
  have hy := y.isLt
  simp only [size] at hy ⊢
  simp only [h1, h2, or_self, ite_false]
  omega

theorem evenPerm_cellPos (split : Bool) (u : LeviBlocks.Coord .sp c.widen) :
    evenPerm m split (LeviBlocks.cellPos c.widen u) =
      LeviBlocks.cellPos c.widen (evenSwap c split u) := by
  have hl := SplitBC.last_le c
  rcases u with s | x | s
  · have hb := LeviBlocks.blockPos_lt_last (b := .sp) c.widen s.1 s.2
    rw [EvenOrthogonal.Cuts.last_widen] at hb
    cases split
    · apply pairPerm_of_ne
      · intro he
        have := congrArg Fin.val he
        change (SplitBC.blockPos .sp c.widen s.1 s.2 : ℕ) = m at this
        omega
      · intro he
        have := congrArg Fin.val he
        change (SplitBC.blockPos .sp c.widen s.1 s.2 : ℕ) = m + 1 at this
        omega
    · rfl
  · have hx := x.isLt
    have hv : ((resCoord c).symm x : ℕ) = x := rfl
    have hw : c.widen.last = c.last := rfl
    cases split
    · apply Fin.ext
      change ((pairPerm m (SplitBC.middlePos .sp c.widen x) : Coord m) : ℕ) =
        c.widen.last + ((pairPerm (m - c.last) ((resCoord c).symm x) : Coord (m - c.last)) : ℕ)
      rw [val_pairPerm, val_pairPerm, LeviBlocks.middlePos_val, hv]
      simp only [size] at hx
      split_ifs <;> omega
    · apply Fin.ext
      change (((SplitBC.middlePos .sp c.widen x).rev : Coord m) : ℕ) =
        c.widen.last + ((((resCoord c).symm x).rev : Coord (m - c.last)) : ℕ)
      rw [Fin.val_rev, Fin.val_rev, LeviBlocks.middlePos_val, hv]
      simp only [size] at hx ⊢
      omega
  · have hb := LeviBlocks.blockPos_lt_last (b := .sp) c.widen s.1 s.2
    rw [EvenOrthogonal.Cuts.last_widen] at hb
    cases split
    · change pairPerm m (SplitBC.blockPos .sp c.widen s.1 s.2).rev = _
      rw [pairPerm_of_ne, Fin.rev_rev]
      · rfl
      · intro he
        have := congrArg Fin.val he
        rw [Fin.val_rev] at this
        change size .sp (m + 1) - ((SplitBC.blockPos .sp c.widen s.1 s.2 : ℕ) + 1) = m at this
        simp only [size] at this
        omega
      · intro he
        have := congrArg Fin.val he
        rw [Fin.val_rev] at this
        change size .sp (m + 1) - ((SplitBC.blockPos .sp c.widen s.1 s.2 : ℕ) + 1) = m + 1 at this
        simp only [size] at this
        omega
    · exact Fin.rev_rev _

section Twist

variable {K : Type*} [RCLike K]

theorem evenGram_eq (k : ℕ) (split : Bool) : evenGram k split K = monomial (evenPerm k split) 1 :=
  rfl

theorem twist_evenGram_apply (k : ℕ) (split : Bool) (g : GeneralLinear (size .sp (k + 1)) K)
    (x y : EvenOrthogonal.MatrixModel.Coord k) :
    (SelfDualBlocks.twist (evenGram k split K) g : Matrix (Coord k) (Coord k) K) x y =
      ((g⁻¹ : GeneralLinear (size .sp (k + 1)) K) : Matrix (Coord k) (Coord k) K)
        (evenPerm k split y) (evenPerm k split x) := by
  rw [evenGram_eq, Comparison.twist_monomial_apply]
  simp

theorem mem_isometries_iff {N : ℕ} (J g : GeneralLinear N K) :
    g ∈ isometries J ↔ SelfDualBlocks.twist J g = g := by
  rw [UnitaryGroup.mem_ofForm_iff, twist_eq_self_iff]
  rfl

theorem twist_evenLeviHom (split : Bool) (a : c.widen.Blocks K)
    (h : GeneralLinear (size .sp (m - c.last + 1)) K) :
    SelfDualBlocks.twist (evenGram m split K) (LeviBlocks.leviHom .sp c.widen K (a, resEquiv c K h)) =
      LeviBlocks.leviHom .sp c.widen K
        (a, resEquiv c K (SelfDualBlocks.twist (evenGram (m - c.last) split K) h)) := by
  ext x y
  obtain ⟨u, rfl⟩ := LeviBlocks.cellPos_surjective c.widen x
  obtain ⟨v, rfl⟩ := LeviBlocks.cellPos_surjective c.widen y
  rw [twist_evenGram_apply, ← map_inv (LeviBlocks.leviHom .sp c.widen K), Prod.inv_mk,
    evenPerm_cellPos, evenPerm_cellPos, LeviBlocks.leviHom_apply, LeviBlocks.leviHom_apply]
  rcases u with s | p | s <;> rcases v with t | q | t
  · simp only [evenSwap, LeviBlocks.coordMatrix_inr, LeviBlocks.coordMatrix_inl, inv_inv]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp only [evenSwap, LeviBlocks.coordMatrix_mid, ← map_inv, resEquiv_apply,
      Equiv.symm_apply_apply, twist_evenGram_apply]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp only [evenSwap, LeviBlocks.coordMatrix_inr, LeviBlocks.coordMatrix_inl]

theorem det_resEquiv (h : GeneralLinear (size .sp (m - c.last + 1)) K) :
    (resEquiv c K h : Matrix (Index .sp (m + 1 - c.widen.last))
      (Index .sp (m + 1 - c.widen.last)) K).det =
      (h : Matrix (Coord (m - c.last)) (Coord (m - c.last)) K).det :=
  Matrix.det_reindex_self _ _

/-- A block matrix lies in `SO_{2m+2}` exactly when its residual block lies in the residual
group `SO_{2(m - c.last) + 2}` of the same form. -/
theorem evenLeviHom_mem_iff (split : Bool) (a : c.widen.Blocks K)
    (h : GeneralLinear (size .sp (m - c.last + 1)) K) :
    LeviBlocks.leviHom .sp c.widen K (a, resEquiv c K h) ∈ evenSO m split K ↔
      h ∈ evenSO (m - c.last) split K := by
  simp only [evenSO, special, Subgroup.mem_inf, mem_isometries_iff, twist_evenLeviHom,
    (LeviBlocks.leviHom_injective c.widen).eq_iff, Prod.mk.injEq, true_and,
    (resEquiv c K).injective.eq_iff, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, LeviBlocks.det_leviHom, det_resEquiv]

theorem leviHom_blockUnits_even (split : Bool) (g : GeneralLinear (size .sp (m + 1)) K) (hg hg')
    (ho : g ∈ isometries (evenGram m split K)) :
    LeviBlocks.leviHom .sp c.widen K (LeviBlocks.blockUnits c.widen g hg hg') = g := by
  have ht := (mem_isometries_iff _ g).mp ho
  ext x y
  obtain ⟨u, rfl⟩ := LeviBlocks.cellPos_surjective c.widen x
  obtain ⟨v, rfl⟩ := LeviBlocks.cellPos_surjective c.widen y
  rw [LeviBlocks.leviHom_apply]
  by_cases huv : LeviBlocks.coordLabel c.widen u = LeviBlocks.coordLabel c.widen v
  swap
  · rw [LeviBlocks.coordMatrix_eq_zero c.widen _ _ huv, hg _ _ (by
      rwa [LeviBlocks.cutLabel_cellPos, LeviBlocks.cutLabel_cellPos])]
  rcases u with ⟨k, i⟩ | p | ⟨k, i⟩ <;> rcases v with ⟨k', j⟩ | q | ⟨k', j⟩ <;>
    simp only [LeviBlocks.coordLabel] at huv
  · obtain rfl : k = k' := Subtype.ext (LeviBlocks.key_injective c.widen k.2 k'.2 huv)
    rw [LeviBlocks.coordMatrix_inl, LeviBlocks.cellMatrix_apply_eq]
    rfl
  · have := LeviBlocks.key_neg c.widen k.2
    omega
  · have := LeviBlocks.key_neg c.widen k.2
    have := LeviBlocks.key_neg c.widen k'.2
    omega
  · have := LeviBlocks.key_neg c.widen k'.2
    omega
  · rfl
  · have := LeviBlocks.key_neg c.widen k'.2
    omega
  · have := LeviBlocks.key_neg c.widen k.2
    have := LeviBlocks.key_neg c.widen k'.2
    omega
  · have := LeviBlocks.key_neg c.widen k.2
    omega
  · obtain rfl : k = k' := Subtype.ext (LeviBlocks.key_injective c.widen k.2 k'.2 (neg_inj.mp huv))
    have key := twist_evenGram_apply m split g
      (LeviBlocks.cellPos c.widen (.inr (.inr ⟨k, i⟩)))
      (LeviBlocks.cellPos c.widen (.inr (.inr ⟨k, j⟩)))
    rw [ht, evenPerm_cellPos, evenPerm_cellPos] at key
    rw [key, LeviBlocks.coordMatrix_inr, LeviBlocks.cellMatrix_apply_eq]
    rfl

end Twist

section Levi

variable {K : Type*} [RCLike K] (split : Bool)

variable (m K) in
/-- The block diagonal elements of `SO_{2m+2}` for the labels of the widened cuts `c`. -/
abbrev evenLeviM (c : EvenOrthogonal.Cuts m) : Subgroup (evenSO m split K) :=
  ((shape (cutLabel .sp c.widen)).leviSubgroup K).comap (evenSO m split K).subtype

theorem evenLeviM_blockDiagonal (g : evenLeviM m K split c) :
    IsBlockDiagonal (cutLabel .sp c.widen)
      (((g : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K) : Matrix (Coord m) (Coord m) K) :=
  (mem_leviSubgroup_iff K (cutLabel_monotone c.widen) _).mp g.2

theorem evenLeviM_blockDiagonal_inv (g : evenLeviM m K split c) :
    IsBlockDiagonal (cutLabel .sp c.widen)
      ((((g : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K)⁻¹ :
        GeneralLinear (size .sp (m + 1)) K) : Matrix (Coord m) (Coord m) K) :=
  (mem_leviSubgroup_iff K (cutLabel_monotone c.widen) _).mp (inv_mem g.2)

/-- The blocks and the residual block of an element of the Levi subgroup. -/
def evenLeviBlocks (g : evenLeviM m K split c) :
    c.widen.Blocks K × GeneralLinear (size .sp (m - c.last + 1)) K :=
  ((LeviBlocks.blockUnits (b := .sp) c.widen
      ((g : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K)
      (evenLeviM_blockDiagonal c split g) (evenLeviM_blockDiagonal_inv c split g)).1,
    (resEquiv c K).symm (LeviBlocks.blockUnits (b := .sp) c.widen
      ((g : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K)
      (evenLeviM_blockDiagonal c split g) (evenLeviM_blockDiagonal_inv c split g)).2)

theorem leviHom_evenLeviBlocks (g : evenLeviM m K split c) :
    LeviBlocks.leviHom .sp c.widen K
        ((evenLeviBlocks c split g).1, resEquiv c K (evenLeviBlocks c split g).2) =
      ((g : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K) := by
  simp only [evenLeviBlocks, MulEquiv.apply_symm_apply, Prod.mk.eta]
  exact leviHom_blockUnits_even c split _ _ _ (g : evenSO m split K).2.1

theorem evenLeviBlocks_snd_mem (g : evenLeviM m K split c) :
    (evenLeviBlocks c split g).2 ∈ evenSO (m - c.last) split K := by
  rw [← evenLeviHom_mem_iff c split (evenLeviBlocks c split g).1, leviHom_evenLeviBlocks]
  exact (g : evenSO m split K).2

/-- The block matrix of a family of blocks and an element of the residual group. -/
def evenLeviMap (p : c.widen.Blocks K × evenSO (m - c.last) split K) : evenLeviM m K split c :=
  ⟨⟨LeviBlocks.leviHom .sp c.widen K (p.1, resEquiv c K p.2),
      (evenLeviHom_mem_iff c split p.1 _).mpr p.2.2⟩,
    Subgroup.mem_comap.mpr (LeviBlocks.leviHom_mem_leviSubgroup c.widen p.1 _)⟩

theorem evenLeviBlocks_evenLeviMap (p : c.widen.Blocks K × evenSO (m - c.last) split K) :
    evenLeviBlocks c split (evenLeviMap c split p) = (p.1, p.2.val) := by
  obtain ⟨a, h⟩ := p
  have e := LeviBlocks.blockUnits_leviHom c.widen a (resEquiv c K h.val)
    (evenLeviM_blockDiagonal c split (evenLeviMap c split (a, h)))
    (evenLeviM_blockDiagonal_inv c split (evenLeviMap c split (a, h)))
  rw [Prod.mk.injEq] at e
  exact Prod.ext e.1 (by
    change (resEquiv c K).symm (LeviBlocks.blockUnits (b := .sp) c.widen
      (LeviBlocks.leviHom .sp c.widen K (a, resEquiv c K h.val)) _ _).2 = h.val
    rw [e.2, MulEquiv.symm_apply_apply])

/-- The block diagonal subgroup of `SO_{2m+2}` for the widened cuts `c` is
`∏_k GL_{width k} × SO_{2(m - c.last) + 2}` of the same form. -/
def evenLeviBlockEquiv :
    (c.widen.Blocks K × evenSO (m - c.last) split K) ≃ₜ* evenLeviM m K split c where
  toFun := evenLeviMap c split
  invFun g := ((evenLeviBlocks c split g).1,
    ⟨(evenLeviBlocks c split g).2, evenLeviBlocks_snd_mem c split g⟩)
  left_inv p := by
    have e := evenLeviBlocks_evenLeviMap c split p
    rw [Prod.mk.injEq] at e
    exact Prod.ext e.1 (Subtype.ext e.2)
  right_inv g := Subtype.ext (Subtype.ext (leviHom_evenLeviBlocks c split g))
  map_mul' p q := Subtype.ext (Subtype.ext (by
    change LeviBlocks.leviHom .sp c.widen K (p.1 * q.1, resEquiv c K (p.2.val * q.2.val)) =
      LeviBlocks.leviHom .sp c.widen K (p.1, resEquiv c K p.2) *
        LeviBlocks.leviHom .sp c.widen K (q.1, resEquiv c K q.2)
    rw [map_mul (resEquiv c K), ← Prod.mk_mul_mk, map_mul]))
  continuous_toFun := (((LeviBlocks.continuous_leviHom c.widen).comp
    (continuous_fst.prodMk ((continuous_resEquiv c K).comp
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hg : Continuous fun g : evenLeviM m K split c =>
        ((g : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hv := Units.continuous_val.comp hg
    have hi := Units.continuous_coe_inv.comp hg
    refine Continuous.prodMk (continuous_pi fun k => Units.continuous_iff.mpr ⟨?_, ?_⟩)
      (Continuous.subtype_mk ((continuous_resEquiv_symm c K).comp
        (Units.continuous_iff.mpr ⟨?_, ?_⟩)) _)
    · exact hv.matrix_submatrix _ _
    · exact hi.matrix_submatrix _ _
    · exact hv.matrix_submatrix _ _
    · exact hi.matrix_submatrix _ _

theorem evenLeviBlockEquiv_apply (p : c.widen.Blocks K × evenSO (m - c.last) split K) :
    ((evenLeviBlockEquiv c split p : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K) =
      LeviBlocks.leviHom .sp c.widen K (p.1, resEquiv c K p.2) := rfl

/-! ### The extra split direction of a residual plane -/

theorem fin_two_apply_of_ne (A : Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ i j, A i j = A.adjugate j.rev i.rev) {i j : Fin 2} (hij : i ≠ j) : A i j = 0 := by
  have r0 : (0 : Fin 2).rev = 1 := rfl
  have r1 : (1 : Fin 2).rev = 0 := rfl
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have h := hA 0 1
    rw [r0, r1, Matrix.adjugate_fin_two] at h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h
    change A 0 1 = 0
    linear_combination h / 2
  · have h := hA 1 0
    rw [r0, r1, Matrix.adjugate_fin_two] at h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h
    change A 1 0 = 0
    linear_combination h / 2
  · exact absurd rfl hij

/-- In `SO(1,1)`, written with the antidiagonal form, both off-diagonal entries vanish. -/
theorem evenSO_plane_apply_of_ne (k : ℕ) (hk : k = 0) {h : GeneralLinear (size .sp (k + 1)) K}
    (hh : h ∈ evenSO k true K) {i j : Coord k} (hij : i ≠ j) :
    (h : Matrix (Coord k) (Coord k) K) i j = 0 := by
  subst hk
  have ht := (mem_isometries_iff _ h).mp hh.1
  have hd : (h : Matrix (Coord 0) (Coord 0) K).det = 1 := by
    have h1 : GeneralLinear.determinant h = 1 := hh.2
    have := congrArg Units.val h1
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  have hinv : ((h⁻¹ : GeneralLinear (size .sp (0 + 1)) K) : Matrix (Coord 0) (Coord 0) K) =
      (h : Matrix (Coord 0) (Coord 0) K).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  refine fin_two_apply_of_ne (show Matrix (Fin 2) (Fin 2) K from h.val) (fun i j => ?_) hij
  have key := twist_evenGram_apply 0 true h i j
  rw [ht, hinv] at key
  exact key

/-- A labeling of the widened cuts with a residual plane leaves no residual even orthogonal
coordinates besides the plane itself: the residual group is `SO(1,1)`. -/
theorem residual_eq_zero (D : ResidualPlane (cutLabel .sp c.widen)) : m - c.last = 0 := by
  by_contra hne
  have hs : 2 < size .sp (m + 1 - c.widen.last) := by
    rw [← size_residual c]
    simp only [size]
    omega
  let x : Fin 3 → Index .sp (m + 1 - c.widen.last) := fun i => ⟨i, by omega⟩
  have hx (i : Fin 3) : middlePos .sp c.widen (x i) = D.a ∨
      middlePos .sp c.widen (x i) = D.a.rev :=
    D.only _ (LeviBlocks.cutLabel_middlePos c.widen _)
  have key (i j : Fin 3) (hij : i ≠ j) :
      middlePos .sp c.widen (x i) ≠ middlePos .sp c.widen (x j) := fun h =>
    hij (Fin.ext (congrArg Fin.val (LeviBlocks.middlePos_injective c.widen h) :))
  rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2 <;>
    first
    | exact key 0 1 (by decide) (h0.trans h1.symm)
    | exact key 0 2 (by decide) (h0.trans h2.symm)
    | exact key 1 2 (by decide) (h1.trans h2.symm)

/-- A block diagonal element of split `SO_{2m+2}` preserves both axes of a residual plane. -/
theorem preservesAxes_of_mem (D : ResidualPlane (cutLabel .sp c.widen))
    (g : evenLeviM m K true c) :
    D.PreservesAxes (((g : evenSO m true K) : GeneralLinear (size .sp (m + 1)) K) :
      Matrix (Coord m) (Coord m) K) := by
  obtain ⟨y, hy⟩ := LeviBlocks.exists_middlePos_of_cutLabel c.widen D.zero
  obtain ⟨x, hx⟩ := LeviBlocks.exists_middlePos_of_cutLabel c.widen D.zero_rev
  have hne : (resCoord c).symm y ≠ (resCoord c).symm x := fun e =>
    D.ne (by rw [← hx, ← hy, (resCoord c).symm.injective e])
  have key (u v : Index .sp (m + 1 - c.widen.last)) (huv : (resCoord c).symm u ≠ (resCoord c).symm v) :
      (((g : evenSO m true K) : GeneralLinear (size .sp (m + 1)) K) :
        Matrix (Coord m) (Coord m) K) (middlePos .sp c.widen u) (middlePos .sp c.widen v) = 0 := by
    rw [← leviHom_evenLeviBlocks c true g, LeviBlocks.leviHom_middlePos, resEquiv_apply]
    exact evenSO_plane_apply_of_ne _ (residual_eq_zero c D) (evenLeviBlocks_snd_mem c true g) huv
  unfold ResidualPlane.PreservesAxes
  rw [← hx, ← hy]
  exact ⟨key y x hne, key x y hne.symm⟩

end Levi

section LeviFlag

universe w

variable {K : Type*} [RCLike K] (split : Bool) [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : split = false → ∀ a : K, star a = a)

include hreal in
/-- The Levi subgroup of the standard flag of the widened cuts `c` in `SO_{2m+2}` over `ℝ` or
`ℂ` is its block diagonal subgroup. -/
theorem specialFlag_leviSubgroup :
    (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup =
      evenLeviM m K split c := by
  ext g
  by_cases hn : split = true → ¬IsResidualPlane (cutLabel .sp c.widen)
  · rw [(specialFlag m split K hp _ (evenPerm_widen m split c)).mem_levi_iff_shape
      (special_scalar m split K hp hreal _ _ hn) (cutLabel_monotone c.widen)]
    rfl
  · simp only [not_imp, not_not] at hn
    obtain ⟨rfl, hr⟩ := hn
    obtain ⟨D⟩ := ResidualPlane.nonempty_of_even (cutLabel_isSelfDual c.widen) hr
    rw [D.mem_levi_iff (specialLie m true K hp) rfl rfl rfl]
    refine ⟨fun h => (mem_leviSubgroup_iff K (cutLabel_monotone c.widen) _).mpr h.1,
      fun h => ⟨(mem_leviSubgroup_iff K (cutLabel_monotone c.widen) _).mp h,
        preservesAxes_of_mem c D ⟨g, h⟩⟩⟩

/-- The standard Levi subgroup of `SO_{2m+2}` over `ℝ` or `ℂ` for the widened cuts `c` is
`∏_k GL_{width k} × SO_{2(m - c.last) + 2}`. -/
def evenLeviEquiv :
    (c.widen.Blocks K × evenSO (m - c.last) split K) ≃ₜ*
      (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup :=
  (evenLeviBlockEquiv c split).trans
    (subgroupCongrHom (specialFlag_leviSubgroup c split hp hreal).symm)

theorem evenLeviEquiv_apply (p : c.widen.Blocks K × evenSO (m - c.last) split K) :
    ((evenLeviEquiv c split hp hreal p : evenSO m split K) : GeneralLinear (size .sp (m + 1)) K) =
      LeviBlocks.leviHom .sp c.widen K (p.1, resEquiv c K p.2) := rfl

end LeviFlag

section EvenModels

universe w

/-- Every irreducible unitary representation of a standard Levi subgroup of real `SO(m+1, m+1)`
or `SO(m+2, m)` is the completed tensor product of irreducible unitary representations of the
blocks `GL_{width k}(ℝ)` and of the residual group. -/
theorem specialReal_exists_isHilbertBlockModel (split : Bool)
    (π : HilbertRepresentation.{0, w}
      (specialFlag m split ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m split c)).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible) :
    ∃ (τ : ∀ k : c.widen.ends,
        HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℝ))
      (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) split ℝ)),
      (∀ k, (τ k).IsUnitary ∧ (τ k).IsIrreducible) ∧ σ.IsUnitary ∧ σ.IsIrreducible ∧
        IsHilbertBlockModel _ _ (evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
          (fun _ a => star_trivial a)) π τ σ :=
  exists_isHilbertBlockModel _ _
    (fun k => (glReal (c.widen.width k)).primaryRepresentationsHaveIrreducibleSubspace)
    (specialReal (m - c.last) split).primaryRepresentationsHaveIrreducibleSubspace _ π hπu hπi

/-- Every irreducible unitary representation of a standard Levi subgroup of complex
`SO_{2m+2}` is the completed tensor product of irreducible unitary representations of the
blocks `GL_{width k}(ℂ)` and of the residual group. -/
theorem specialComplex_exists_isHilbertBlockModel
    (π : HilbertRepresentation.{0, w}
      (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m true c)).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible) :
    ∃ (τ : ∀ k : c.widen.ends,
        HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ))
      (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) true ℂ)),
      (∀ k, (τ k).IsUnitary ∧ (τ k).IsIrreducible) ∧ σ.IsUnitary ∧ σ.IsIrreducible ∧
        IsHilbertBlockModel _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
          (fun h => absurd h (by decide))) π τ σ :=
  exists_isHilbertBlockModel _ _
    (fun k => (glComplex (c.widen.width k)).primaryRepresentationsHaveIrreducibleSubspace)
    (specialComplex (m - c.last)).primaryRepresentationsHaveIrreducibleSubspace _ π hπu hπi

end EvenModels

end EvenMatrix

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
