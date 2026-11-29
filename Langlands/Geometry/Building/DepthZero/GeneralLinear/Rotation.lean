import Langlands.Geometry.Building.DepthZero.GeneralLinear.ChamberPoint
import Langlands.Geometry.Building.NormalizerAffineRootAction
import Langlands.Geometry.Building.IwahoriWeylChamberLemmas

/-!
# The rotation of the standard chamber of the diagonal apartment of `GL_N`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.AffineRootSystem

variable {V : Type*} {P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
  {Ψ : Set (P →ᵃ[ℝ] ℝ)}

/-- `{x}` is a face of the facet of `z` iff `x` is a vertex in the closure of that facet. -/
theorem isFaceOf_singleton_facet_iff {x z : P} :
    IsFaceOf Ψ {x} (facet Ψ z) ↔ IsVertex Ψ x ∧ x ∈ facetClosure Ψ z := by
  constructor
  · rintro ⟨⟨y, hy⟩, w, hw, hsub⟩
    have hxy : x ∈ facet Ψ y := hy ▸ Set.mem_singleton x
    refine ⟨(facet_eq_of_mem hxy).trans hy, ?_⟩
    rw [← facetClosure_eq_of_facetRel (facet_eq_facet_iff.1 hw)]
    exact hsub (Set.mem_singleton x)
  · rintro ⟨hv, hx⟩
    exact ⟨⟨x, hv⟩, z, rfl, Set.singleton_subset_iff.2 hx⟩

end Langlands.Geometry.Building.AffineRootSystem

namespace Langlands.Geometry.Building.GeneralLinearParahoric

variable {F : Type u} [Field F] {N : ℕ}

/-! ### Monomial normalizing points -/

/-- The diagonal point `diag(d)` as a point of the normalizer of the diagonal torus. -/
def torusNormalizer (d : Fin N → Fˣ) : normalizerPoints (diagTorus F N) :=
  ⟨rationalPoints.map (diagTorus F N) (torusPoint d),
    centralizerPoints_le_normalizerPoints _ (map_torusPoint_mem_centralizerPoints _)⟩

theorem weylAction_torusNormalizer (d : Fin N → Fˣ) :
    weylAction (diagTorus F N) (torusNormalizer d) = 1 := by
  apply LinearEquiv.ext
  intro χ
  rw [weylAction_eq _ (n := torusNormalizer d) (σ := Iso.refl _)
    (map_torusPoint_mem_centralizerPoints (torusPoint d))]
  exact Category.id_comp χ

/-- The monomial point `P_w diag(d)`, with `P_w e_b = e_{w b}`, as a point of the normalizer of
the diagonal torus. -/
def monomialNormalizer (w : Equiv.Perm (Fin N)) (d : Fin N → Fˣ) :
    normalizerPoints (diagTorus F N) :=
  GeneralLinear.permNormalizer F w * torusNormalizer d

theorem weylAction_monomialNormalizer_inv (w : Equiv.Perm (Fin N)) (d : Fin N → Fˣ) :
    weylAction (diagTorus F N) (monomialNormalizer w d)⁻¹ =
      GeneralLinear.permutationAction (Fin N) F w⁻¹ := by
  rw [monomialNormalizer, _root_.mul_inv_rev, map_mul, map_inv, map_inv, weylAction_torusNormalizer,
    GeneralLinear.weylAction_permNormalizer, inv_one, one_mul, map_inv]

theorem permutationAction_rootCharacter (w : Equiv.Perm (Fin N)) (k l : Fin N) :
    GeneralLinear.permutationAction (Fin N) F w (rootCharacter (F := F) k l) =
      rootCharacter (w k) (w l) := by
  apply (splitTorus.characterLatticeEquiv F (ULift.{u} (Fin N))).injective
  rw [GeneralLinear.characterLatticeEquiv_permutationAction, characterLatticeEquiv_rootCharacter,
    characterLatticeEquiv_rootCharacter]
  funext c
  simp only [Pi.sub_apply]
  have e1 : ∀ j : Fin N, ((⟨w⁻¹ c.down⟩ : ULift.{u} (Fin N)) = ⟨j⟩) ↔ (c = ⟨w j⟩) := by
    intro j
    constructor
    · intro h
      have h' := congrArg ULift.down h
      simp only at h'
      ext
      simp [← h']
    · rintro rfl
      simp
  simp only [Pi.single_apply, e1]

theorem toMatrixGL_permNormalizer (w : Equiv.Perm (Fin N)) :
    toMatrixGL ((GeneralLinear.permNormalizer F w : normalizerPoints (diagTorus F N)) :
      rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) =
      permGL w⁻¹ := by
  rw [GeneralLinear.permNormalizer]
  change toMatrixGL (GeneralLinear.permPoint (CommRingCat.of F) w) = _
  rw [toMatrixGL_permPoint]
  ext a b
  simp only [GeneralLinear.coe_permGL, GeneralLinear.permMatrix, Matrix.of_apply]
  change _ = (w⁻¹).permMatrix F a b
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  congr 1
  apply propext
  rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]

theorem toMatrixGL_monomialNormalizer (w : Equiv.Perm (Fin N)) (d : Fin N → Fˣ) :
    toMatrixGL ((monomialNormalizer w d : normalizerPoints (diagTorus F N)) :
      rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) =
      permGL w⁻¹ * diagGL d := by
  rw [monomialNormalizer, Subgroup.coe_mul, map_mul, toMatrixGL_permNormalizer]
  congr 1
  exact toMatrixGL_map_torusPoint d

/-- `(P_w diag(d))⁻¹ (1 + t E_{kl}) P_w diag(d) = 1 + d_{k'}⁻¹ t d_{l'} E_{k'l'}` with
`k' = w⁻¹ k`, `l' = w⁻¹ l`. -/
theorem monomialNormalizer_inv_conj_transvectionPoint (w : Equiv.Perm (Fin N))
    (d : Fin N → Fˣ) {k l : Fin N} (hkl : k ≠ l) (t : F) :
    ((monomialNormalizer w d : normalizerPoints (diagTorus F N)) :
        rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))⁻¹ *
        transvectionPoint hkl t * (monomialNormalizer w d : normalizerPoints (diagTorus F N)) =
      transvectionPoint (w⁻¹.injective.ne hkl)
        (((d (w⁻¹ k))⁻¹ : Fˣ) * t * (d (w⁻¹ l) : F)) := by
  have hp : ((GeneralLinear.permNormalizer F w : normalizerPoints (diagTorus F N)) :
        rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))⁻¹ *
        transvectionPoint hkl t *
        (GeneralLinear.permNormalizer F w : normalizerPoints (diagTorus F N)) =
      transvectionPoint (w⁻¹.injective.ne hkl) t := by
    apply toMatrixGL.injective
    rw [map_mul, map_mul, map_inv, toMatrixGL_permNormalizer, transvectionPoint,
      transvectionPoint, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, permGL_inv,
      inv_inv, ← permGL_inv, permGL_conj_transvectionGL]
  rw [monomialNormalizer, Subgroup.coe_mul, _root_.mul_inv_rev]
  have ht : ((torusNormalizer d : normalizerPoints (diagTorus F N)) :
      rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) =
      rationalPoints.map (diagTorus F N) (torusPoint d) := rfl
  rw [ht, ← torusPoint_inv_conj_transvectionPoint, ← hp]
  group

/-! ### The action of monomial points on root values -/

section Apartment

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (A : KPApartmentData (diagTorus F N) (localFieldOrder F))

/-- `c_{kl}(P_w diag(d) x) = c_{w⁻¹k, w⁻¹l}(x) + ord d_{w⁻¹l} − ord d_{w⁻¹k}`. -/
theorem rootValue_monomialNormalizer_smul (w : Equiv.Perm (Fin N)) (d : Fin N → Fˣ)
    (x : A.Apartment) (k l : Fin N) :
    rootValue A (monomialNormalizer w d • x) k l =
      rootValue A x (w⁻¹ k) (w⁻¹ l) + localFieldOrder F (d (w⁻¹ l)) -
        localFieldOrder F (d (w⁻¹ k)) := by
  by_cases hkl : k = l
  · subst hkl
    simp [rootValue]
  have hkl' : w⁻¹ k ≠ w⁻¹ l := w⁻¹.injective.ne hkl
  have h1 : (monomialNormalizer w d • x).val (rootCharacter k l) (transvectionPoint hkl 1) =
      x.val (rootCharacter (w⁻¹ k) (w⁻¹ l)) (transvectionPoint hkl'
        ((((d (w⁻¹ k))⁻¹ : Fˣ) : F) * 1 * (d (w⁻¹ l) : F))) := by
    rw [KPApartmentData.val_smul, RootFunctionFamily.smul_apply,
      weylAction_monomialNormalizer_inv, permutationAction_rootCharacter,
      monomialNormalizer_inv_conj_transvectionPoint]
  have hne : (((d (w⁻¹ k))⁻¹ : Fˣ) : F) * 1 * (d (w⁻¹ l) : F) ≠ 0 := by simp
  rw [val_transvectionPoint_one, val_transvectionPoint A x hkl' hne] at h1
  have h2 := WithTop.coe_injective h1
  rw [h2]
  have h3 : Units.mk0 _ hne = (d (w⁻¹ k))⁻¹ * d (w⁻¹ l) := by ext; simp
  rw [h3, localFieldOrder_mul, localFieldOrder_inv]
  ring

/-- A point of the apartment with prescribed coordinates `z`: `c_{kl} = z_k − z_l`. -/
def coordPoint (z : Fin N → ℝ) : A.Apartment :=
  Classical.choose (exists_rootValue_eq_sub_of A z)

theorem rootValue_coordPoint (z : Fin N → ℝ) (k l : Fin N) :
    rootValue A (coordPoint A z) k l = z k - z l :=
  Classical.choose_spec (exists_rootValue_eq_sub_of A z) k l

theorem eq_coordPoint_of {x : A.Apartment} {z : Fin N → ℝ}
    (h : ∀ k l, rootValue A x k l = z k - z l) : x = coordPoint A z :=
  eq_of_rootValue_eq A fun k l => by rw [h, rootValue_coordPoint]

theorem coordPoint_eq_coordPoint {z z' : Fin N → ℝ} (h : ∀ k l, z k - z l = z' k - z' l) :
    coordPoint A z = coordPoint A z' :=
  eq_coordPoint_of A fun k l => by rw [rootValue_coordPoint, h]

theorem monomialNormalizer_smul_coordPoint (w : Equiv.Perm (Fin N)) (d : Fin N → Fˣ)
    (z : Fin N → ℝ) :
    monomialNormalizer w d • coordPoint A z =
      coordPoint A (fun k => z (w⁻¹ k) - localFieldOrder F (d (w⁻¹ k))) :=
  eq_coordPoint_of A fun k l => by
    rw [rootValue_monomialNormalizer_smul, rootValue_coordPoint]
    ring

/-! ### The rotation `τ = P_w diag(1, …, 1, ϖ)` -/

variable (F N) in
/-- The diagonal entries `(1, …, 1, ϖ)` of the rotation. -/
def rotationDiag : Fin N → Fˣ :=
  fun j => if (j : ℕ) + 1 = N then SplitTorusValuation.uniformizerUnit F else 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem coe_finRotate_inv (k : Fin N) :
    ((finRotate N)⁻¹ k : ℕ) = if (k : ℕ) = 0 then N - 1 else k - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := k.pos; omega⟩
  have hk : finRotate (n + 1) ((finRotate (n + 1))⁻¹ k) = k := Equiv.apply_symm_apply _ k
  have hk' := congrArg Fin.val hk
  have hlt := ((finRotate (n + 1))⁻¹ k).isLt
  rw [coe_finRotate] at hk'
  rcases eq_or_ne ((finRotate (n + 1))⁻¹ k) (Fin.last n) with h1 | h1
  · rw [ite_eq_left h1] at hk'
    have h2 : (((finRotate (n + 1))⁻¹ k : Fin (n + 1)) : ℕ) = n := by rw [h1, Fin.val_last]
    split_ifs <;> omega
  · rw [ite_eq_right h1] at hk'
    have h2 : (((finRotate (n + 1))⁻¹ k : Fin (n + 1)) : ℕ) ≠ n := fun h =>
      h1 (Fin.ext (by rw [h, Fin.val_last]))
    split_ifs <;> omega

theorem localFieldOrder_rotationDiag (j : Fin N) :
    localFieldOrder F (rotationDiag F N j) = if (j : ℕ) + 1 = N then 1 else 0 := by
  unfold rotationDiag
  split_ifs
  · simp [localFieldOrder]
  · simp [localFieldOrder]

variable (F N) in
/-- The rotation `τ = P_w diag(1, …, 1, ϖ)` with `w = finRotate N`, `w k = k + 1 mod N`. -/
def rotation : normalizerPoints (diagTorus F N) :=
  monomialNormalizer (finRotate N) (rotationDiag F N)

/-- The coordinates of `τ x` are `z'_k = z_{k−1}` for `k ≠ 0` and `z'_0 = z_{N−1} − 1`. -/
theorem rotation_smul_coordPoint (z : Fin N → ℝ) :
    rotation F N • coordPoint A z = coordPoint A (fun k =>
      z ((finRotate N)⁻¹ k) - if (k : ℕ) = 0 then 1 else 0) := by
  rw [rotation, monomialNormalizer_smul_coordPoint]
  congr 1
  funext k
  rw [localFieldOrder_rotationDiag, coe_finRotate_inv]
  congr 1
  have := k.isLt
  split_ifs <;> first | rfl | (exfalso; omega)

/-! ### The vertices of the standard chamber -/

/-- The coordinates `(0, …, 0, 1, …, 1)`, with `j` zeros. -/
def vertexCoord (j : ℕ) : Fin N → ℝ := fun p => if j ≤ (p : ℕ) then 1 else 0

/-- The `j`-th vertex of the standard chamber, with coordinates `vertexCoord j`. -/
def vertex (j : ℕ) : A.Apartment := coordPoint A (vertexCoord j)

theorem rootValue_vertex (j : ℕ) (k l : Fin N) :
    rootValue A (vertex A j) k l = vertexCoord j k - vertexCoord j l :=
  rootValue_coordPoint A _ k l

theorem rotation_smul_vertex {j : ℕ} (hj : j < N) :
    rotation F N • vertex A j = vertex A (j + 1) := by
  rw [vertex, rotation_smul_coordPoint, vertex]
  congr 1
  funext k
  simp only [vertexCoord]
  rw [coe_finRotate_inv]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem vertex_self : vertex A N = vertex A 0 :=
  coordPoint_eq_coordPoint A fun k l => by
    simp [vertexCoord, not_le.2 k.isLt, not_le.2 l.isLt]

theorem rotation_pow_smul_vertex_zero {j : ℕ} (hj : j ≤ N) :
    rotation F N ^ j • vertex A 0 = vertex A j := by
  induction j with
  | zero => rw [pow_zero, one_smul]
  | succ j ih => rw [pow_succ', mul_smul, ih (by omega), rotation_smul_vertex A (by omega)]

theorem rotation_pow_self_smul_vertex_zero :
    rotation F N ^ N • vertex A 0 = vertex A 0 := by
  rw [rotation_pow_smul_vertex_zero A le_rfl, vertex_self]

theorem vertex_injOn {i j : ℕ} (hi : i < N) (hj : j < N) (h : vertex A i = vertex A j) :
    i = j := by
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi h.symm (Ne.symm hne) (by omega)
  have h1 := congrArg (fun x => rootValue A x ⟨i, hi⟩ ⟨N - 1, by omega⟩) h
  simp only [rootValue_vertex, vertexCoord] at h1
  split_ifs at h1 <;> first | omega | (norm_num at h1)

/-! ### The standard alcove -/

/-- `x` lies in the open standard alcove: `0 < c_{kl}(x) < 1` for all `l < k`. -/
def IsStdAlcove (x : A.Apartment) : Prop :=
  ∀ k l : Fin N, l < k → 0 < rootValue A x k l ∧ rootValue A x k l < 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem sign_add_intCast_eq_of_mem_Ioo {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (m : ℤ) : SignType.sign (a + m) = SignType.sign (b + m) := by
  rcases le_or_gt 0 m with hm | hm
  · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    rw [sign_pos (by linarith), sign_pos (by linarith)]
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [sign_neg (by linarith), sign_neg (by linarith)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem sign_add_intCast_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 < b ∧ b < 1)
    (m : ℤ) :
    SignType.sign (a + m) = 0 ∨ SignType.sign (a + m) = SignType.sign (b + m) := by
  rcases le_or_gt 0 m with hm | hm
  · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    rw [sign_pos (show 0 < b + m by linarith)]
    rcases (show 0 ≤ a + m by linarith).eq_or_lt with h | h
    · left
      rw [← h, sign_zero]
    · right
      exact sign_pos h
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [sign_neg (show b + m < 0 by linarith)]
    rcases (show a + m ≤ 0 by linarith).eq_or_lt with h | h
    · left
      rw [h, sign_zero]
    · right
      exact sign_neg h

theorem rootValue_add_intCast_eq_neg (x : A.Apartment) (k l : Fin N) (m : ℤ) :
    rootValue A x k l + m = -(rootValue A x l k + ((-m : ℤ) : ℝ)) := by
  rw [rootValue_swap A x l k]
  push_cast
  ring

/-- Two points of the open standard alcove lie in the same facet. -/
theorem facetRel_of_isStdAlcove {x x' : A.Apartment} (hx : IsStdAlcove A x)
    (hx' : IsStdAlcove A x') : AffineRootSystem.facetRel A.affineRoots x x' := by
  intro ψ hψ
  obtain ⟨k, l, hkl, m, hm⟩ := affineRoot_apply_eq A hψ
  rw [hm, hm]
  rcases lt_or_gt_of_ne hkl with h | h
  · rw [rootValue_add_intCast_eq_neg A x, rootValue_add_intCast_eq_neg A x', Left.sign_neg,
      Left.sign_neg, sign_add_intCast_eq_of_mem_Ioo (hx l k h) (hx' l k h)]
  · exact sign_add_intCast_eq_of_mem_Ioo (hx k l h) (hx' k l h) m

/-- The closure of the facet of a point of the open standard alcove is the closed alcove
`{x | ∀ l < k, 0 ≤ c_{kl}(x) ≤ 1}`. -/
theorem mem_facetClosure_iff_of_isStdAlcove {x₁ : A.Apartment} (h₁ : IsStdAlcove A x₁)
    (x : A.Apartment) :
    x ∈ AffineRootSystem.facetClosure A.affineRoots x₁ ↔
      ∀ k l : Fin N, l < k → 0 ≤ rootValue A x k l ∧ rootValue A x k l ≤ 1 := by
  constructor
  · intro hx k l hlk
    have hkl : k ≠ l := ne_of_gt hlk
    obtain ⟨ψ₀, hψ₀, h₀⟩ := exists_affineRoot_eq A hkl 0
    obtain ⟨ψ₁, hψ₁, h₁'⟩ := exists_affineRoot_eq A hkl (-1)
    have e₀ := hx ψ₀ hψ₀
    have e₁ := hx ψ₁ hψ₁
    rw [h₀, h₀, sign_pos (show 0 < rootValue A x₁ k l + ((0 : ℤ) : ℝ) by
      push_cast; linarith [h₁ k l hlk]), sign_eq_zero_iff, sign_eq_one_iff] at e₀
    rw [h₁', h₁', sign_neg (show rootValue A x₁ k l + ((-1 : ℤ) : ℝ) < 0 by
      push_cast; linarith [h₁ k l hlk]), sign_eq_zero_iff, sign_eq_neg_one_iff] at e₁
    push_cast at e₀ e₁
    constructor
    · rcases e₀ with e | e <;> linarith
    · rcases e₁ with e | e <;> linarith
  · intro hx ψ hψ
    obtain ⟨k, l, hkl, m, hm⟩ := affineRoot_apply_eq A hψ
    rw [hm, hm]
    rcases lt_or_gt_of_ne hkl with h | h
    · rw [rootValue_add_intCast_eq_neg A x, rootValue_add_intCast_eq_neg A x₁, Left.sign_neg,
        Left.sign_neg]
      rcases sign_add_intCast_of_mem_Icc (hx l k h) (h₁ l k h) (-m) with e | e
      · left
        rw [e]
        rfl
      · right
        rw [e]
    · exact sign_add_intCast_of_mem_Icc (hx k l h) (h₁ k l h) m

/-! ### The standard chamber and its vertices -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem false_of_intCast_mem_Ioo {m : ℤ} (h0 : (0 : ℝ) < m) (h1 : (m : ℝ) < 1) : False := by
  have a : 0 < m := by exact_mod_cast h0
  have b : m < 1 := by exact_mod_cast h1
  omega

/-- A point of the open standard alcove lies on no root hyperplane. -/
theorem forall_affineRoot_ne_zero_of_isStdAlcove {x : A.Apartment} (hx : IsStdAlcove A x) :
    ∀ ψ ∈ A.affineRoots, ψ x ≠ 0 := by
  rw [forall_affineRoot_ne_zero_iff]
  intro k l hkl m hm
  rcases lt_or_gt_of_ne hkl with h | h
  · obtain ⟨h1, h2⟩ := hx l k h
    rw [rootValue_swap A x k l, hm] at h1 h2
    exact false_of_intCast_mem_Ioo (m := -m) (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨h1, h2⟩ := hx k l h
    rw [hm] at h1 h2
    exact false_of_intCast_mem_Ioo h1 h2

/-- The point with coordinates `k / (N + 1)`; it lies in the open standard alcove. -/
def stdPoint : A.Apartment := coordPoint A fun k => ((k : ℕ) : ℝ) / ((N : ℝ) + 1)

/-- The standard chamber: the facet of `stdPoint`, the open alcove `0 < c_{kl} < 1` (`l < k`). -/
def stdChamber : Set A.Apartment := AffineRootSystem.facet A.affineRoots (stdPoint A)

theorem isStdAlcove_stdPoint : IsStdAlcove A (stdPoint A) := by
  intro k l hlk
  rw [stdPoint, rootValue_coordPoint, ← sub_div]
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : ((l : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast hlk
  have h2 : ((k : ℕ) : ℝ) < N := by exact_mod_cast k.isLt
  have h3 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
  exact ⟨div_pos (by linarith) hN, (div_lt_one hN).2 (by linarith)⟩

theorem isChamber_stdChamber : AffineRootSystem.IsChamber A.affineRoots (stdChamber A) :=
  ⟨stdPoint A, forall_affineRoot_ne_zero_of_isStdAlcove A (isStdAlcove_stdPoint A), rfl⟩

theorem stdPoint_mem_stdChamber : stdPoint A ∈ stdChamber A :=
  AffineRootSystem.mem_facet_self _ _

theorem rotation_smul_stdPoint :
    rotation F N • stdPoint A = coordPoint A fun k =>
      if (k : ℕ) = 0 then -2 / ((N : ℝ) + 1) else (((k : ℕ) : ℝ) - 1) / ((N : ℝ) + 1) := by
  rw [stdPoint, rotation_smul_coordPoint]
  congr 1
  funext k
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hk := k.isLt
  rw [coe_finRotate_inv]
  split_ifs with h
  · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp
    ring
  · rw [Nat.cast_sub (by omega : 1 ≤ (k : ℕ)), Nat.cast_one, sub_zero]

theorem isStdAlcove_rotation_smul_stdPoint : IsStdAlcove A (rotation F N • stdPoint A) := by
  intro k l hlk
  rw [rotation_smul_stdPoint, rootValue_coordPoint]
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlk' : (l : ℕ) < k := hlk
  have hk := k.isLt
  rw [ite_eq_right (by omega : (k : ℕ) ≠ 0)]
  have h2 : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have h3 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : ((l : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hlk'
  split_ifs with hl
  · rw [div_sub_div_same]
    exact ⟨div_pos (by linarith) hN, (div_lt_one hN).2 (by linarith)⟩
  · rw [div_sub_div_same]
    exact ⟨div_pos (by linarith) hN, (div_lt_one hN).2 (by linarith)⟩

/-- For `N ≥ 2` the rotation moves `stdPoint`. -/
theorem rotation_smul_stdPoint_ne (hN : 2 ≤ N) : rotation F N • stdPoint A ≠ stdPoint A := by
  intro h
  have h1 := congrArg (fun x => rootValue A x ⟨1, by omega⟩ ⟨0, by omega⟩) h
  rw [rotation_smul_stdPoint, rootValue_coordPoint, stdPoint, rootValue_coordPoint] at h1
  have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, sub_self, zero_div, Nat.cast_zero,
    zero_sub, sub_zero] at h1
  have h2 : (2 : ℝ) / (N + 1) = 1 / (N + 1) := by rw [← h1]; ring
  rw [div_left_inj' hN'.ne'] at h2
  norm_num at h2

/-- The rotation maps the standard chamber onto itself. -/
theorem rotation_smul_stdChamber : rotation F N • stdChamber A = stdChamber A := by
  change A.normalizerAffineEquiv (rotation F N) '' stdChamber A = stdChamber A
  rw [stdChamber, AffineRootSystem.image_facet (A.normalizerAffineEquiv_mem_rootStabilizer _),
    KPApartmentData.normalizerAffineEquiv_apply]
  exact AffineRootSystem.facet_eq_facet_iff.2
    (facetRel_of_isStdAlcove A (isStdAlcove_rotation_smul_stdPoint A) (isStdAlcove_stdPoint A))

theorem isVertex_vertex (j : ℕ) : AffineRootSystem.IsVertex A.affineRoots (vertex A j) := by
  rw [isVertex_iff]
  intro k l
  refine ⟨(if j ≤ (k : ℕ) then 1 else 0) - (if j ≤ (l : ℕ) then 1 else 0), ?_⟩
  rw [rootValue_vertex]
  simp only [vertexCoord]
  split_ifs <;> norm_num

theorem vertex_mem_facetClosure_stdPoint (j : ℕ) :
    vertex A j ∈ AffineRootSystem.facetClosure A.affineRoots (stdPoint A) := by
  rw [mem_facetClosure_iff_of_isStdAlcove A (isStdAlcove_stdPoint A)]
  intro k l hlk
  have hlk' : (l : ℕ) < k := hlk
  rw [rootValue_vertex]
  simp only [vertexCoord]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- **The vertices of the standard chamber** are `vertex 0, …, vertex (N − 1)`. -/
theorem isFaceOf_stdChamber_iff (hN : 0 < N) (x : A.Apartment) :
    AffineRootSystem.IsFaceOf A.affineRoots {x} (stdChamber A) ↔ ∃ j < N, x = vertex A j := by
  rw [stdChamber, AffineRootSystem.isFaceOf_singleton_facet_iff]
  constructor
  · rintro ⟨hv, hc⟩
    rw [isVertex_iff] at hv
    rw [mem_facetClosure_iff_of_isStdAlcove A (isStdAlcove_stdPoint A)] at hc
    obtain ⟨o, ho⟩ : ∃ o : Fin N, (o : ℕ) = 0 := ⟨⟨0, hN⟩, rfl⟩
    have hy : ∀ k l, rootValue A x k l = rootValue A x k o - rootValue A x l o := by
      intro k l
      rw [rootValue_add A x k o l, rootValue_swap A x l o]
      ring
    have h01 : ∀ p : Fin N, rootValue A x p o = 0 ∨ rootValue A x p o = 1 := by
      intro p
      rcases Nat.eq_zero_or_pos (p : ℕ) with hp | hp
      · left
        rw [show p = o from Fin.ext (hp.trans ho.symm)]
        simp [rootValue]
      · obtain ⟨m, hm⟩ := hv p o
        obtain ⟨h1, h2⟩ := hc p o (Fin.lt_def.2 (by omega))
        rw [hm] at h1 h2
        have a : 0 ≤ m := by exact_mod_cast h1
        have b : m ≤ 1 := by exact_mod_cast h2
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · left
          rw [hm]
          simp
        · right
          rw [hm]
          simp
    have hmono : ∀ p q : Fin N, (p : ℕ) ≤ q → rootValue A x p o ≤ rootValue A x q o := by
      intro p q hpq
      rcases eq_or_lt_of_le hpq with h | h
      · obtain rfl := Fin.ext h
        exact le_rfl
      · have := (hc q p (Fin.lt_def.2 h)).1
        rw [hy] at this
        linarith
    classical
    have hex : ∃ j : ℕ, ∀ p : Fin N, j ≤ (p : ℕ) → rootValue A x p o = 1 :=
      ⟨N, fun p hp => absurd p.isLt (by omega)⟩
    have hcoord : ∀ p : Fin N, rootValue A x p o = vertexCoord (Nat.find hex) p := by
      intro p
      simp only [vertexCoord]
      split_ifs with hp
      · exact Nat.find_spec hex p hp
      · rcases h01 p with h | h
        · exact h
        · exfalso
          apply hp
          apply Nat.find_min' hex
          intro q hq
          rcases h01 q with h' | h'
          · have := hmono p q hq
            linarith
          · exact h'
    have hx : x = vertex A (Nat.find hex) :=
      eq_coordPoint_of A fun k l => by rw [hy, hcoord, hcoord]
    have hle : Nat.find hex ≤ N := Nat.find_min' hex fun p hp => absurd p.isLt (by omega)
    rcases eq_or_lt_of_le hle with h | h
    · exact ⟨0, hN, by rw [hx, h, vertex_self]⟩
    · exact ⟨Nat.find hex, h, hx⟩
  · rintro ⟨j, -, rfl⟩
    exact ⟨isVertex_vertex A j, vertex_mem_facetClosure_stdPoint A j⟩

/-- `τ^c • vertex 0 = vertex (c mod N)`. -/
theorem rotation_zpow_smul_vertex_zero (hN : 0 < N) (c : ℤ) :
    rotation F N ^ c • vertex A 0 = vertex A (c % N).toNat := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hr0 := Int.emod_nonneg c hNz.ne'
  have hrN := Int.emod_lt_of_pos c hNz
  have hfix : ∀ q : ℤ, (rotation F N ^ N) ^ q • vertex A 0 = vertex A 0 := fun q =>
    MulAction.mem_stabilizer_iff.1 ((MulAction.stabilizer _ (vertex A 0)).zpow_mem
      (MulAction.mem_stabilizer_iff.2 (rotation_pow_self_smul_vertex_zero A)) q)
  have hpowr : rotation F N ^ (c % N) = rotation F N ^ ((c % N).toNat) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hr0]
  conv_lhs => rw [← Int.emod_add_mul_ediv c N, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, mul_smul, hfix,
    hpowr]
  exact rotation_pow_smul_vertex_zero A (by omega)

theorem rotation_zpow_smul_vertex_zero_eq_iff (hN : 0 < N) (a b : ℤ) :
    rotation F N ^ a • vertex A 0 = rotation F N ^ b • vertex A 0 ↔ (N : ℤ) ∣ a - b := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  rw [rotation_zpow_smul_vertex_zero A hN, rotation_zpow_smul_vertex_zero A hN]
  have ha0 := Int.emod_nonneg a hNz.ne'
  have haN := Int.emod_lt_of_pos a hNz
  have hb0 := Int.emod_nonneg b hNz.ne'
  have hbN := Int.emod_lt_of_pos b hNz
  constructor
  · intro h
    have h' := vertex_injOn A (by omega) (by omega) h
    have h'' := congrArg (fun n : ℕ => (n : ℤ)) h'
    simp only [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at h''
    exact Int.ModEq.dvd (show b ≡ a [ZMOD N] from h''.symm)
  · intro h
    have h' : b % N = a % N := Int.modEq_iff_dvd.2 h
    rw [h']

/-- The vertices of the standard chamber are the points `τ^a • vertex 0`, `a ∈ ℤ`. -/
theorem setOf_isFaceOf_stdChamber (hN : 0 < N) :
    {x | AffineRootSystem.IsFaceOf A.affineRoots {x} (stdChamber A)} =
      Set.range fun a : ℤ => rotation F N ^ a • vertex A 0 := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range, isFaceOf_stdChamber_iff A hN]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by rw [zpow_natCast, rotation_pow_smul_vertex_zero A hj.le]⟩
  · rintro ⟨a, rfl⟩
    have ha0 := Int.emod_nonneg a hNz.ne'
    have haN := Int.emod_lt_of_pos a hNz
    exact ⟨_, by omega, rotation_zpow_smul_vertex_zero A hN a⟩

end Apartment

/-! ### The determinant of the rotation -/

theorem prod_rotationDiag [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hN : 0 < N) : ∏ j, rotationDiag F N j = SplitTorusValuation.uniformizerUnit F := by
  rw [Finset.prod_eq_single (⟨N - 1, by omega⟩ : Fin N)]
  · rw [rotationDiag, ite_eq_left (show N - 1 + 1 = N by omega)]
  · intro b _ hb
    rw [rotationDiag, ite_eq_right]
    intro h
    apply hb
    ext
    simp only
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem fieldOrderUnits_det_permGL [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (σ : Equiv.Perm (Fin N)) :
    Plancherel.fieldOrderUnits F (Matrix.GeneralLinearGroup.det (permGL σ : GL (Fin N) F)) = 1 := by
  have hsq : (Matrix.GeneralLinearGroup.det (permGL σ : GL (Fin N) F)) ^ 2 = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply]
    change ((σ.permMatrix F).det) ^ 2 = ((1 : Fˣ) : F)
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h1 := congrArg (fun u => Multiplicative.toAdd (Plancherel.fieldOrderUnits F u)) hsq
  simp only [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat] at h1
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  omega

/-- The rotation has determinant of order one: `ord(det τ) = 1`. -/
theorem fieldOrderUnits_det_rotation [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hN : 0 < N) :
    Plancherel.fieldOrderUnits F (Matrix.GeneralLinearGroup.det (toMatrixGL
      ((rotation F N : normalizerPoints (diagTorus F N)) :
        rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))))) =
      Multiplicative.ofAdd 1 := by
  rw [rotation, toMatrixGL_monomialNormalizer, map_mul, map_mul, fieldOrderUnits_det_permGL,
    one_mul]
  have hdiag : Matrix.GeneralLinearGroup.det (diagGL (rotationDiag F N)) =
      SplitTorusValuation.uniformizerUnit F := by
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, det_diagGL, ← Units.coe_prod, prod_rotationDiag hN]
  rw [hdiag]
  apply Multiplicative.toAdd.injective
  rw [SplitTorusValuation.fieldOrderUnits_uniformizerUnit, toAdd_ofAdd]

end Langlands.Geometry.Building.GeneralLinearParahoric
