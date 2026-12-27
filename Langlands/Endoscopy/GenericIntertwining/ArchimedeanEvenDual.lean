import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexFullAssembly

/-! # Widened even orthogonal Levis in the dual standard representation

The potential extra split direction of a residual plane requires separate
control of the two off-diagonal entries between opposite weights.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight MatrixWeight ClassicalForm SelfDualBlocks
open EvenOrthogonal.MatrixModel (Coord mid mid' mid_ne_mid' rev_mid swapMatrix)
open SplitBC (row cutLabel cutLabel_monotone cutLabel_isSelfDual middlePos)
open SplitBC.LeviBlocks (leviHom leviHom_middlePos)
open scoped _root_.Matrix Classical

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) (split : Bool)

/-- The type D level for a flag leaving a residual plane or larger residual space. -/
def evenLevel : Levi .even (m+1) where
  level := (BC.level .sp c.widen).level
  galois := if split then Signed.identity (m+1) else swapLast (m+1)
  extended := false

theorem evenLevel_fits : Twist.Fits (if split then .split else .orthogonal) (evenLevel c split) := by
  cases split
  · refine ⟨rfl, fun x i => ?_⟩
    simp [evenLevel, Signed.act, swapLast]
  · intro x
    ext i
    simp [evenLevel, Signed.act, Signed.identity]

abbrev EvenGL (k : ℕ) := GL (Fin (size .even (k+1))) ℂ

/-- Matrix embedding with unrestricted middle block. -/
def evenDualMatrix : c.widen.Blocks ℂ × EvenGL (m - c.last) →* EvenGL m :=
  (leviHom .sp c.widen ℂ).comp ((MonoidHom.id _).prodMap (resEquiv c ℂ).toMonoidHom)

theorem continuous_evenDualMatrix : Continuous (evenDualMatrix c) :=
  (SplitBC.LeviBlocks.continuous_leviHom (b := .sp) c.widen).comp
    (continuous_fst.prodMk ((continuous_resEquiv c ℂ).comp continuous_snd))

theorem evenDualMatrix_injective : Function.Injective (evenDualMatrix c) := by
  intro p q h
  have he : (p.1, resEquiv c ℂ p.2) = (q.1, resEquiv c ℂ q.2) :=
    SplitBC.LeviBlocks.leviHom_injective (b := .sp) c.widen h
  rw [Prod.mk.injEq] at he
  exact Prod.ext he.1 ((resEquiv c ℂ).injective he.2)

theorem mem_even_group {k : ℕ} (g : EvenGL k) : g ∈ group .even (k+1) ↔ g ∈ evenSO k true ℂ := by
  have e : gram .even (k+1) = ComplexClassical.evenForm k := by
    ext i j
    simp [gram, ComplexClassical.evenForm]
    rfl
  constructor
  · intro h
    obtain ⟨hf, hd⟩ := h (by decide)
    rw [e] at hf
    exact ComplexClassical.mem_evenSO_of k g hf hd
  · intro h _
    have hf := (mem_isometries _ _).mp h.1
    rw [ComplexClassical.evenGram_eq] at hf
    rw [e]
    exact ⟨hf, congrArg Units.val (show GeneralLinear.determinant g = 1 from h.2)⟩

theorem evenDualMatrix_dual (a : c.widen.Blocks ℂ) {g : EvenGL (m - c.last)}
    (hg : g ∈ group .even (m - c.last + 1)) : evenDualMatrix c (a, g) ∈ group .even (m+1) :=
  (mem_even_group _).mpr ((evenLeviHom_mem_iff c true a g).mpr ((mem_even_group g).mp hg))

private theorem center_rel {L : Levi .even (m+1)} {x : ClassicalTits.Lattice (m+1)} (hx : x ∈ L.splitCenter)
    {i j : Fin (m+1)} (hij : i < j) :
    (L.level i = L.level j → x i = x j) ∧ (L.level i = -L.level j → x i = -x j) := by
  constructor
  · intro he
    have h := hx.2 (axis i - axis j) (Finset.mem_filter.mpr
      ⟨Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩), by simp [sub_dotProduct, axis, he]⟩)
    simpa [sub_dotProduct, axis, sub_eq_zero] using h
  · intro he
    have h := hx.2 (axis i + axis j) (Finset.mem_filter.mpr
      ⟨Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, i, j, hij, rfl⟩)),
        by simp [add_dotProduct, axis, he]⟩)
    simpa [add_dotProduct, axis, eq_neg_iff_add_eq_zero] using h

private theorem center_same {L : Levi .even (m+1)} {x : ClassicalTits.Lattice (m+1)} (hx : x ∈ L.splitCenter)
    {i j : Fin (m+1)} (he : L.level i = L.level j) : x i = x j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (center_rel hx h).1 he
  · rfl
  · exact ((center_rel hx h).1 he.symm).symm

private theorem center_opposite {x : ClassicalTits.Lattice (m+1)} (hx : x ∈ (evenLevel c split).splitCenter)
    {i j : Fin (m+1)} (he : (evenLevel c split).level i = -(evenLevel c split).level j)
    (hplane : i = j → i = Fin.last m → m - c.last ≠ 0) : x i = -x j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (center_rel hx h).2 he
  · have hi : (evenLevel c split).level i = 0 := by omega
    have hj (j : Fin (m+1)) (hj : c.last ≤ j.val) : (evenLevel c split).level j = 0 :=
      BC.Intervals.residual .sp c.widen j (by rwa [EvenOrthogonal.Cuts.last_widen])
    have hl := SplitBC.last_le c
    have hm := hj (Fin.last m) hl
    by_cases h : i = Fin.last m
    · have hp := hplane rfl h
      let k : Fin (m+1) := ⟨c.last, by omega⟩
      have hk : k < i := by rw [h]; exact show c.last < m by omega
      have h0 := hj k le_rfl
      have h1 := (center_rel hx hk).1 (h0.trans hi.symm)
      have h2 := (center_rel hx hk).2 (by rw [hi, h0, neg_zero])
      exact h1.symm.trans h2
    · have hk : i < Fin.last m := lt_of_le_of_ne (Fin.le_last _) h
      have h1 := (center_rel hx hk).1 (hi.trans hm.symm)
      have h2 := (center_rel hx hk).2 (by rw [hi, hm, neg_zero])
      rw [h1] at h2 ⊢
      exact h2
  · have h' := (center_rel hx h).2 (by rw [he, neg_neg])
    rw [h', neg_neg]

private theorem even_weight_row (i : Fin (m+1)) :
    weight .even (m+1) (row .sp i) = axis i := by
  unfold weight
  erw [dite_eq_left (show (row .sp i).val < m+1 from i.isLt)]
  rfl

private theorem even_weight_rev (i : Fin (m+1)) :
    weight .even (m+1) (row .sp i).rev = -axis i := by
  have h : ¬ (row .sp i).rev.val < m+1 := by
    rw [Fin.val_rev]
    change ¬ 2 * (m+1) - (i.val+1) < m+1
    omega
  unfold weight
  erw [dite_eq_right h, Fin.rev_rev, dite_eq_left (show (row .sp i).val < m+1 from i.isLt)]
  rfl

private theorem restrict_same {i j : Fin (m+1)}
    (h : cutLabel .sp c.widen (row .sp i) = cutLabel .sp c.widen (row .sp j)) :
    restrict (evenLevel c split) (axis i) = restrict (evenLevel c split) (axis j) := by
  ext x
  simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, axis, single_dotProduct, one_mul]
  split
  · rename_i hx
    exact center_same hx (congrArg Neg.neg h)
  · rfl

private theorem restrict_opposite {i j : Fin (m+1)}
    (h : cutLabel .sp c.widen (row .sp i) = -cutLabel .sp c.widen (row .sp j))
    (hp : i = j → i = Fin.last m → m - c.last ≠ 0) :
    restrict (evenLevel c split) (axis i) = -restrict (evenLevel c split) (axis j) := by
  ext x
  simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, axis, single_dotProduct, one_mul,
    Pi.neg_apply]
  split
  · rename_i hx
    apply center_opposite c split hx _ hp
    exact congrArg Neg.neg h
  · simp

private theorem plane_entries (a : c.widen.Blocks ℂ) {g : EvenGL (m - c.last)}
    (hg : g ∈ group .even (m - c.last + 1)) (hc : m - c.last = 0) :
    let x := row .sp (Fin.last m)
    (evenDualMatrix c (a,g)).val x x.rev = 0 ∧ (evenDualMatrix c (a,g)).val x.rev x = 0 := by
  let M := (leviHom .sp c.widen ℂ (a, resEquiv c ℂ g)).val
  change M (mid m) (mid m).rev = 0 ∧ M (mid m).rev (mid m) = 0
  rw [rev_mid, ← middlePos_resCoord_mid c, ← middlePos_resCoord_mid' c]
  unfold M
  simp only [leviHom_middlePos]
  exact ⟨evenSO_plane_apply_of_ne _ hc ((mem_even_group g).mp hg) (mid_ne_mid' _),
    evenSO_plane_apply_of_ne _ hc ((mem_even_group g).mp hg) (mid_ne_mid' _).symm⟩

private theorem sp_cases (x : Coord m) :
    (∃ i : Fin (m+1), x = row .sp i) ∨ (∃ i : Fin (m+1), x = (row .sp i).rev) := by
  rcases ComplexClassical.coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · exact .inl ⟨i, rfl⟩
  · exact .inr ⟨i, rfl⟩
  · exact (ComplexClassical.sp_not_middle x h h').elim

/-- The two middle weights may be distinct on a split residual plane. In that
case the special orthogonal condition kills both off-diagonal entries. -/
theorem evenDualMatrix_blocks (a : c.widen.Blocks ℂ) {g : EvenGL (m - c.last)}
    (hg : g ∈ group .even (m - c.last + 1)) :
    Blocks (fun i => restrict (evenLevel c split) (weight .even (m+1) i)) false
      (evenDualMatrix c (a,g)).val := by
  have hm := (mem_leviSubgroup_iff ℂ (cutLabel_monotone c.widen) _).mp
    (SplitBC.LeviBlocks.leviHom_mem_leviSubgroup c.widen a (resEquiv c ℂ g))
  intro x y hxy
  have h : cutLabel .sp c.widen x = cutLabel .sp c.widen y := by
    by_contra h
    exact hxy (hm x y h)
  change restrict (evenLevel c split) (weight .even (m+1) x) =
    restrict (evenLevel c split) (weight .even (m+1) y)
  rcases sp_cases (m := m) x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases sp_cases (m := m) y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [even_weight_row, even_weight_row]
    exact restrict_same c split h
  · rw [even_weight_row, even_weight_rev, map_neg]
    rw [cutLabel_isSelfDual c.widen] at h
    apply restrict_opposite c split h
    rintro rfl rfl hc
    exact hxy (plane_entries c a hg hc).1
  · rw [even_weight_rev, even_weight_row, map_neg]
    rw [cutLabel_isSelfDual c.widen] at h
    symm
    apply restrict_opposite c split h.symm
    rintro rfl rfl hc
    exact hxy (plane_entries c a hg hc).2
  · rw [even_weight_rev, even_weight_rev, map_neg, map_neg]
    rw [cutLabel_isSelfDual c.widen, cutLabel_isSelfDual c.widen, neg_inj] at h
    exact congrArg Neg.neg (restrict_same c split h)

abbrev evenExchange (m : ℕ) : EvenGL m := reflection m true ℂ

theorem evenExchange_inv : (evenExchange m)⁻¹ = evenExchange m := reflection_inv m true ℂ

private theorem exchange_apply (A : Matrix (Coord m) (Coord m) ℂ) (i j : Coord m) :
    let σ := Equiv.swap (mid m) (mid' m)
    let M := (monomial σ (1 : Coord m → ℂˣ)).val
    A (σ i) (σ j) = (M * A * M) i j := by
  intro σ M
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · have hr : M (σ j) j = 1 := by simp [M, monomial_apply]
    rw [hr, mul_one, Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · have hl : M i (σ i) = 1 := by simp [M, monomial_apply, σ]
      rw [hl, one_mul]
    · intro k _ hk
      have he : i ≠ σ k := fun e => hk (by rw [e]; simp [σ])
      simp [M, monomial_apply, he]
    · simp
  · intro k _ hk
    simp [M, monomial_apply, hk]
  · simp

/-- On the full linear group the outer type D action is conjugation by the
middle exchange, the reflection for the split form over the complex numbers. -/
theorem twistGroup_orthogonal (g : EvenGL m) :
    twistGroup (k := .even) (n := m+1) .orthogonal g =
      (evenExchange m * g * (evenExchange m)⁻¹).val := by
  have h : middle .even (m+1) = Equiv.swap (mid m) (mid' m) := by
    rw [middle, dite_eq_left (show m+1 < size .even (m+1) by change m+1 < 2*(m+1); omega)]
    rfl
  rw [evenExchange_inv, Units.val_mul, Units.val_mul]
  ext i j
  rw [twistGroup, Matrix.submatrix_apply, h]
  exact exchange_apply (m := m) g.val i j

/-- Lift the diagram action to invertible matrices. -/
def evenAction (g : EvenGL m) : EvenGL m :=
  if split then g else evenExchange m * g * (evenExchange m)⁻¹

theorem evenAction_val (g : EvenGL m) :
    (evenAction split g).val = twistGroup (k := .even) (n := m+1)
      (if split then .split else .orthogonal) g := by
  cases split
  · exact (twistGroup_orthogonal g).symm
  · rfl

theorem evenAction_matrix (a : c.widen.Blocks ℂ) (g : EvenGL (m - c.last)) :
    evenAction split (evenDualMatrix c (a,g)) = evenDualMatrix c (a, evenAction split g) := by
  cases split
  · exact reflection_conj_leviHom c true a g
  · rfl

variable {G : Type} [Group G] [TopologicalSpace G] (η : G →ₜ* ℂˣ)

/-- Action on the matrix coordinate selected by the component of a Weil element. -/
def evenComponent (w : G) (g : EvenGL m) : EvenGL m :=
  if η w = 1 then g else evenAction split g

theorem evenComponent_val (w : G) (g : EvenGL m) :
    (evenComponent split η w g).val = if η w = 1 then g.val else
      twistGroup (k := .even) (n := m+1) (if split then .split else .orthogonal) g := by
  unfold evenComponent
  split
  · rfl
  · exact evenAction_val split g

theorem evenComponent_matrix (w : G) (a : c.widen.Blocks ℂ) (g : EvenGL (m - c.last)) :
    evenComponent split η w (evenDualMatrix c (a,g)) =
      evenDualMatrix c (a, evenComponent split η w g) := by
  unfold evenComponent
  split
  · rfl
  · exact evenAction_matrix c split a g

variable (φ : ∀ i : c.widen.ends, G →* GL (Fin (c.widen.width i)) ℂ)
    (ψ : G → EvenGL (m - c.last))
    (hφ : ∀ i, Continuous (φ i)) (hψ : Continuous ψ)
    (hdual : ∀ w, ψ w ∈ group .even (m - c.last + 1))
    (hcoc : ∀ w v, ψ (w * v) = ψ w * evenComponent split η w (ψ v))

/-- Assemble the labelled GL homomorphisms and the residual type D cocycle. -/
def evenAssembly : Parameter (evenLevel c split) (if split then .split else .orthogonal) η where
  toFun w := evenDualMatrix c (fun i => φ i w, ψ w)
  continuous := (continuous_evenDualMatrix c).comp ((continuous_pi hφ).prodMk hψ)
  dual w := evenDualMatrix_dual c _ (hdual w)
  levi w := evenDualMatrix_blocks c split _ (hdual w)
  cocycle w v := by
    have h : (fun i => φ i (w * v), ψ (w * v)) =
        (fun i => φ i w, ψ w) * (fun i => φ i v, evenComponent split η w (ψ v)) :=
      Prod.ext (funext fun i => map_mul (φ i) w v) (hcoc w v)
    rw [h, map_mul, Units.val_mul, ← evenComponent_matrix, evenComponent_val]

set_option maxHeartbeats 600000 in
theorem evenAssembly_bounded (hφb : ∀ i, IsCompact (closure (Set.range (φ i))))
    (hψb : IsCompact (closure (Set.range ψ))) :
    (evenAssembly c split η φ ψ hφ hψ hdual hcoc).Bounded :=
  compactClosure_blocks (f := fun i => φ i) (g := ψ) (e := evenDualMatrix c)
    hφb hψb (continuous_evenDualMatrix c)

theorem evenAssembly_eq_iff (w : G) (a : c.widen.Blocks ℂ) (g : EvenGL (m - c.last)) :
    (evenAssembly c split η φ ψ hφ hψ hdual hcoc).toFun w = evenDualMatrix c (a, g) ↔
      (∀ i, φ i w = a i) ∧ ψ w = g := by
  change evenDualMatrix c (fun i => φ i w, ψ w) = _ ↔ _
  rw [(evenDualMatrix_injective c).eq_iff, Prod.mk.injEq, funext_iff]

/-- Independent GL changes of basis and twisted residual conjugation induce
one twisted conjugation by an element of the ambient dual Levi. -/
theorem evenAssembly_conjugate
    (φ' : ∀ i : c.widen.ends, G →* GL (Fin (c.widen.width i)) ℂ)
    (ψ' : G → EvenGL (m - c.last))
    (hφ' : ∀ i, Continuous (φ' i)) (hψ' : Continuous ψ')
    (hdual' : ∀ w, ψ' w ∈ group .even (m - c.last + 1))
    (hcoc' : ∀ w v, ψ' (w * v) = ψ' w * evenComponent split η w (ψ' v))
    (a : c.widen.Blocks ℂ) (g : EvenGL (m - c.last)) (hg : g ∈ group .even (m - c.last + 1))
    (ha : ∀ i w, φ' i w = a i * φ i w * (a i)⁻¹)
    (he : ∀ w, ψ' w = g * ψ w * evenComponent split η w g⁻¹) :
    ∃ u ∈ group .even (m+1),
      Blocks (fun i => restrict (evenLevel c split) (weight .even (m+1) i)) false u.val ∧
      ∀ w, (evenAssembly c split η φ' ψ' hφ' hψ' hdual' hcoc').toFun w =
        u * (evenAssembly c split η φ ψ hφ hψ hdual hcoc).toFun w * evenComponent split η w u⁻¹ := by
  refine ⟨_, evenDualMatrix_dual c a hg, evenDualMatrix_blocks c split a hg, fun w => ?_⟩
  change evenDualMatrix c (fun i => φ' i w, ψ' w) =
    evenDualMatrix c (a,g) * evenDualMatrix c (fun i => φ i w, ψ w) *
      evenComponent split η w (evenDualMatrix c (a,g))⁻¹
  rw [← map_inv, Prod.inv_mk, evenComponent_matrix, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (funext fun i => ha i w) (he w))

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
