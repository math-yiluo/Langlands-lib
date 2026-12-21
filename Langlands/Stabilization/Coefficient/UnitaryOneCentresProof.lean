import Langlands.Stabilization.Coefficient.UnitaryOneCentres
import Mathlib.Analysis.Complex.Convex

/-!
# The fixed centres for unitary base change: proof

This file proves `Langlands.Stabilization.Coefficient.UnitaryOneCentresStatement` as the theorem
`Langlands.Stabilization.Coefficient.unitaryOneCentres`. Everything is computed in the diagonal
coordinates `(x, y)` of the doubled realization, using only the two conditions of
`IsUnitaryOne`: the description of the base extension and the formula for the involution.
-/

noncomputable section

namespace Langlands.Stabilization.Coefficient.UnitaryOneCentres

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Matrix Multiplicative

/-! ### Diagonal coordinates -/

/-- The diagonal pair as a homomorphism. -/
def pairHom : ℂˣ × ℂˣ →* ComplexGL 2 :=
  Doubling.pair.comp ((GeneralLinearGroup.scalar (Fin 1)).prodMap
    (GeneralLinearGroup.scalar (Fin 1)))

theorem pairHom_apply (p : ℂˣ × ℂˣ) : pairHom p = unitaryPair p.1 p.2 := rfl

theorem symm_zero : (finSumFinEquiv.symm (0 : Fin (1+1)) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := rfl
theorem symm_one : (finSumFinEquiv.symm (1 : Fin (1+1)) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := rfl
theorem symm4_zero : (finSumFinEquiv.symm (0 : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inl 0 := rfl
theorem symm4_one : (finSumFinEquiv.symm (1 : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inl 1 := rfl

theorem unitaryPair_val (x y : ℂˣ) :
    (unitaryPair x y).val = Matrix.diagonal ![(x : ℂ), y] := by
  rw [unitaryPair, Doubling.pair_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Doubling.blocks, Matrix.diagonal, symm_zero, symm_one]

theorem swap_val : (Doubling.swap 1).val = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Doubling.swap, Doubling.blocks, symm_zero, symm_one]

theorem unitaryPair_mul (x y x' y' : ℂˣ) :
    unitaryPair x y * unitaryPair x' y' = unitaryPair (x * x') (y * y') :=
  (map_mul pairHom (x, y) (x', y')).symm

theorem unitaryPair_one : unitaryPair 1 1 = 1 := map_one pairHom

theorem unitaryPair_inv (x y : ℂˣ) : (unitaryPair x y)⁻¹ = unitaryPair x⁻¹ y⁻¹ :=
  (map_inv pairHom (x, y)).symm

theorem unitaryPair_comm (x y x' y' : ℂˣ) :
    unitaryPair x y * unitaryPair x' y' = unitaryPair x' y' * unitaryPair x y := by
  rw [unitaryPair_mul, unitaryPair_mul, mul_comm x, mul_comm y]

theorem unitaryPair_injective {x y x' y' : ℂˣ} (h : unitaryPair x y = unitaryPair x' y') :
    x = x' ∧ y = y' := by
  have h0 := congrArg (fun g : ComplexGL 2 => g.val 0 0) h
  have h1 := congrArg (fun g : ComplexGL 2 => g.val 1 1) h
  simp only [unitaryPair_val] at h0 h1
  exact ⟨Units.ext (by simpa using h0), Units.ext (by simpa using h1)⟩

theorem swap_conj_pair (x y : ℂˣ) :
    Doubling.swap 1 * unitaryPair x y * (Doubling.swap 1)⁻¹ = unitaryPair y x :=
  Doubling.swap_conj _ _

theorem swap_comm_iff (x y : ℂˣ) :
    Doubling.swap 1 * unitaryPair x y = unitaryPair x y * Doubling.swap 1 ↔ x = y := by
  constructor
  · intro h
    have h' : unitaryPair y x = unitaryPair x y := by
      rw [← swap_conj_pair, h, mul_inv_cancel_right]
    exact (unitaryPair_injective h').2
  · rintro rfl
    exact mul_inv_eq_iff_eq_mul.1 (swap_conj_pair x x)

theorem continuous_pairHom : Continuous pairHom := by
  rw [Units.continuous_iff]
  constructor
  · have h : (Units.val ∘ pairHom) = fun p : ℂˣ × ℂˣ => Matrix.diagonal ![(p.1 : ℂ), p.2] :=
      funext fun p => unitaryPair_val p.1 p.2
    rw [h]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> fun_prop
  · have h : (fun p : ℂˣ × ℂˣ => ((pairHom p)⁻¹ : ComplexGL 2).val) =
        fun p : ℂˣ × ℂˣ => Matrix.diagonal ![((p.1⁻¹ : ℂˣ) : ℂ), ((p.2⁻¹ : ℂˣ) : ℂ)] :=
      funext fun p => by rw [← map_inv]; exact unitaryPair_val _ _
    rw [h]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal] <;> simp <;>
      first
      | exact (Units.continuous_val.comp continuous_fst).inv₀ fun p => p.1.ne_zero
      | exact (Units.continuous_val.comp continuous_snd).inv₀ fun p => p.2.ne_zero
      | fun_prop

theorem eq_one_or_neg_one_of_inv_eq {t : ℂˣ} (h : t⁻¹ = t) : t = 1 ∨ t = -1 := by
  have h2 : (t : ℂ) * t = 1 := by
    have := congrArg Units.val (mul_inv_cancel t)
    rw [h] at this
    simpa using this
  rcases mul_self_eq_one_iff.1 h2 with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by simpa using h1))

theorem neg_one_inv : (-1 : ℂˣ)⁻¹ = -1 := Units.ext (by simp)

/-! ### The twist and the extensions -/

section Groups

variable {F : Type} [Field F] {E : IntermediateField F (AlgebraicClosure F)}
  {R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2}

theorem theta_pair (hR : IsUnitaryOne E R) (x y : ℂˣ) :
    R.θ (unitaryPair x y) = unitaryPair y⁻¹ x⁻¹ := by
  apply Units.ext
  rw [hR.2, unitaryPair_inv, unitaryPair_val, unitaryPair_val, diagonal_transpose, swap_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp

theorem theta_swap (hR : IsUnitaryOne E R) : R.θ (Doubling.swap 1) = Doubling.swap 1 := by
  apply Units.ext
  rw [hR.2, Doubling.swap_inv, swap_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> simp

theorem lift_of_mem {σ : Gal(AlgebraicClosure F/F)} (h : σ ∈ E.fixingSubgroup) :
    unitaryLift E σ = 1 := by unfold unitaryLift; simp [h]

theorem lift_of_not_mem {σ : Gal(AlgebraicClosure F/F)} (h : σ ∉ E.fixingSubgroup) :
    unitaryLift E σ = Doubling.swap 1 := by unfold unitaryLift; simp [h]

theorem lift_one : unitaryLift E 1 = 1 := lift_of_mem E.fixingSubgroup.one_mem

theorem exists_not_mem (hWE : E.fixingSubgroup.index = 2) :
    ∃ σ, σ ∉ E.fixingSubgroup := by
  by_contra hcon
  have htop : E.fixingSubgroup = ⊤ := eq_top_iff.2 fun σ _ => not_not.1 fun h => hcon ⟨σ, h⟩
  rw [htop, Subgroup.index_top] at hWE
  exact absurd hWE (by norm_num)

variable (R) in
/-- The diagonal coordinates `(x, y)` of the ambient dual group. -/
def amb : ℂˣ × ℂˣ →* ComplexGL R.L.n := (Doubling.graph R.θ).comp pairHom

theorem amb_apply (p : ℂˣ × ℂˣ) : amb R p = Doubling.graph R.θ (unitaryPair p.1 p.2) := rfl

theorem amb_injective : Function.Injective (amb R) := fun p q h => by
  obtain ⟨h1, h2⟩ := unitaryPair_injective (Doubling.graph_injective R.θ h)
  exact Prod.ext h1 h2

theorem continuous_amb : Continuous (amb R) :=
  (Doubling.continuous_graph R.continuous).comp continuous_pairHom

theorem amb_val_zero (p : ℂˣ × ℂˣ) : (amb R p).val (0 : Fin (2+2)) (0 : Fin (2+2)) = p.1 := by
  change (Doubling.pair (unitaryPair p.1 p.2, R.θ (unitaryPair p.1 p.2))).val 0 0 = _
  rw [Doubling.pair_val]
  simp [Doubling.blocks, symm4_zero, unitaryPair_val]

theorem amb_val_one (p : ℂˣ × ℂˣ) : (amb R p).val (1 : Fin (2+2)) (1 : Fin (2+2)) = p.2 := by
  change (Doubling.pair (unitaryPair p.1 p.2, R.θ (unitaryPair p.1 p.2))).val 1 1 = _
  rw [Doubling.pair_val]
  simp [Doubling.blocks, symm4_one, unitaryPair_val]

theorem mem_L_group_iff (hR : IsUnitaryOne E R) (h : ComplexGL R.L.n)
    (σ : Gal(AlgebraicClosure F/F)) :
    (h, σ) ∈ R.L.group ↔ ∃ x y, h = Doubling.graph R.θ (unitaryPair x y * unitaryLift E σ) := by
  refine (Doubling.mem_extension ⟨2, R.base, R.connected⟩ R.θ h σ).trans ?_
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, y, rfl⟩ := (hR.1 g σ).1 hg
    exact ⟨x, y, rfl⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, (hR.1 _ σ).2 ⟨x, y, rfl⟩, rfl⟩

theorem mem_dual_iff (hR : IsUnitaryOne E R) (g : ComplexGL R.L.n) :
    g ∈ R.L.dual ↔ ∃ p, amb R p = g := by
  change (g, 1) ∈ R.L.group ↔ _
  rw [mem_L_group_iff hR]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨(x, y), by rw [amb_apply, lift_one, mul_one]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, by rw [amb_apply, lift_one, mul_one]⟩

theorem amb_mem_dual (hR : IsUnitaryOne E R) (p : ℂˣ × ℂˣ) : amb R p ∈ R.L.dual :=
  (mem_dual_iff hR _).2 ⟨p, rfl⟩

/-- The ambient dual group is the diagonal torus, which is commutative. -/
theorem center_eq_dual (hR : IsUnitaryOne E R) : center R.L.toMatrixLGroup = R.L.dual := by
  apply le_antisymm inf_le_left
  intro g hg
  refine ⟨hg, Subgroup.mem_centralizer_iff.2 fun h hh => ?_⟩
  obtain ⟨p, rfl⟩ := (mem_dual_iff hR g).1 hg
  obtain ⟨q, rfl⟩ := (mem_dual_iff hR h).1 hh
  rw [← map_mul, ← map_mul, mul_comm]

theorem dual_comm (hR : IsUnitaryOne E R) {g h : ComplexGL R.L.n} (hg : g ∈ R.L.dual)
    (hh : h ∈ R.L.dual) : g * h = h * g := by
  obtain ⟨p, rfl⟩ := (mem_dual_iff hR g).1 hg
  obtain ⟨q, rfl⟩ := (mem_dual_iff hR h).1 hh
  rw [← map_mul, ← map_mul, mul_comm]

variable (R) in
/-- The coordinate `t ↦ (t, t⁻¹)` of the endoscopic dual group. -/
def endo : ℂˣ →* ComplexGL R.L.n := (amb R).comp ((MonoidHom.id ℂˣ).prod invMonoidHom)

theorem endo_apply (t : ℂˣ) : endo R t = amb R (t, t⁻¹) := rfl

theorem endo_injective : Function.Injective (endo R) := fun _ _ h =>
  congrArg Prod.fst (amb_injective h)

theorem theta_fixed_iff (hR : IsUnitaryOne E R) (x y : ℂˣ) :
    R.θ (unitaryPair x y) = unitaryPair x y ↔ y = x⁻¹ := by
  rw [theta_pair hR]
  constructor
  · intro h
    rw [← (unitaryPair_injective h).1, inv_inv]
  · rintro rfl
    rw [inv_inv]

theorem mem_Ddual_iff (hR : IsUnitaryOne E R) (g : ComplexGL R.L.n) :
    g ∈ R.D.dual ↔ ∃ t, endo R t = g := by
  change (g, 1) ∈ R.D.group ↔ _
  rw [R.fixed]
  constructor
  · rintro ⟨x, hx, hθ, rfl⟩
    obtain ⟨a, b, rfl⟩ := (hR.1 x 1).1 hx
    rw [lift_one, mul_one] at hθ ⊢
    obtain rfl := (theta_fixed_iff hR a b).1 hθ
    exact ⟨a, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨unitaryPair t t⁻¹, (hR.1 _ 1).2 ⟨t, t⁻¹, by rw [lift_one, mul_one]⟩,
      (theta_fixed_iff hR _ _).2 rfl, rfl⟩

/-- The endoscopic dual group is the antidiagonal torus, which is commutative. -/
theorem centreH_eq (hR : IsUnitaryOne E R) : centreH R.D = R.D.dual := by
  apply le_antisymm inf_le_left
  intro g hg
  refine ⟨hg, Subgroup.mem_centralizer_iff.2 fun h hh => ?_⟩
  exact dual_comm hR (R.D.dual_le hh) (R.D.dual_le hg)

theorem swap_mem_base (hR : IsUnitaryOne E R) {σ : Gal(AlgebraicClosure F/F)}
    (hσ : σ ∉ E.fixingSubgroup) : (Doubling.swap 1, σ) ∈ R.base :=
  (hR.1 _ σ).2 ⟨1, 1, by rw [lift_of_not_mem hσ, unitaryPair_one, one_mul]⟩

theorem swap_mem_D (hR : IsUnitaryOne E R) {σ : Gal(AlgebraicClosure F/F)}
    (hσ : σ ∉ E.fixingSubgroup) : (Doubling.graph R.θ (Doubling.swap 1), σ) ∈ R.D.group :=
  (R.fixed _ σ).2 ⟨_, swap_mem_base hR hσ, theta_swap hR, rfl⟩

theorem graph_comm_iff (a b : ComplexGL 2) :
    Doubling.graph R.θ a * Doubling.graph R.θ b = Doubling.graph R.θ b * Doubling.graph R.θ a ↔
      a * b = b * a := by
  rw [← map_mul, ← map_mul]
  exact (Doubling.graph_injective R.θ).eq_iff

theorem endo_apply' (t : ℂˣ) : endo R t = Doubling.graph R.θ (unitaryPair t t⁻¹) := rfl

/-! ### The fixed centres -/

theorem mem_fixedG_iff (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (g : ComplexGL R.L.n) :
    g ∈ fixedG R.L ↔ ∃ x, g = Doubling.graph R.θ (unitaryPair x x) := by
  constructor
  · intro hg
    obtain ⟨hgd, hc⟩ := Subgroup.mem_inf.1 hg
    have hc' := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 hc)
    obtain ⟨σ, hσ⟩ := exists_not_mem hWE
    obtain ⟨⟨x, y⟩, rfl⟩ := (mem_dual_iff hR g).1 hgd
    have h1 := congrArg Prod.fst (hc' _ (R.D.le (swap_mem_D hR hσ)))
    simp only [MonoidHom.inl_apply] at h1
    obtain rfl := (swap_comm_iff x y).1 ((graph_comm_iff _ _).1 h1)
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine Subgroup.mem_inf.2 ⟨amb_mem_dual hR (x, x), Subgroup.mem_comap.2
      (Subgroup.mem_centralizer_iff.2 fun h hh => ?_)⟩
    obtain ⟨h1, σ⟩ := h
    obtain ⟨a, b, rfl⟩ := (mem_L_group_iff hR h1 σ).1 hh
    refine Prod.ext ?_ (show σ * 1 = 1 * σ by rw [mul_one, one_mul])
    simp only [Prod.fst_mul]
    refine (graph_comm_iff _ _).2 ?_
    have hs : unitaryLift E σ * unitaryPair x x = unitaryPair x x * unitaryLift E σ := by
      by_cases hσ : σ ∈ E.fixingSubgroup
      · rw [lift_of_mem hσ, one_mul, mul_one]
      · rw [lift_of_not_mem hσ]
        exact (swap_comm_iff x x).2 rfl
    rw [mul_assoc, hs, ← mul_assoc, unitaryPair_comm, mul_assoc]

theorem pm_iff (g : ComplexGL R.L.n) :
    (∃ t : ℂˣ, t⁻¹ = t ∧ g = Doubling.graph R.θ (unitaryPair t t)) ↔
      g = 1 ∨ g = Doubling.graph R.θ (unitaryPair (-1) (-1)) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases eq_one_or_neg_one_of_inv_eq ht with rfl | rfl
    · left
      rw [unitaryPair_one, map_one]
      exact rfl
    · right
      rfl
  · rintro (rfl | rfl)
    · exact ⟨1, inv_one, by rw [unitaryPair_one, map_one]; exact rfl⟩
    · exact ⟨-1, neg_one_inv, rfl⟩

theorem mem_fixedH_iff' (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (g : ComplexGL R.L.n) :
    g ∈ fixedH R.D ↔ ∃ t : ℂˣ, t⁻¹ = t ∧ g = Doubling.graph R.θ (unitaryPair t t) := by
  constructor
  · intro hg
    obtain ⟨hgd, hc⟩ := Subgroup.mem_inf.1 hg
    have hc' := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 hc)
    obtain ⟨σ, hσ⟩ := exists_not_mem hWE
    obtain ⟨t, rfl⟩ := (mem_Ddual_iff hR g).1 hgd
    have h1 := congrArg Prod.fst (hc' _ (swap_mem_D hR hσ))
    simp only [MonoidHom.inl_apply] at h1
    have ht := (swap_comm_iff t t⁻¹).1 ((graph_comm_iff _ _).1 h1)
    refine ⟨t, ht.symm, ?_⟩
    rw [endo_apply', ← ht]
  · rintro ⟨t, ht, rfl⟩
    have hG := (mem_fixedG_iff hR hWE _).2 ⟨t, rfl⟩
    refine Subgroup.mem_inf.2 ⟨(mem_Ddual_iff hR _).2 ⟨t, by rw [endo_apply', ht]⟩,
      Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 fun h hh => ?_)⟩
    exact Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hG).2) h
      (R.D.le hh)

theorem mem_fixedH_iff (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (g : ComplexGL R.L.n) :
    g ∈ fixedH R.D ↔ g = 1 ∨ g = Doubling.graph R.θ (unitaryPair (-1) (-1)) :=
  (mem_fixedH_iff' hR hWE g).trans (pm_iff g)

variable (R) in
/-- The diagonal coordinate `x ↦ (x, x)` of the fixed ambient centre. -/
def diagHom : ℂˣ →* ComplexGL R.L.n := (amb R).comp ((MonoidHom.id ℂˣ).prod (MonoidHom.id ℂˣ))

theorem diagHom_apply (x : ℂˣ) : diagHom R x = Doubling.graph R.θ (unitaryPair x x) := rfl

theorem fixedG_coe (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    ((fixedG R.L : Subgroup _) : Set (ComplexGL R.L.n)) = Set.range (diagHom R) := by
  ext g
  rw [SetLike.mem_coe, mem_fixedG_iff hR hWE, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

theorem fixedG_connected (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    ConnectedSpace (fixedG R.L) := by
  have h : IsConnected ((fixedG R.L : Subgroup _) : Set (ComplexGL R.L.n)) := by
    rw [fixedG_coe hR hWE]
    exact isConnected_range (continuous_amb.comp (continuous_id.prodMk continuous_id))
  exact isConnected_iff_connectedSpace.1 h

theorem neutral_eq_self {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : Subgroup A) [ConnectedSpace U] : neutral U = U := by
  have h : Subgroup.connectedComponentOfOne U = ⊤ := by
    ext x
    simp only [Subgroup.mem_top, iff_true]
    change x ∈ connectedComponent (1 : U)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  rw [neutral, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem neutral_fixedG (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    neutral (fixedG R.L) = fixedG R.L :=
  haveI := fixedG_connected hR hWE
  neutral_eq_self _

theorem swap2_comm_iff (hR : IsUnitaryOne E R) (x : ℂˣ) :
    Doubling.swap 2 * Doubling.graph R.θ (unitaryPair x x) =
      Doubling.graph R.θ (unitaryPair x x) * Doubling.swap 2 ↔ x⁻¹ = x := by
  rw [← mul_inv_eq_iff_eq_mul, Doubling.graph_conj R.involutive, theta_pair hR,
    (Doubling.graph_injective R.θ).eq_iff]
  constructor
  · intro h
    exact (unitaryPair_injective h).1
  · intro h
    rw [h]

theorem mem_kappaG_iff (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (g : ComplexGL R.L.n) :
    g ∈ kappaG R.L ↔ g = 1 ∨ g = Doubling.graph R.θ (unitaryPair (-1) (-1)) := by
  refine Iff.trans ?_ (pm_iff g)
  unfold kappaG
  rw [neutral_fixedG hR hWE, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    mem_fixedG_iff hR hWE]
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, (swap2_comm_iff hR x).1 h.symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, ((swap2_comm_iff hR x).2 hx).symm⟩

theorem mem_overlap_iff (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (g : ComplexGL R.L.n) :
    g ∈ overlap R.D ↔ g = 1 ∨ g = Doubling.graph R.θ (unitaryPair (-1) (-1)) := by
  refine Iff.trans ?_ (pm_iff g)
  unfold overlap
  rw [neutral_fixedG hR hWE, centreH_eq hR, Subgroup.mem_inf, mem_fixedG_iff hR hWE,
    mem_Ddual_iff hR]
  constructor
  · rintro ⟨⟨x, rfl⟩, t, ht⟩
    rw [endo_apply'] at ht
    obtain ⟨h1, h2⟩ := unitaryPair_injective (Doubling.graph_injective R.θ ht)
    subst h1
    exact ⟨t, h2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, x, by rw [endo_apply', hx]⟩

theorem isElliptic (hR : IsUnitaryOne E R) : R.D.IsElliptic := fun g hg => by
  have h := (connectedComponentIn_subset _ _ hg).1
  rw [SetLike.mem_coe, center_eq_dual hR]
  exact R.D.dual_le h

/-! ### Automorphisms -/

theorem swap_graph_inv (hR : IsUnitaryOne E R) (x : ℂˣ) :
    Doubling.swap 2 * (Doubling.graph R.θ (unitaryPair x x))⁻¹ =
      Doubling.graph R.θ (unitaryPair x x) * Doubling.swap 2 := by
  apply mul_inv_eq_iff_eq_mul.1
  rw [← map_inv, Doubling.graph_conj R.involutive, unitaryPair_inv, theta_pair hR, inv_inv]

theorem graph_conj_swap (hR : IsUnitaryOne E R) (x : ℂˣ) :
    Doubling.graph R.θ (unitaryPair x x) * Doubling.swap 2 *
        (Doubling.graph R.θ (unitaryPair x x))⁻¹ =
      Doubling.graph R.θ (unitaryPair x x) * Doubling.graph R.θ (unitaryPair x x) *
        Doubling.swap 2 := by
  rw [mul_assoc, swap_graph_inv hR x, ← mul_assoc]

theorem fixedG_le_aut (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    fixedG R.L ≤ R.D.aut := by
  intro g hg
  obtain ⟨hgd, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨x, rfl⟩ := (mem_fixedG_iff hR hWE _).1 hg
  refine ⟨hgd, Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.centralizer_le_normalizer _ (Subgroup.centralizer_le R.D.le
      (Subgroup.mem_comap.1 hc))),
    Doubling.graph R.θ (unitaryPair x x) * Doubling.graph R.θ (unitaryPair x x), ?_, ?_⟩
  · rw [center_eq_dual hR]
    exact R.L.dual.mul_mem hgd hgd
  · rw [R.element]
    exact graph_conj_swap hR x

theorem exists_sqrt (z : ℂˣ) : ∃ r : ℂˣ, r * r = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) two_pos
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact z.ne_zero (by rw [← hw]; ring)
  exact ⟨Units.mk0 w hw0, Units.ext (by simp [← hw, sq])⟩

theorem dual_le_sup (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    R.L.dual ≤ R.D.dual ⊔ fixedG R.L := by
  intro g hg
  obtain ⟨⟨x, y⟩, rfl⟩ := (mem_dual_iff hR g).1 hg
  obtain ⟨r, hr⟩ := exists_sqrt (x * y)
  have hp : ((x, y) : ℂˣ × ℂˣ) = (x * r⁻¹, (x * r⁻¹)⁻¹) * (r, r) := by
    refine Prod.ext (by simp) ?_
    change y = (x * r⁻¹)⁻¹ * r
    rw [_root_.mul_inv_rev, inv_inv, mul_comm r x⁻¹, mul_assoc, hr, inv_mul_cancel_left]
  rw [hp, map_mul]
  exact Subgroup.mul_mem_sup ((mem_Ddual_iff hR _).2 ⟨x * r⁻¹, rfl⟩)
    ((mem_fixedG_iff hR hWE _).2 ⟨r, rfl⟩)

theorem aut_eq (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    R.D.aut = R.D.dual ⊔ fixedG R.L :=
  le_antisymm (fun _ hg => dual_le_sup hR hWE hg.1)
    (sup_le R.D.dual_le_aut (fixedG_le_aut hR hWE))

theorem aut_eq_dual (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    R.D.aut = R.L.dual :=
  le_antisymm (fun _ hg => hg.1) fun _ hg => (aut_eq hR hWE).symm ▸ dual_le_sup hR hWE hg

theorem outKernel_eq (hR : IsUnitaryOne E R) : R.D.outKernel = R.D.aut := by
  refine le_antisymm R.D.outKernel_le_aut fun x hx => ⟨hx, 1, R.D.dual.one_mem, fun y hy => ?_⟩
  rw [dual_comm hR hx.1 (R.D.dual_le hy), mul_inv_cancel_right, one_mul, inv_one, mul_one]

theorem dual_isConnected : IsConnected ((R.L.dual : Subgroup _) : Set (ComplexGL R.L.n)) :=
  R.L.connected

theorem aut_connected (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    ConnectedSpace R.D.aut := by
  have h : IsConnected ((R.D.aut : Subgroup _) : Set (ComplexGL R.L.n)) := by
    rw [aut_eq_dual hR hWE]
    exact dual_isConnected
  exact isConnected_iff_connectedSpace.1 h

theorem autModDual_connected (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    ConnectedSpace R.D.AutModDual :=
  haveI := aut_connected hR hWE
  QuotientGroup.mk_surjective.connectedSpace continuous_quot_mk

theorem centralLifts_connected (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    ConnectedSpace (centralLifts R.D) := by
  have h : IsConnected ((centralLifts R.D : Subgroup _) : Set (ComplexGL R.L.n)) := by
    rw [centralLifts, center_eq_dual hR, aut_eq_dual hR hWE, inf_idem]
    exact dual_isConnected
  exact isConnected_iff_connectedSpace.1 h

theorem centralQuotient_connected (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    ConnectedSpace (centralQuotient R.D) :=
  haveI := centralLifts_connected hR hWE
  QuotientGroup.mk_surjective.connectedSpace continuous_quot_mk

theorem simpleGeometry (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2) :
    SimpleGeometry R :=
  ⟨isElliptic hR, fixedG_connected hR hWE,
    Subgroup.ext fun g => (mem_fixedH_iff hR hWE g).trans (mem_kappaG_iff hR hWE g).symm,
    Subgroup.ext fun g => (mem_fixedH_iff hR hWE g).trans (mem_overlap_iff hR hWE g).symm,
    aut_eq hR hWE, outKernel_eq hR, autModDual_connected hR hWE,
    centralQuotient_connected hR hWE⟩

end Groups

/-! ### The Galois actions on the character lattices -/

section Reps

open scoped Classical

variable {W : Type*} [Group W] (WE : Subgroup W) (hWE : WE.index = 2)

/-- The permutation representation of `W` on `ℤ × ℤ`: trivial on `WE`, swapping the two
factors off `WE`. -/
def swapRep : Representation ℤ W (ℤ × ℤ) where
  toFun w := if w ∈ WE then LinearMap.id else (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' x y := by
    have h := Subgroup.mul_mem_iff_of_index_two hWE (a := x) (b := y)
    apply LinearMap.ext
    rintro ⟨m, n⟩
    by_cases hx : x ∈ WE <;> by_cases hy : y ∈ WE <;> simp [hx, hy] at h ⊢ <;> simp [h]

theorem swapRep_of_mem {σ : W} (hσ : σ ∈ WE) (p : ℤ × ℤ) : swapRep WE hWE σ p = p := by
  simp [swapRep, hσ]

theorem swapRep_of_not_mem {σ : W} (hσ : σ ∉ WE) (m n : ℤ) :
    swapRep WE hWE σ (m, n) = (n, m) := by
  simp [swapRep, hσ]

theorem swapRep_ker : (swapRep WE hWE).ker = WE := by
  ext σ
  rw [MonoidHom.mem_ker]
  by_cases hσ : σ ∈ WE
  · simp only [hσ, iff_true]
    exact LinearMap.ext fun p => swapRep_of_mem WE hWE hσ p
  · simp only [hσ, iff_false]
    intro h
    have := LinearMap.congr_fun h (1, 0)
    rw [swapRep_of_not_mem WE hWE hσ] at this
    simp at this

/-- The sign representation of `W` on `ℤ` with kernel `WE`. -/
def signRep : Representation ℤ W ℤ where
  toFun w := if w ∈ WE then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h := Subgroup.mul_mem_iff_of_index_two hWE (a := x) (b := y)
    by_cases hx : x ∈ WE <;> by_cases hy : y ∈ WE <;> simp [hx, hy] at h ⊢ <;> simp [h]

theorem signRep_of_mem {σ : W} (hσ : σ ∈ WE) (m : ℤ) : signRep WE hWE σ m = m := by
  simp [signRep, hσ]

theorem signRep_of_not_mem {σ : W} (hσ : σ ∉ WE) (m : ℤ) : signRep WE hWE σ m = -m := by
  simp [signRep, hσ]

theorem signRep_ker : (signRep WE hWE).ker = WE := by
  ext σ
  rw [MonoidHom.mem_ker]
  by_cases hσ : σ ∈ WE
  · simp only [hσ, iff_true]
    exact LinearMap.ext fun m => signRep_of_mem WE hWE hσ m
  · simp only [hσ, iff_false]
    intro h
    have := LinearMap.congr_fun h 1
    rw [signRep_of_not_mem WE hWE hσ] at this
    norm_num at this

end Reps

/-- Evaluation of the characters `(m, n) ↦ x ^ m * y ^ n` of `ℤ × ℤ` at `(x, y)`. -/
def charEval : (ℂˣ × ℂˣ) ≃* (Multiplicative (ℤ × ℤ) →* ℂˣ) where
  toFun p :=
    { toFun := fun m => p.1 ^ (toAdd m).1 * p.2 ^ (toAdd m).2
      map_one' := by simp
      map_mul' := fun m n => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact mul_mul_mul_comm _ _ _ _ }
  invFun φ := (φ (ofAdd (1, 0)), φ (ofAdd (0, 1)))
  left_inv p := by simp
  right_inv φ := MonoidHom.ext fun m => by
    have hm : m = ofAdd ((1 : ℤ), (0 : ℤ)) ^ (toAdd m).1 * ofAdd ((0 : ℤ), (1 : ℤ)) ^ (toAdd m).2 := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      apply toAdd.injective
      ext <;> simp
    show φ (ofAdd (1, 0)) ^ (toAdd m).1 * φ (ofAdd (0, 1)) ^ (toAdd m).2 = φ m
    conv_rhs => rw [hm]
    rw [map_mul, map_zpow, map_zpow]
  map_mul' p q := MonoidHom.ext fun m => by
    show (p.1 * q.1) ^ (toAdd m).1 * (p.2 * q.2) ^ (toAdd m).2 =
      p.1 ^ (toAdd m).1 * p.2 ^ (toAdd m).2 * (q.1 ^ (toAdd m).1 * q.2 ^ (toAdd m).2)
    rw [mul_zpow, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _

theorem charEval_apply (p : ℂˣ × ℂˣ) (m n : ℤ) : charEval p (ofAdd (m, n)) = p.1 ^ m * p.2 ^ n :=
  rfl

/-! ### The two centres in coordinates -/

section Global

variable {F : Type} [Field F] {E : IntermediateField F (AlgebraicClosure F)}
  {R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2}

theorem continuous_entry (i j : Fin (2+2)) : Continuous fun g : ComplexGL (2+2) => g.val i j :=
  Units.continuous_val.matrix_elem i j

theorem continuous_center_entry (i j : Fin (2+2)) :
    Continuous fun z : center R.L.toMatrixLGroup => z.val.val i j :=
  (continuous_entry i j).comp continuous_subtype_val

theorem mem_center_iff (hR : IsUnitaryOne E R) (g : ComplexGL R.L.n) :
    g ∈ center R.L.toMatrixLGroup ↔ ∃ p, amb R p = g := by
  rw [center_eq_dual hR]
  exact mem_dual_iff hR g

/-- The diagonal coordinates of the ambient centre. -/
def centerCoords (hR : IsUnitaryOne E R) : center R.L.toMatrixLGroup ≃* ℂˣ × ℂˣ :=
  (MulEquiv.subgroupCongr (Subgroup.ext fun g =>
    (mem_center_iff hR g).trans MonoidHom.mem_range.symm)).trans
    (MonoidHom.ofInjective amb_injective).symm

theorem amb_centerCoords (hR : IsUnitaryOne E R) (z : center R.L.toMatrixLGroup) :
    amb R (centerCoords hR z) = z.val :=
  (MonoidHom.ofInjective_apply amb_injective).symm.trans
    (congrArg Subtype.val ((MonoidHom.ofInjective amb_injective).apply_symm_apply _))

theorem centerCoords_amb (hR : IsUnitaryOne E R) (p : ℂˣ × ℂˣ)
    (h : amb R p ∈ center R.L.toMatrixLGroup) : centerCoords hR ⟨amb R p, h⟩ = p :=
  amb_injective (amb_centerCoords hR ⟨amb R p, h⟩)

theorem centerCoords_fst (hR : IsUnitaryOne E R) (z : center R.L.toMatrixLGroup) :
    (((centerCoords hR z).1 : ℂˣ) : ℂ) = z.val.val (0 : Fin (2+2)) (0 : Fin (2+2)) := by
  rw [← amb_val_zero (R := R) (centerCoords hR z), amb_centerCoords]

theorem centerCoords_snd (hR : IsUnitaryOne E R) (z : center R.L.toMatrixLGroup) :
    (((centerCoords hR z).2 : ℂˣ) : ℂ) = z.val.val (1 : Fin (2+2)) (1 : Fin (2+2)) := by
  rw [← amb_val_one (R := R) (centerCoords hR z), amb_centerCoords]

theorem continuous_centerCoords_fst (hR : IsUnitaryOne E R) :
    Continuous fun z => (centerCoords hR z).1 := by
  rw [Units.continuous_iff]
  refine ⟨(continuous_center_entry 0 0).congr fun z => (centerCoords_fst hR z).symm,
    ((continuous_center_entry 0 0).comp continuous_inv).congr fun z => ?_⟩
  change (z⁻¹).val.val (0 : Fin (2+2)) (0 : Fin (2+2)) = (((centerCoords hR z).1)⁻¹ : ℂˣ)
  rw [← centerCoords_fst, map_inv, Prod.fst_inv]

theorem continuous_centerCoords_snd (hR : IsUnitaryOne E R) :
    Continuous fun z => (centerCoords hR z).2 := by
  rw [Units.continuous_iff]
  refine ⟨(continuous_center_entry 1 1).congr fun z => (centerCoords_snd hR z).symm,
    ((continuous_center_entry 1 1).comp continuous_inv).congr fun z => ?_⟩
  change (z⁻¹).val.val (1 : Fin (2+2)) (1 : Fin (2+2)) = (((centerCoords hR z).2)⁻¹ : ℂˣ)
  rw [← centerCoords_snd, map_inv, Prod.snd_inv]

theorem continuous_centerCoords (hR : IsUnitaryOne E R) : Continuous (centerCoords hR) :=
  (continuous_centerCoords_fst hR).prodMk (continuous_centerCoords_snd hR)

/-- Character evaluation on the ambient centre. -/
def ambientEval (hR : IsUnitaryOne E R) :
    center R.L.toMatrixLGroup ≃* (Multiplicative (ℤ × ℤ) →* ℂˣ) :=
  (centerCoords hR).trans charEval

theorem ambientEval_apply (hR : IsUnitaryOne E R) (z : center R.L.toMatrixLGroup) (m n : ℤ) :
    ambientEval hR z (ofAdd (m, n)) = (centerCoords hR z).1 ^ m * (centerCoords hR z).2 ^ n :=
  rfl

theorem isInducing_ambientEval (hR : IsUnitaryOne E R) :
    Topology.IsInducing fun z : center R.L.toMatrixLGroup =>
      fun m : ℤ × ℤ => ambientEval hR z (ofAdd m) := by
  let ψ : (ℤ × ℤ → ℂˣ) → center R.L.toMatrixLGroup := fun f =>
    ⟨amb R (f (1, 0), f (0, 1)), (mem_center_iff hR _).2 ⟨_, rfl⟩⟩
  have hψ : Continuous ψ :=
    Continuous.subtype_mk (continuous_amb.comp
      ((continuous_apply ((1 : ℤ), (0 : ℤ)) : Continuous fun f : ℤ × ℤ → ℂˣ => f (1, 0)).prodMk
        (continuous_apply ((0 : ℤ), (1 : ℤ)) : Continuous fun f : ℤ × ℤ → ℂˣ => f (0, 1)))) _
  have hinv : Function.LeftInverse ψ fun z m => ambientEval hR z (ofAdd m) := fun z =>
    Subtype.ext (by
      show amb R (ambientEval hR z (ofAdd (1, 0)), ambientEval hR z (ofAdd (0, 1))) = z.val
      rw [ambientEval_apply, ambientEval_apply]
      simp only [zpow_one, zpow_zero, mul_one, one_mul, Prod.mk.eta]
      exact amb_centerCoords hR z)
  refine (hinv.isEmbedding hψ ?_).isInducing
  refine continuous_pi fun m => ?_
  have hc := continuous_centerCoords hR
  exact ((continuous_fst.comp hc).zpow m.1).mul ((continuous_snd.comp hc).zpow m.2)

theorem conj_pair_of_eq {l : ComplexGL 2} {x y x' y' : ℂˣ}
    (h : l * unitaryPair x y * l⁻¹ = unitaryPair x' y') (a b : ℂˣ) :
    unitaryPair a b * l * unitaryPair x y * (unitaryPair a b * l)⁻¹ = unitaryPair x' y' := by
  rw [show unitaryPair a b * l * unitaryPair x y * (unitaryPair a b * l)⁻¹ =
      unitaryPair a b * (l * unitaryPair x y * l⁻¹) * (unitaryPair a b)⁻¹ by group, h,
    unitaryPair_comm, mul_inv_cancel_right]

open scoped Classical in
/-- Conjugation by an element of the L-group over `σ` on the diagonal torus. -/
theorem amb_conj (hR : IsUnitaryOne E R) {h : ComplexGL R.L.n} {σ : Gal(AlgebraicClosure F/F)}
    (hb : (h, σ) ∈ R.L.group) (x y : ℂˣ) :
    h * amb R (x, y) * h⁻¹ = if σ ∈ E.fixingSubgroup then amb R (x, y) else amb R (y, x) := by
  obtain ⟨a, b, rfl⟩ := (mem_L_group_iff hR h σ).1 hb
  by_cases hσ : σ ∈ E.fixingSubgroup
  · simp only [hσ, ↓reduceIte]
    have := conj_pair_of_eq (show unitaryLift E σ * unitaryPair x y * (unitaryLift E σ)⁻¹ =
      unitaryPair x y by rw [lift_of_mem hσ, one_mul, inv_one, mul_one]) a b
    change Doubling.graph R.θ _ * Doubling.graph R.θ (unitaryPair x y) *
      (Doubling.graph R.θ _)⁻¹ = Doubling.graph R.θ (unitaryPair x y)
    rw [← map_mul, ← map_inv, ← map_mul, this]
  · simp only [hσ, ↓reduceIte]
    have := conj_pair_of_eq (show unitaryLift E σ * unitaryPair x y * (unitaryLift E σ)⁻¹ =
      unitaryPair y x by rw [lift_of_not_mem hσ]; exact swap_conj_pair x y) a b
    change Doubling.graph R.θ _ * Doubling.graph R.θ (unitaryPair x y) *
      (Doubling.graph R.θ _)⁻¹ = Doubling.graph R.θ (unitaryPair y x)
    rw [← map_mul, ← map_inv, ← map_mul, this]

/-- The ambient character module `ℤ × ℤ` with the permutation action. -/
def ambientModel (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (hopen : IsOpen (E.fixingSubgroup : Set Gal(AlgebraicClosure F/F))) :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) R.L.group
      (center R.L.toMatrixLGroup) where
  M := ℤ × ℤ
  ρ := swapRep E.fixingSubgroup hWE
  smooth := by
    rw [swapRep_ker]
    exact hopen
  eval := ambientEval hR
  inducing := isInducing_ambientEval hR
  action := fun b hb z => by
    obtain ⟨h, σ⟩ := b
    have hc := amb_conj hR hb (centerCoords hR z).1 (centerCoords hR z).2
    rw [Prod.mk.eta, amb_centerCoords] at hc
    by_cases hσ : σ ∈ E.fixingSubgroup
    · simp only [hσ, ↓reduceIte] at hc
      refine ⟨z, hc.symm, fun m => ?_⟩
      rw [MonoidHom.id_apply, swapRep_of_mem _ hWE hσ]
    · simp only [hσ, ↓reduceIte] at hc
      refine ⟨⟨amb R ((centerCoords hR z).2, (centerCoords hR z).1),
        (mem_center_iff hR _).2 ⟨_, rfl⟩⟩, hc.symm, fun m => ?_⟩
      obtain ⟨m, n⟩ := m
      rw [MonoidHom.id_apply, swapRep_of_not_mem _ hWE hσ, ambientEval_apply, ambientEval_apply,
        centerCoords_amb, mul_comm]

theorem mem_centreH_iff (hR : IsUnitaryOne E R) (g : ComplexGL R.L.n) :
    g ∈ centreH R.D ↔ ∃ t, endo R t = g := by
  rw [centreH_eq hR]
  exact mem_Ddual_iff hR g

/-- The coordinate `t` of the endoscopic centre, whose elements are `diag(t, t⁻¹)`. -/
def centreHCoords (hR : IsUnitaryOne E R) : centreH R.D ≃* ℂˣ :=
  (MulEquiv.subgroupCongr (Subgroup.ext fun g =>
    (mem_centreH_iff hR g).trans MonoidHom.mem_range.symm)).trans
    (MonoidHom.ofInjective endo_injective).symm

theorem endo_centreHCoords (hR : IsUnitaryOne E R) (z : centreH R.D) :
    endo R (centreHCoords hR z) = z.val :=
  (MonoidHom.ofInjective_apply endo_injective).symm.trans
    (congrArg Subtype.val ((MonoidHom.ofInjective endo_injective).apply_symm_apply _))

theorem centreHCoords_val (hR : IsUnitaryOne E R) (z : centreH R.D) :
    ((centreHCoords hR z : ℂˣ) : ℂ) = z.val.val (0 : Fin (2+2)) (0 : Fin (2+2)) := by
  rw [← endo_centreHCoords hR z, endo_apply]
  exact (amb_val_zero (centreHCoords hR z, (centreHCoords hR z)⁻¹)).symm

theorem centreHCoords_inv_val (hR : IsUnitaryOne E R) (z : centreH R.D) :
    (((centreHCoords hR z)⁻¹ : ℂˣ) : ℂ) = z.val.val (1 : Fin (2+2)) (1 : Fin (2+2)) := by
  rw [← endo_centreHCoords hR z, endo_apply]
  exact (amb_val_one (centreHCoords hR z, (centreHCoords hR z)⁻¹)).symm

theorem continuous_centreHCoords (hR : IsUnitaryOne E R) : Continuous (centreHCoords hR) := by
  have hent : ∀ i j : Fin (2+2), Continuous fun z : centreH R.D => z.val.val i j := fun i j =>
    (continuous_entry i j).comp continuous_subtype_val
  rw [Units.continuous_iff]
  exact ⟨(hent 0 0).congr fun z => (centreHCoords_val hR z).symm,
    (hent 1 1).congr fun z => (centreHCoords_inv_val hR z).symm⟩

/-- Character evaluation on the endoscopic centre. -/
def endoEval (hR : IsUnitaryOne E R) : centreH R.D ≃* (Multiplicative ℤ →* ℂˣ) :=
  (centreHCoords hR).trans (zpowersMulHom ℂˣ)

theorem endoEval_apply (hR : IsUnitaryOne E R) (z : centreH R.D) (m : ℤ) :
    endoEval hR z (ofAdd m) = centreHCoords hR z ^ m :=
  rfl

theorem continuous_endo : Continuous (endo R) :=
  continuous_amb.comp (continuous_id.prodMk continuous_inv)

theorem isInducing_endoEval (hR : IsUnitaryOne E R) :
    Topology.IsInducing fun z : centreH R.D => fun m : ℤ => endoEval hR z (ofAdd m) := by
  let ψ : (ℤ → ℂˣ) → centreH R.D := fun f =>
    ⟨endo R (f 1), (mem_centreH_iff hR _).2 ⟨_, rfl⟩⟩
  have hψ : Continuous ψ :=
    Continuous.subtype_mk (continuous_endo.comp (continuous_apply (1 : ℤ))) _
  have hinv : Function.LeftInverse ψ fun z m => endoEval hR z (ofAdd m) := fun z =>
    Subtype.ext (by
      show endo R (centreHCoords hR z ^ (1 : ℤ)) = z.val
      rw [zpow_one]
      exact endo_centreHCoords hR z)
  refine (hinv.isEmbedding hψ ?_).isInducing
  exact continuous_pi fun m => (continuous_centreHCoords hR).zpow m

/-- The endoscopic character module `ℤ` with the sign action. -/
def endoModel (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (hopen : IsOpen (E.fixingSubgroup : Set Gal(AlgebraicClosure F/F))) :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) R.D.group (centreH R.D) where
  M := ℤ
  ρ := signRep E.fixingSubgroup hWE
  smooth := by
    rw [signRep_ker]
    exact hopen
  eval := endoEval hR
  inducing := isInducing_endoEval hR
  action := fun b hb z => by
    obtain ⟨h, σ⟩ := b
    have hc := amb_conj hR (R.D.le hb) (centreHCoords hR z) (centreHCoords hR z)⁻¹
    rw [← endo_apply, endo_centreHCoords] at hc
    by_cases hσ : σ ∈ E.fixingSubgroup
    · simp only [hσ, ↓reduceIte] at hc
      refine ⟨z, hc.symm, fun m => ?_⟩
      rw [MonoidHom.id_apply, signRep_of_mem _ hWE hσ]
    · simp only [hσ, ↓reduceIte] at hc
      refine ⟨z⁻¹, ?_, fun m => ?_⟩
      · rw [hc, Subgroup.coe_inv, ← endo_centreHCoords hR z, endo_apply, ← map_inv, Prod.inv_mk,
          inv_inv]
      · rw [MonoidHom.id_apply, signRep_of_not_mem _ hWE hσ, map_inv, MonoidHom.inv_apply,
          ofAdd_neg, map_inv, inv_inv]

/-! ### The twist, the split lattice and the global data -/

/-- The action `(m, n) ↦ (-n, -m)` of the twist on the ambient characters. -/
def pullEquiv : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) := (LinearEquiv.prodComm ℤ ℤ ℤ).trans (LinearEquiv.neg ℤ)

theorem pullEquiv_apply (m n : ℤ) : pullEquiv (m, n) = (-n, -m) := rfl

theorem twist_conj_graph (hR : IsUnitaryOne E R) (x y : ℂˣ) :
    Doubling.swap 2 * Doubling.graph R.θ (unitaryPair x y) * (Doubling.swap 2)⁻¹ =
      Doubling.graph R.θ (unitaryPair y⁻¹ x⁻¹) := by
  rw [Doubling.graph_conj R.involutive, theta_pair hR]

theorem twist_exists (hR : IsUnitaryOne E R) (z : center R.L.toMatrixLGroup) :
    ∃ y : center R.L.toMatrixLGroup, y.val = R.L.twist * z.val * R.L.twist⁻¹ ∧
      ∀ m, ambientEval hR y (ofAdd m) = ambientEval hR z (ofAdd (pullEquiv m)) := by
  refine ⟨⟨amb R ((centerCoords hR z).2⁻¹, (centerCoords hR z).1⁻¹),
    (mem_center_iff hR _).2 ⟨_, rfl⟩⟩, ?_, fun m => ?_⟩
  · rw [← amb_centerCoords hR z]
    exact (twist_conj_graph hR _ _).symm
  · obtain ⟨m, n⟩ := m
    rw [pullEquiv_apply, ambientEval_apply, ambientEval_apply, centerCoords_amb, zpow_neg,
      zpow_neg, inv_zpow', inv_zpow', mul_comm]
    simp only [zpow_neg]

section Split

variable (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
  (hopen : IsOpen (E.fixingSubgroup : Set Gal(AlgebraicClosure F/F)))

/-- Restriction of the ambient characters to the split lattice. -/
def ambSplit : (ℤ × ℤ) →ₗ[ℤ] (ambientModel hR hWE hopen).splitLattice :=
  (ambientModel hR hWE hopen).splitMap

theorem ambSplit_surjective : Function.Surjective (ambSplit hR hWE hopen) :=
  (Submodule.mkQ_surjective _).comp
    (Representation.Coinvariants.mk_surjective (swapRep E.fixingSubgroup hWE))

theorem ambSplit_swap (m n : ℤ) : ambSplit hR hWE hopen (n, m) = ambSplit hR hWE hopen (m, n) := by
  obtain ⟨σ, hσ⟩ := exists_not_mem hWE
  have h := Representation.Coinvariants.mk_self_apply (swapRep E.fixingSubgroup hWE) σ (m, n)
  rw [swapRep_of_not_mem _ hWE hσ] at h
  exact congrArg
    (Submodule.torsion ℤ (Representation.Coinvariants (swapRep E.fixingSubgroup hWE))).mkQ h

theorem ambSplit_eq (m n : ℤ) : ambSplit hR hWE hopen (m, n) = ambSplit hR hWE hopen (m + n, 0) := by
  have h1 : ((m, n) : ℤ × ℤ) = (m, 0) + (0, n) := by simp
  have h2 : ((m + n, 0) : ℤ × ℤ) = (m, 0) + (n, 0) := by simp
  rw [h1, h2, map_add, map_add, ambSplit_swap hR hWE hopen n 0]

/-- The sum of the two coordinates, invariant under the permutation action. -/
def sumMap : (ℤ × ℤ) →ₗ[ℤ] ℤ := LinearMap.coprod LinearMap.id LinearMap.id

theorem sumMap_apply (m n : ℤ) : sumMap (m, n) = m + n := rfl

omit hR hopen in
theorem sumMap_comp (σ : Gal(AlgebraicClosure F/F)) :
    sumMap ∘ₗ swapRep E.fixingSubgroup hWE σ = sumMap := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨m, n⟩ := p
  rw [LinearMap.comp_apply]
  by_cases hσ : σ ∈ E.fixingSubgroup
  · rw [swapRep_of_mem _ hWE hσ]
  · rw [swapRep_of_not_mem _ hWE hσ, sumMap_apply, sumMap_apply, add_comm]

omit hR hopen in
/-- The sum map on the coinvariants. -/
def coLift : Representation.Coinvariants (swapRep E.fixingSubgroup hWE) →ₗ[ℤ] ℤ :=
  Representation.Coinvariants.lift _ sumMap (sumMap_comp hWE)

omit hR hopen in
theorem torsion_le_ker :
    Submodule.torsion ℤ (Representation.Coinvariants (swapRep E.fixingSubgroup hWE)) ≤
      LinearMap.ker (coLift hWE) := by
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h := congrArg (coLift hWE) ha
  rw [map_zero, Submonoid.smul_def, map_smul, smul_eq_mul] at h
  exact LinearMap.mem_ker.2 ((mul_eq_zero.1 h).resolve_left (nonZeroDivisors.coe_ne_zero a))

/-- The sum map on the split lattice. -/
def uMap : (ambientModel hR hWE hopen).splitLattice →ₗ[ℤ] ℤ :=
  (Submodule.torsion ℤ (Representation.Coinvariants (swapRep E.fixingSubgroup hWE))).liftQ
    (coLift hWE) (torsion_le_ker hWE)

theorem uMap_ambSplit (m n : ℤ) : uMap hR hWE hopen (ambSplit hR hWE hopen (m, n)) = m + n :=
  rfl

/-- The isomorphism of the split lattice with `ℤ` given by the sum of the coordinates. -/
def splitEquiv : (ambientModel hR hWE hopen).splitLattice ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofLinearMap (uMap hR hWE hopen)
    (LinearMap.toSpanSingleton ℤ _ (ambSplit hR hWE hopen (1, 0)))
    (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, uMap_ambSplit,
        add_zero, LinearMap.id_apply]))
    (LinearMap.ext fun x => by
      obtain ⟨⟨m, n⟩, rfl⟩ := ambSplit_surjective hR hWE hopen x
      rw [LinearMap.comp_apply, uMap_ambSplit, LinearMap.toSpanSingleton_apply,
        LinearMap.id_apply, ambSplit_eq hR hWE hopen m n, ← map_smul, Prod.smul_mk,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero])

theorem splitEquiv_ambSplit (m n : ℤ) :
    splitEquiv hR hWE hopen (ambSplit hR hWE hopen (m, n)) = m + n :=
  uMap_ambSplit hR hWE hopen m n

theorem descends (m : ℤ × ℤ) :
    LinearEquiv.neg ℤ (ambSplit hR hWE hopen m) = ambSplit hR hWE hopen (pullEquiv m) := by
  obtain ⟨m, n⟩ := m
  rw [pullEquiv_apply, LinearEquiv.neg_apply, show ((-n, -m) : ℤ × ℤ) = -(n, m) from rfl,
    map_neg, ambSplit_swap]

end Split

theorem neg_semisimple {X : Type*} [AddCommGroup X] (u : X ≃ₗ[ℤ] ℤ) :
    let d := (LinearEquiv.neg ℤ : X ≃ₗ[ℤ] X).toLinearMap - 1
    ∀ x, d (d x) = 0 → d x = 0 := by
  intro d x hx
  have hd : ∀ y, d y = (-2 : ℤ) • y := fun y => by
    show -y - y = (-2 : ℤ) • y
    rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]
  have hx' := congrArg u hx
  rw [hd, hd, smul_smul, map_smul, map_zero, smul_eq_mul] at hx'
  have hu : u x = 0 := (mul_eq_zero.1 hx').resolve_left (by norm_num)
  rw [hd, u.map_eq_zero_iff.1 hu, smul_zero]

/-- The global realization of the two centres. -/
def globalData [NumberField F] (hR : IsUnitaryOne E R) (hWE : E.fixingSubgroup.index = 2)
    (hopen : IsOpen (E.fixingSubgroup : Set Gal(AlgebraicClosure F/F))) :
    GlobalData F R.D where
  elliptic := isElliptic hR
  cocycle := ⟨continuous_const, fun _ => (center _).one_mem, fun x _ w => by simp⟩
  projection := MonoidHom.id _
  continuous := continuous_id
  dense := Function.Surjective.denseRange fun x => ⟨x, rfl⟩
  G := ambientModel hR hWE hopen
  H := endoModel hR hWE hopen
  pull := pullEquiv
  twist := twist_exists hR
  θ := LinearEquiv.neg ℤ
  descends := descends hR hWE hopen
  semisimple := neg_semisimple (splitEquiv hR hWE hopen)

end Global

end UnitaryOneCentres

open UnitaryOneCentres Multiplicative in
/-- The fixed centres, the outer action and the character lattices for the unitary base change
datum of a quadratic extension. -/
theorem unitaryOneCentres : UnitaryOneCentresStatement := by
  intro F _ _ E hE R hR
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hWE : E.fixingSubgroup.index = 2 := E.finrank_eq_fixingSubgroup_index.symm.trans hE
  have hopen : IsOpen (E.fixingSubgroup : Set Gal(AlgebraicClosure F/F)) :=
    E.fixingSubgroup_isOpen
  refine ⟨simpleGeometry hR hWE, center_eq_dual hR, centreH_eq hR, mem_fixedG_iff hR hWE,
    mem_fixedH_iff hR hWE, globalData hR hWE hopen, ?_⟩
  refine ⟨rfl, swapRep_ker _ hWE, signRep_ker _ hWE, LinearEquiv.refl ℤ (ℤ × ℤ),
    LinearEquiv.refl ℤ ℤ, fun z => ⟨?_, ?_⟩, fun z => ?_, fun σ hσ => ⟨fun m n => ?_, ?_⟩,
    fun m n => rfl, splitEquiv hR hWE hopen, fun m n => splitEquiv_ambSplit hR hWE hopen m n⟩
  · show ((ambientEval hR z (ofAdd ((1 : ℤ), (0 : ℤ))) : ℂˣ) : ℂ) = _
    rw [ambientEval_apply, zpow_one, zpow_zero, mul_one]
    exact centerCoords_fst hR z
  · show ((ambientEval hR z (ofAdd ((0 : ℤ), (1 : ℤ))) : ℂˣ) : ℂ) = _
    rw [ambientEval_apply, zpow_zero, zpow_one, one_mul]
    exact centerCoords_snd hR z
  · show ((endoEval hR z (ofAdd (1 : ℤ)) : ℂˣ) : ℂ) = _
    rw [endoEval_apply, zpow_one]
    exact centreHCoords_val hR z
  · exact swapRep_of_not_mem _ hWE hσ m n
  · exact signRep_of_not_mem _ hWE hσ 1

end Langlands.Stabilization.Coefficient
