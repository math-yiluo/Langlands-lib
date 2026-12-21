import Langlands.Stabilization.Coefficient.UnitaryOneDatum
import Langlands.Endoscopy.Data.SL2EllipticTorus

/-! # Construction of the standard base change datum for the unitary torus

For an open subgroup `U` of index two in a topological group `W`, the namespace `UnitaryOne`
builds a `SimpleTwist W 2`: the extension of `W` by the diagonal torus of `GL₂(ℂ)` in which
`W ∖ U` acts through the interchange `P` of the two coordinates, the involution
`g ↦ P (g⁻¹)ᵀ P`, and the endoscopic datum whose group consists of the elements of the
doubled extension commuting with the interchange of the two summands. Specialized to the
fixing subgroup of a quadratic extension of number fields, this proves
`UnitaryOneDatumStatement`.
-/

noncomputable section

namespace Langlands.Stabilization.Coefficient

namespace UnitaryOne

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic Matrix
open scoped Classical

/-! ### Inverse transpose and the block interchange -/

/-- Inverse transpose, a group endomorphism of `GL_n(ℂ)`. -/
def tinv (n : ℕ) : ComplexGL n →* ComplexGL n where
  toFun g := ⟨(g⁻¹ : ComplexGL n).valᵀ, g.valᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [transpose_mul, _root_.mul_inv_rev])

theorem tinv_val {n : ℕ} (g : ComplexGL n) : (tinv n g).val = (g⁻¹ : ComplexGL n).valᵀ := rfl

theorem tinv_inv_val {n : ℕ} (g : ComplexGL n) : ((tinv n g)⁻¹ : ComplexGL n).val = g.valᵀ := rfl

theorem tinv_tinv {n : ℕ} (g : ComplexGL n) : tinv n (tinv n g) = g := by
  apply Units.ext
  rw [tinv_val, tinv_inv_val, transpose_transpose]

theorem continuous_tinv (n : ℕ) : Continuous (tinv n) := by
  rw [Units.continuous_iff]
  exact ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

theorem blocks_transpose {n : ℕ} (a b c d : Matrix (Fin n) (Fin n) ℂ) :
    (Doubling.blocks a b c d)ᵀ = Doubling.blocks aᵀ cᵀ bᵀ dᵀ := by
  rw [Doubling.blocks, Doubling.blocks, ← fromBlocks_transpose]
  rfl

theorem swap_mul_self (n : ℕ) : Doubling.swap n * Doubling.swap n = 1 := by
  calc Doubling.swap n * Doubling.swap n = Doubling.swap n * (Doubling.swap n)⁻¹ := by
        rw [Doubling.swap_inv]
    _ = 1 := mul_inv_cancel _

theorem swap_one_mul_self : (Doubling.swap 1 : ComplexGL 2) * Doubling.swap 1 = 1 :=
  swap_mul_self 1

theorem tinv_swap (n : ℕ) : tinv (n+n) (Doubling.swap n) = Doubling.swap n := by
  apply Units.ext
  rw [tinv_val, Doubling.swap_inv]
  change (Doubling.blocks 0 1 1 0)ᵀ = Doubling.blocks 0 1 1 0
  rw [blocks_transpose, transpose_zero, transpose_one]

theorem tinv_pair {n : ℕ} (x y : ComplexGL n) :
    tinv (n+n) (Doubling.pair (x, y)) = Doubling.pair (tinv n x, tinv n y) := by
  apply Units.ext
  rw [tinv_val, ← map_inv, Prod.inv_mk, Doubling.pair_val, Doubling.pair_val, blocks_transpose,
    transpose_zero]
  rfl

theorem tinv_scalar {n : ℕ} (x : ℂˣ) :
    tinv n (GeneralLinearGroup.scalar (Fin n) x) = GeneralLinearGroup.scalar (Fin n) x⁻¹ := by
  apply Units.ext
  rw [tinv_val, ← map_inv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_transpose]

/-! ### The conjugate inverse transpose -/

/-- The automorphism `g ↦ P (g⁻¹)ᵀ P` of `GL₂(ℂ)`, with `P` the block interchange. -/
def twistFun (g : ComplexGL 2) : ComplexGL 2 :=
  Doubling.swap 1 * tinv 2 g * Doubling.swap 1

theorem twistFun_mul (g h : ComplexGL 2) : twistFun (g * h) = twistFun g * twistFun h := by
  simp only [twistFun, map_mul]
  calc Doubling.swap 1 * (tinv 2 g * tinv 2 h) * Doubling.swap 1
      = Doubling.swap 1 * tinv 2 g * 1 * tinv 2 h * Doubling.swap 1 := by group
    _ = Doubling.swap 1 * tinv 2 g * (Doubling.swap 1 * Doubling.swap 1) * tinv 2 h *
        Doubling.swap 1 := by rw [swap_one_mul_self]
    _ = Doubling.swap 1 * tinv 2 g * Doubling.swap 1 *
        (Doubling.swap 1 * tinv 2 h * Doubling.swap 1) := by group

theorem twistFun_twistFun (g : ComplexGL 2) : twistFun (twistFun g) = g := by
  have hT : tinv 2 (Doubling.swap 1) = Doubling.swap 1 := tinv_swap 1
  simp only [twistFun, map_mul, hT, tinv_tinv]
  calc Doubling.swap 1 * (Doubling.swap 1 * g * Doubling.swap 1) * Doubling.swap 1
      = (Doubling.swap 1 * Doubling.swap 1) * g * (Doubling.swap 1 * Doubling.swap 1) := by
        group
    _ = g := by rw [swap_one_mul_self, one_mul, mul_one]

/-- The conjugate inverse transpose `θ(g) = P (g⁻¹)ᵀ P`, an involutive automorphism. -/
def twist : ComplexGL 2 ≃* ComplexGL 2 where
  toFun := twistFun
  invFun := twistFun
  left_inv := twistFun_twistFun
  right_inv := twistFun_twistFun
  map_mul' := twistFun_mul

theorem twist_apply (g : ComplexGL 2) :
    twist g = Doubling.swap 1 * tinv 2 g * Doubling.swap 1 := rfl

theorem twist_val (g : ComplexGL 2) :
    (twist g).val = (Doubling.swap 1).val * (g⁻¹).valᵀ * (Doubling.swap 1).val := rfl

theorem twist_involutive : Function.Involutive twist := twistFun_twistFun

theorem continuous_twist : Continuous twist :=
  (continuous_const.mul (continuous_tinv 2)).mul continuous_const

/-- Any automorphism given by the matrix formula of `IsUnitaryOne` is `twist`. -/
theorem eq_twist {θ : ComplexGL 2 ≃* ComplexGL 2}
    (h : ∀ g, (θ g).val = (Doubling.swap 1).val * (g⁻¹).valᵀ * (Doubling.swap 1).val)
    (g : ComplexGL 2) : θ g = twist g :=
  Units.ext ((h g).trans (twist_val g).symm)

theorem twist_unitaryPair (x y : ℂˣ) : twist (unitaryPair x y) = unitaryPair y⁻¹ x⁻¹ := by
  rw [twist_apply, unitaryPair]
  change Doubling.swap 1 * tinv (1+1) (Doubling.pair _) * (Doubling.swap 1)⁻¹ = _
  rw [tinv_pair, tinv_scalar, tinv_scalar, Doubling.swap_conj]
  rfl

theorem twist_swap : twist (Doubling.swap 1) = Doubling.swap 1 := by
  rw [twist_apply, tinv_swap 1, swap_mul_self, one_mul]

theorem unitaryPair_injective {x y x' y' : ℂˣ} (h : unitaryPair x y = unitaryPair x' y') :
    x = x' ∧ y = y' := by
  have he := Doubling.pair_injective h
  simp only [Prod.mk.injEq] at he
  have hs : Function.Injective (GeneralLinearGroup.scalar (Fin 1) : ℂˣ →* ComplexGL 1) := by
    intro a b hab
    have := congrArg (fun g : ComplexGL 1 => g.val 0 0) hab
    simp [GeneralLinearGroup.coe_scalar] at this
    exact Units.ext this
  exact ⟨hs he.1, hs he.2⟩

/-! ### The permutation lift -/

variable {W : Type*} [Group W] (U : Subgroup W) (hU : U.index = 2)

/-- The homomorphism `W → {1, P}` with kernel `U`. -/
def liftHom : W →* ComplexGL 2 where
  toFun w := if w ∈ U then 1 else Doubling.swap 1
  map_one' := by simp
  map_mul' x y := by
    have h := Subgroup.mul_mem_iff_of_index_two hU (a := x) (b := y)
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy] at h ⊢ <;>
      simp [h, swap_one_mul_self]

theorem liftHom_apply (w : W) : liftHom U hU w = if w ∈ U then 1 else Doubling.swap 1 := rfl

theorem twist_liftHom (w : W) : twist (liftHom U hU w) = liftHom U hU w := by
  rw [liftHom_apply]
  split_ifs
  · exact map_one twist
  · exact twist_swap

theorem continuous_liftHom [TopologicalSpace W] [IsTopologicalGroup W]
    (hopen : IsOpen (U : Set W)) : Continuous (liftHom U hU) := by
  have hclopen : IsClopen (U : Set W) := ⟨Subgroup.isClosed_of_isOpen U hopen, hopen⟩
  change Continuous fun w => if w ∈ U then (1 : ComplexGL 2) else Doubling.swap 1
  refine continuous_if (fun a ha => ?_) continuousOn_const continuousOn_const
  have hf : frontier {x | x ∈ U} = ∅ := hclopen.frontier_eq
  rw [hf] at ha
  exact absurd ha (Set.notMem_empty a)

/-! ### The base extension -/

/-- The diagonal torus `(x, y) ↦ diag(x, y)` of the dual of the restriction of scalars. -/
def torusHom : ℂˣ × ℂˣ →* ComplexGL 2 :=
  Doubling.pair.comp ((GeneralLinearGroup.scalar (Fin 1)).prodMap
    (GeneralLinearGroup.scalar (Fin 1)))

theorem torusHom_apply (x y : ℂˣ) : torusHom (x, y) = unitaryPair x y := rfl

theorem unitaryPair_one : unitaryPair 1 1 = 1 := map_one torusHom

theorem continuous_scalar : Continuous (GeneralLinearGroup.scalar (Fin 1) : ℂˣ → ComplexGL 1) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun i j => ?_
    simp only [Function.comp_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    split_ifs
    · exact Units.continuous_val
    · exact continuous_const
  · refine continuous_matrix fun i j => ?_
    simp only [← map_inv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    split_ifs
    · exact Units.continuous_coe_inv
    · exact continuous_const

theorem continuous_torusHom : Continuous torusHom :=
  Doubling.continuous_pair.comp ((continuous_scalar.comp continuous_fst).prodMk
    (continuous_scalar.comp continuous_snd))

theorem liftHom_conj_torusHom (w : W) (t : ℂˣ × ℂˣ) :
    ∃ t', liftHom U hU w * torusHom t * (liftHom U hU w)⁻¹ = torusHom t' := by
  obtain ⟨x, y⟩ := t
  rw [liftHom_apply]
  split_ifs
  · exact ⟨(x, y), by simp⟩
  · refine ⟨(y, x), ?_⟩
    exact Doubling.swap_conj (n := 1) _ _

/-- The extension `{(diag(x,y) p(w), w)}`: the pairs whose matrix lies in the torus times the
permutation lift. -/
def base : Subgroup (ComplexGL 2 × W) where
  carrier := {p | p.1 * (liftHom U hU p.2)⁻¹ ∈ torusHom.range}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro ⟨g, w⟩ ⟨h, v⟩ ⟨t, ht⟩ ⟨r, hr⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at ht hr ⊢
    obtain ⟨r', hr'⟩ := liftHom_conj_torusHom U hU w r
    refine ⟨t * r', ?_⟩
    rw [map_mul, ← hr', hr, ht]
    group
  inv_mem' := by
    rintro ⟨g, w⟩ ⟨t, ht⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, map_inv, inv_inv] at ht ⊢
    obtain ⟨t', ht'⟩ := liftHom_conj_torusHom U hU w⁻¹ t⁻¹
    refine ⟨t', ?_⟩
    rw [← ht', map_inv, map_inv, ht]
    group

theorem mem_base (g : ComplexGL 2) (w : W) :
    (g, w) ∈ base U hU ↔ ∃ x y, g = unitaryPair x y * liftHom U hU w := by
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    refine ⟨x, y, ?_⟩
    rw [← torusHom_apply, h, inv_mul_cancel_right]
  · rintro ⟨x, y, rfl⟩
    exact ⟨(x, y), by rw [mul_inv_cancel_right, torusHom_apply]⟩

theorem base_connected :
    IsConnected ((fun g => (g, (1 : W))) ⁻¹' (base U hU : Set (ComplexGL 2 × W))) := by
  have he : (fun g => (g, (1 : W))) ⁻¹' (base U hU : Set (ComplexGL 2 × W)) =
      Set.range torusHom := by
    ext g
    change g * (liftHom U hU 1)⁻¹ ∈ torusHom.range ↔ _
    rw [map_one, inv_one, mul_one]
    rfl
  rw [he]
  exact isConnected_range continuous_torusHom

theorem twist_stable : ∀ x ∈ base U hU, (twist x.1, x.2) ∈ base U hU := by
  rintro ⟨g, w⟩ hx
  obtain ⟨x, y, rfl⟩ := (mem_base U hU g w).1 hx
  rw [mem_base]
  exact ⟨y⁻¹, x⁻¹, by rw [map_mul, twist_unitaryPair, twist_liftHom]⟩

/-- The fixed points of the twist in the base extension. -/
theorem base_fixed_iff (g : ComplexGL 2) (w : W) :
    ((g, w) ∈ base U hU ∧ twist g = g) ↔ ∃ x, g = unitaryPair x x⁻¹ * liftHom U hU w := by
  constructor
  · rintro ⟨hb, hf⟩
    obtain ⟨x, y, rfl⟩ := (mem_base U hU g w).1 hb
    rw [map_mul, twist_unitaryPair, twist_liftHom, mul_left_inj] at hf
    obtain ⟨h1, -⟩ := unitaryPair_injective hf
    refine ⟨x, ?_⟩
    rw [← h1, inv_inv]
  · rintro ⟨x, rfl⟩
    refine ⟨(mem_base U hU _ w).2 ⟨x, x⁻¹, rfl⟩, ?_⟩
    rw [map_mul, twist_unitaryPair, twist_liftHom, inv_inv]

/-! ### The doubled extension and the endoscopic datum -/

/-- The matrix L-group of the base extension. -/
abbrev lgroup : MatrixLGroup W := ⟨2, base U hU, base_connected U hU⟩

/-- The doubled extension, with the twist realized by the interchange of the two summands. -/
abbrev doubled : TwistedMatrixLGroup W :=
  Doubling.double (lgroup U hU) twist continuous_twist twist_involutive (twist_stable U hU)

/-- An element of the doubled image commutes with the interchange exactly when its
two-dimensional coordinate is fixed by the twist. -/
theorem graph_comm_iff (y : ComplexGL 2) :
    Doubling.graph twist y * Doubling.swap 2 = Doubling.swap 2 * Doubling.graph twist y ↔
      twist y = y := by
  rw [eq_comm, ← mul_inv_eq_iff_eq_mul, Doubling.graph_conj twist_involutive,
    (Doubling.graph_injective twist).eq_iff]

/-- The endoscopic extension: the elements of the doubled extension commuting with the
interchange. -/
def group : Subgroup (ComplexGL (doubled U hU).n × W) :=
  (doubled U hU).group ⊓ Subgroup.centralizer {((doubled U hU).twist, (1 : W))}

theorem mem_group (x : ComplexGL (doubled U hU).n × W) :
    x ∈ group U hU ↔
      x ∈ (doubled U hU).group ∧ x.1 * (doubled U hU).twist = (doubled U hU).twist * x.1 := by
  rw [group, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr Iff.rfl ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h ?_⟩
  change x.2 * 1 = 1 * x.2
  rw [mul_one, one_mul]

theorem mem_group_iff (g : ComplexGL (doubled U hU).n) (w : W) :
    (g, w) ∈ group U hU ↔
      ∃ x, (x, w) ∈ base U hU ∧ twist x = x ∧ Doubling.graph twist x = g := by
  rw [mem_group]
  constructor
  · rintro ⟨hg, hc⟩
    obtain ⟨x, hx, rfl⟩ := (Doubling.mem_extension (lgroup U hU) twist g w).1 hg
    exact ⟨x, hx, (graph_comm_iff x).1 hc, rfl⟩
  · rintro ⟨x, hx, hf, rfl⟩
    exact ⟨(Doubling.mem_extension (lgroup U hU) twist _ w).2 ⟨x, hx, rfl⟩,
      (graph_comm_iff x).2 hf⟩

/-- The doubled unitary torus `x ↦ d(diag(x, x⁻¹))`. -/
def fibre (x : ℂˣ) : ComplexGL (doubled U hU).n := Doubling.graph twist (unitaryPair x x⁻¹)

theorem continuous_fibre : Continuous (fibre U hU) :=
  (Doubling.continuous_graph continuous_twist).comp
    (continuous_torusHom.comp (continuous_id.prodMk continuous_inv))

theorem dual_comm_eq :
    {g : ComplexGL (doubled U hU).n | g ∈ (doubled U hU).dual ∧
      (doubled U hU).twist * g = g * (doubled U hU).twist} = Set.range (fibre U hU) := by
  have hd := Doubling.mem_dual (lgroup U hU) twist continuous_twist twist_involutive
    (twist_stable U hU)
  ext g
  rw [Set.mem_range]
  constructor
  · rintro ⟨hg, hc⟩
    obtain ⟨y, hy, rfl⟩ := (hd g).1 hg
    have hb : (y, (1 : W)) ∈ base U hU := hy
    obtain ⟨x, rfl⟩ := (base_fixed_iff U hU y 1).1 ⟨hb, (graph_comm_iff y).1 hc.symm⟩
    refine ⟨x, ?_⟩
    change Doubling.graph twist (unitaryPair x x⁻¹) =
      Doubling.graph twist (unitaryPair x x⁻¹ * liftHom U hU 1)
    rw [map_one, mul_one]
  · rintro ⟨x, rfl⟩
    have hf := (base_fixed_iff U hU (unitaryPair x x⁻¹) 1).2 ⟨x, by rw [map_one, mul_one]⟩
    exact ⟨(hd _).2 ⟨unitaryPair x x⁻¹, hf.1, rfl⟩, ((graph_comm_iff _).2 hf.2).symm⟩

theorem isSemisimple_of_mul_self {n : ℕ} (g : ComplexGL n) (hg : g * g = 1) :
    Module.End.IsSemisimple (Matrix.toLin' g.val) := by
  have hsq : g.val * g.val = 1 := by rw [← Units.val_mul, hg, Units.val_one]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)
      one_ne_zero).squarefree
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sq,
    Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hsq, Matrix.toLin'_one]
  exact sub_self _

variable [TopologicalSpace W] [IsTopologicalGroup W] (hopen : IsOpen (U : Set W))

/-- The endoscopic datum: `s` is the interchange, `𝒢'` the elements commuting with it,
and the cocycle is trivial. -/
def datum : EndoscopicDatum (doubled U hU) 1 where
  group := group U hU
  le := inf_le_left
  isClosed := by
    have he : {x : (doubled U hU).group | (x : ComplexGL (doubled U hU).n × W) ∈ group U hU} =
        {x | x.val.1 * (doubled U hU).twist = (doubled U hU).twist * x.val.1} := by
      ext x
      exact (mem_group U hU (x : ComplexGL (doubled U hU).n × W)).trans (and_iff_right x.2)
    rw [he]
    exact isClosed_eq ((continuous_fst.comp continuous_subtype_val).mul continuous_const)
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
  s := (doubled U hU).twist
  s_mem := by
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  semisimple := isSemisimple_of_mul_self _ (swap_mul_self 2)
  dual_eq := by
    have hL : {g : ComplexGL (doubled U hU).n |
        MonoidHom.inl (ComplexGL (doubled U hU).n) W g ∈ group U hU} =
        {g | g ∈ (doubled U hU).dual ∧ (doubled U hU).twist * g = g * (doubled U hU).twist} := by
      ext g
      change (g, (1 : W)) ∈ group U hU ↔ _
      rw [mem_group]
      exact and_congr Iff.rfl eq_comm
    have h1 : (1 : ComplexGL (doubled U hU).n) ∈
        {g | g ∈ (doubled U hU).dual ∧ (doubled U hU).twist * g = g * (doubled U hU).twist} :=
      ⟨Subgroup.one_mem _, by rw [mul_one, one_mul]⟩
    have hc : IsPreconnected
        {g | g ∈ (doubled U hU).dual ∧ (doubled U hU).twist * g = g * (doubled U hU).twist} := by
      rw [dual_comm_eq]
      exact (isConnected_range (continuous_fibre U hU)).isPreconnected
    rw [hL, hc.connectedComponentIn h1]
  split := by
    refine ⟨((Doubling.graph twist).comp (liftHom U hU)).prod (MonoidHom.id W),
      ((Doubling.continuous_graph continuous_twist).comp
        (continuous_liftHom U hU hopen)).prodMk continuous_id, fun w => ⟨?_, rfl⟩⟩
    exact (mem_group_iff U hU (Doubling.graph twist (liftHom U hU w)) w).2 ⟨liftHom U hU w, (mem_base U hU _ w).2 ⟨1, 1, by rw [unitaryPair_one, one_mul]⟩,
      twist_liftHom U hU w, rfl⟩
  cocycle := 1
  isCocycle := SL2EllipticTorus.isCocycle_one _
  cohomologous := SL2EllipticTorus.cohomologous_one _
  conj := by
    rintro ⟨g, w⟩ hx
    have hc : g * (doubled U hU).twist = (doubled U hU).twist * g :=
      ((mem_group U hU (g, w)).1 hx).2
    refine Prod.ext ?_ ?_
    · change (doubled U hU).twist * g * ((doubled U hU).twist)⁻¹ = 1 * g
      rw [one_mul, ← hc, mul_inv_cancel_right]
    · change 1 * w * 1⁻¹ = 1 * w
      rw [inv_one, mul_one]

/-- The simple twisted datum attached to the open subgroup `U` of index two. -/
def simpleTwist : SimpleTwist W 2 where
  base := base U hU
  connected := base_connected U hU
  θ := twist
  continuous := continuous_twist
  involutive := twist_involutive
  stable := twist_stable U hU
  D := datum U hU hopen
  element := rfl
  trivial := rfl
  fixed := mem_group_iff U hU

end UnitaryOne

open UnitaryOne Endoscopy.Data

/-- The standard base change datum for the unitary torus exists, and every realization has the
displayed twist, lifts and endoscopic extension. -/
theorem unitaryOneDatum : UnitaryOneDatumStatement := by
  intro F _ _ E hE
  have hfin : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hU : E.fixingSubgroup.index = 2 := (E.finrank_eq_fixingSubgroup_index).symm.trans hE
  have hlift : ∀ σ, liftHom E.fixingSubgroup hU σ = unitaryLift E σ := fun _ => rfl
  refine ⟨⟨simpleTwist E.fixingSubgroup hU E.fixingSubgroup_isOpen, ?_, fun g => rfl⟩, ?_⟩
  · intro g σ
    rw [← hlift]
    exact mem_base E.fixingSubgroup hU g σ
  · rintro R ⟨hbase, hθ⟩
    have ht : ∀ g, R.θ g = twist g := eq_twist hθ
    refine ⟨fun x y => by rw [ht, twist_unitaryPair], fun σ => by
      rw [ht, ← hlift, twist_liftHom], fun g σ => ?_⟩
    rw [R.fixed]
    constructor
    · rintro ⟨x, hx, hf, rfl⟩
      obtain ⟨a, b, rfl⟩ := (hbase x σ).1 hx
      rw [ht, ← hlift] at hf
      obtain ⟨c, hc⟩ := (base_fixed_iff E.fixingSubgroup hU _ σ).1
        ⟨(mem_base E.fixingSubgroup hU _ σ).2 ⟨a, b, rfl⟩, hf⟩
      exact ⟨c, congrArg (Doubling.graph R.θ) hc⟩
    · rintro ⟨x, rfl⟩
      refine ⟨unitaryPair x x⁻¹ * unitaryLift E σ, (hbase _ σ).2 ⟨x, x⁻¹, rfl⟩, ?_, rfl⟩
      rw [ht, ← hlift]
      exact ((base_fixed_iff E.fixingSubgroup hU _ σ).2 ⟨x, rfl⟩).2

end Langlands.Stabilization.Coefficient
