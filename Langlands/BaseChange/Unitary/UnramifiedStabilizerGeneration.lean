import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility
import Langlands.Geometry.Building.AffineWeylPointStabilizer
import Langlands.Geometry.Building.AffineReflectionGalleryGeometry

/-! # Stabilizers of unitary unramified characters and scalar reflections -/

noncomputable section

open Langlands.Group.RelativeWeyl Langlands.Geometry.Building

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {T : TorusCoordinates B}

namespace RootData

variable (R : RootData T)

/-- The additive lattice automorphism of a Weyl element. -/
def act (w : B.W) : T.Lattice →+ T.Lattice where
  toFun τ := (R.action w (Multiplicative.ofAdd τ)).toAdd
  map_zero' := by
    change (R.action w 1).toAdd = 0
    rw [map_one]; rfl
  map_add' a b := by
    change (R.action w (Multiplicative.ofAdd a * Multiplicative.ofAdd b)).toAdd = _
    rw [map_mul]; rfl

theorem act_apply (w : B.W) (τ : T.Lattice) :
    R.act w τ = (R.action w (Multiplicative.ofAdd τ)).toAdd := rfl

theorem act_mul (w v : B.W) (τ : T.Lattice) : R.act (w * v) τ = R.act w (R.act v τ) := by
  simp only [act_apply, map_mul, MulAut.mul_apply, ofAdd_toAdd]

theorem act_one (τ : T.Lattice) : R.act 1 τ = τ := by
  simp only [act_apply, map_one, MulAut.one_apply, toAdd_ofAdd]

theorem act_inv_act (w : B.W) (τ : T.Lattice) : R.act w⁻¹ (R.act w τ) = τ := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (w : B.W) (τ : T.Lattice) : R.act w (R.act w⁻¹ τ) = τ := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_reflection (i : Fin R.count) (τ : T.Lattice) :
    R.act (R.reflection i) τ = τ - R.root i τ • R.coroot i :=
  R.reflection_action i τ

theorem act_reflection_reflection (i : Fin R.count) (τ : T.Lattice) :
    R.act (R.reflection i) (R.act (R.reflection i) τ) = τ := by
  rw [act_reflection, act_reflection, map_sub, map_zsmul, R.coroot_pairing, smul_eq_mul]
  ext t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem act_reflection_inv (i : Fin R.count) (τ : T.Lattice) :
    R.act (R.reflection i)⁻¹ τ = R.act (R.reflection i) τ := by
  conv_lhs => rw [← R.act_reflection_reflection i τ]
  exact R.act_inv_act _ _

theorem act_injective (hinj : Function.Injective R.action) {w v : B.W}
    (h : ∀ τ, R.act w τ = R.act v τ) : w = v := by
  apply hinj
  refine MulEquiv.ext fun t => ?_
  have h' := congrArg Multiplicative.ofAdd (h (Multiplicative.toAdd t))
  simpa [act_apply] using h'

theorem reflection_mul_self (hinj : Function.Injective R.action) (i : Fin R.count) :
    R.reflection i * R.reflection i = 1 :=
  R.act_injective hinj fun τ => by rw [act_mul, act_reflection_reflection, act_one]


/-- The generating set of integral functionals: the roots `R.root i` and the halves of the
roots of multipliable kind. -/
def rootHalfSet : Set (T.Lattice →+ ℤ) :=
  {a | (∃ i, a = R.root i) ∨ ∃ i f, R.kind i = .multipliable f ∧ 2 • a = R.root i}

theorem eq_of_root_comp_act_eq (hinj : Function.Injective R.action)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) {w v : B.W}
    (h : ∀ i τ, R.root i (R.act w τ) = R.root i (R.act v τ)) : w = v := by
  have hall : ∀ a : T.Lattice →+ ℤ, ∀ τ, a (R.act w τ) = a (R.act v τ) := by
    intro a
    have ha : a ∈ AddSubgroup.closure R.rootHalfSet := hlat ▸ AddSubgroup.mem_top a
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      rcases ha with ⟨i, rfl⟩ | ⟨i, f, -, h2⟩
      · exact h i
      · intro τ
        have h1 := h i τ
        rw [← h2] at h1
        simp only [AddMonoidHom.smul_apply] at h1
        exact mul_left_cancel₀ two_ne_zero h1
    | zero => intro τ; rfl
    | add a b _ _ ha hb => intro τ; simp only [AddMonoidHom.add_apply, ha τ, hb τ]
    | neg a _ ha => intro τ; simp only [AddMonoidHom.neg_apply, ha τ]
  refine R.act_injective hinj fun τ => funext fun t => ?_
  exact hall (Pi.evalAddMonoidHom (fun _ : Fin T.rank => ℤ) t) τ

/-- The relative Weyl group is finite when it acts faithfully and the roots with the
half-roots generate the integral functionals. -/
theorem finite_weyl (hinj : Function.Injective R.action)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) : Finite B.W := by
  classical
  let j : B.W → Fin R.count → Fin R.count := fun w i => (R.root_action w i).choose
  let code : B.W → Fin R.count → Fin R.count × Bool := fun w i =>
    (j w i, decide (∀ τ, R.root i (R.act w τ) = R.root (j w i) τ))
  refine Finite.of_injective code fun w v hwv => R.eq_of_root_comp_act_eq hinj hlat fun i τ => ?_
  have hc := congrFun hwv i
  simp only [code, Prod.mk.injEq] at hc
  obtain ⟨hj, hb⟩ := hc
  have hw := (R.root_action w i).choose_spec
  have hv := (R.root_action v i).choose_spec
  change (∀ τ, R.root i (R.act w τ) = R.root (j w i) τ) ∨
    (∀ τ, R.root i (R.act w τ) = -R.root (j w i) τ) at hw
  change (∀ τ, R.root i (R.act v τ) = R.root (j v i) τ) ∨
    (∀ τ, R.root i (R.act v τ) = -R.root (j v i) τ) at hv
  rw [hj] at hw hb
  by_cases hp : ∀ τ, R.root i (R.act w τ) = R.root (j v i) τ
  · have hq : ∀ τ, R.root i (R.act v τ) = R.root (j v i) τ := by
      simpa [hp] using hb
    rw [hp τ, hq τ]
  · have hq : ¬ ∀ τ, R.root i (R.act v τ) = R.root (j v i) τ := by
      simpa [hp] using hb.symm
    rw [hw.resolve_left hp τ, hv.resolve_left hq τ]

/-- Coroots are permuted with the roots: if `w` carries `R.root i` to `s • R.root j` then it
carries `R.coroot i` to `s • R.coroot j`. -/
theorem act_coroot [Finite B.W] (w : B.W)
    (i j : Fin R.count) (s : ℤ) (hs : s * s = 1)
    (h : ∀ τ, R.root i (R.act w⁻¹ τ) = s * R.root j τ) :
    R.act w (R.coroot i) = s • R.coroot j := by
  set d : T.Lattice := s • R.act w (R.coroot i) with hd_def
  have hd : R.root j d = 2 := by
    have h1 := h (R.act w (R.coroot i))
    rw [R.act_inv_act, R.coroot_pairing] at h1
    rw [hd_def, map_zsmul, smul_eq_mul, ← h1]
  have hd0 : R.root j (d - R.coroot j) = 0 := by
    rw [map_sub, hd, R.coroot_pairing, sub_self]
  set u : B.W := w * R.reflection i * w⁻¹ * R.reflection j with hu_def
  have hu : ∀ σ, R.act u σ = σ + R.root j σ • (d - R.coroot j) := by
    intro σ
    rw [hu_def, act_mul, act_mul, act_mul, act_reflection]
    set ρ := σ - R.root j σ • R.coroot j with hρ
    rw [act_reflection, h, map_sub, R.act_act_inv, map_zsmul]
    have hρj : R.root j ρ = -R.root j σ := by
      rw [hρ, map_sub, map_zsmul, R.coroot_pairing, smul_eq_mul]; ring
    rw [hρj, hd_def]
    ext t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpow : ∀ n : ℕ, ∀ σ, R.act (u ^ n) σ = σ + ((n : ℤ) * R.root j σ) • (d - R.coroot j) := by
    intro n
    induction n with
    | zero => intro σ; simp [act_one]
    | succ n ih =>
      intro σ
      rw [pow_succ, act_mul, hu, ih, map_add, map_zsmul, hd0, smul_zero, add_zero, add_assoc,
        ← add_smul]
      congr 2
      push_cast; ring
  obtain ⟨n, hn, hun⟩ := (isOfFinOrder_iff_pow_eq_one).1 (isOfFinOrder_of_finite u)
  have h1 := hpow n (R.coroot j)
  rw [hun, act_one, R.coroot_pairing, left_eq_add] at h1
  have hzero : d - R.coroot j = 0 := by
    ext t
    have := congrFun h1 t
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have hn' : ((n : ℤ) * 2) ≠ 0 := by positivity
    simpa using (mul_eq_zero.1 this).resolve_left hn'
  have hdc : d = R.coroot j := sub_eq_zero.1 hzero
  calc R.act w (R.coroot i) = (s * s) • R.act w (R.coroot i) := by rw [hs, one_smul]
    _ = s • d := by rw [hd_def, mul_smul]
    _ = s • R.coroot j := by rw [hdc]

end RootData

section Character

variable (R : RootData T) (χ : B.UnramifiedCharacter)

theorem atUniformizer_add (τ σ : T.Lattice) :
    T.atUniformizer (τ + σ) = T.atUniformizer τ * T.atUniformizer σ := by
  simp only [TorusCoordinates.atUniformizer, ofAdd_add, map_mul]

theorem atUniformizer_sub_zsmul (τ c : T.Lattice) (n : ℤ) :
    T.atUniformizer (τ - n • c) = T.atUniformizer τ * (T.atUniformizer c) ^ (-n) := by
  simp only [TorusCoordinates.atUniformizer]
  rw [ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, zpow_neg, div_eq_mul_inv]

/-- An unramified character is determined by its values at uniformizer points. -/
theorem character_eq_atUniformizer (m : B.borel.M) :
    χ.toMonoidHom m = χ.toMonoidHom (T.atUniformizer (T.valuation m).toAdd) := by
  have hker : m * (T.atUniformizer (T.valuation m).toAdd)⁻¹ ∈ T.valuation.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, TorusCoordinates.atUniformizer, ofAdd_toAdd,
      T.valuation_uniformizer, mul_inv_cancel]
  rw [T.ker_valuation] at hker
  have h1 := χ.trivial_on_level hker
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

theorem mem_stabilizer_iff (w : B.W) :
    w ∈ χ.stabilizer ↔
      ∀ τ, χ.toMonoidHom (T.atUniformizer (R.act w⁻¹ τ)) = χ.toMonoidHom (T.atUniformizer τ) := by
  have key : ∀ t : B.borel.M, χ.weylCharacter w t =
      χ.toMonoidHom (T.atUniformizer (R.act w⁻¹ (T.valuation t).toAdd)) := by
    intro t
    change χ.toMonoidHom (torusAction B.borel.M w⁻¹ t) = _
    rw [character_eq_atUniformizer χ, R.valuation_equivariant]
    rfl
  constructor
  · intro hw τ
    have h1 := key (T.atUniformizer τ)
    rw [hw, TorusCoordinates.atUniformizer, T.valuation_uniformizer, toAdd_ofAdd] at h1
    exact h1.symm
  · intro h
    refine MonoidHom.ext fun t => ?_
    rw [key, h, ← character_eq_atUniformizer]

/-- The stabilizer of an unramified character as a subgroup. -/
def stabilizerSubgroup : Subgroup B.W where
  carrier := χ.stabilizer
  one_mem' := (mem_stabilizer_iff R χ 1).2 fun τ => by rw [inv_one, R.act_one]
  mul_mem' {w v} hw hv := by
    rw [mem_stabilizer_iff R χ] at hw hv ⊢
    intro τ
    rw [mul_inv_rev, R.act_mul, hv, hw]
  inv_mem' {w} hw := by
    rw [mem_stabilizer_iff R χ] at hw ⊢
    intro τ
    rw [inv_inv, ← hw (R.act w τ), R.act_inv_act]

theorem coe_stabilizerSubgroup : (stabilizerSubgroup R χ : Set B.W) = χ.stabilizer := rfl

/-- A reflection that passes the rank-one scalar test fixes the character. -/
theorem reflection_mem_stabilizer
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (i : Fin R.count) (h : RankOneScalar R χ i) : R.reflection i ∈ χ.stabilizer := by
  rw [mem_stabilizer_iff R χ]
  intro τ
  rw [R.act_reflection_inv, R.act_reflection, atUniformizer_sub_zsmul, map_mul, map_zpow]
  suffices hz : (χ.toMonoidHom (T.atUniformizer (R.coroot i))) ^ (-(R.root i τ)) = 1 by
    rw [hz, mul_one]
  unfold RankOneScalar RootData.z at h
  cases hk : R.kind i with
  | reduced f =>
    rw [hk] at h
    have h1 : χ.toMonoidHom (T.atUniformizer (R.coroot i)) = 1 := Units.ext h
    rw [h1, one_zpow]
  | multipliable f =>
    rw [hk] at h
    obtain ⟨a, ha⟩ := hhalf i f hk
    have hτ : R.root i τ = 2 * a τ := by
      rw [← ha]; simp
    have h1 : (χ.toMonoidHom (T.atUniformizer (R.coroot i))) ^ (2 : ℤ) = 1 := by
      rcases h with h | h
      · rw [Units.ext h (v := 1), one_zpow]
      · have h' : χ.toMonoidHom (T.atUniformizer (R.coroot i)) = -1 := Units.ext (by simpa using h)
        rw [h']; simp
    rw [hτ, show -(2 * a τ) = 2 * (-a τ) by ring, zpow_mul, h1, one_zpow]

end Character

namespace RootData

/-! ### The affine arrangement on real functionals -/

section Arrangement

variable (R : RootData T)

/-- Evaluation of a real functional on the coordinate lattice at a lattice point. -/
def evalDual (c : T.Lattice) : Module.Dual ℝ (T.Lattice →+ ℝ) where
  toFun y := y c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalDual_apply (c : T.Lattice) (y : T.Lattice →+ ℝ) : evalDual c y = y c := rfl

/-- An integral functional viewed as a real functional. -/
def realOf (a : T.Lattice →+ ℤ) : T.Lattice →+ ℝ := (Int.castAddHom ℝ).comp a

@[simp]
theorem realOf_apply (a : T.Lattice →+ ℤ) (τ : T.Lattice) : realOf a τ = (a τ : ℝ) := rfl

/-- The affine function `y ↦ s (y(c) - k)`. -/
def affRoot (c : T.Lattice) (s k : ℝ) : (T.Lattice →+ ℝ) →ᵃ[ℝ] ℝ where
  toFun y := s * (y c - k)
  linear := s • evalDual c
  map_vadd' y v := by
    simp only [vadd_eq_add, AddMonoidHom.add_apply, LinearMap.smul_apply, evalDual_apply,
      smul_eq_mul]
    ring

@[simp]
theorem affRoot_apply (c : T.Lattice) (s k : ℝ) (y : T.Lattice →+ ℝ) :
    affRoot c s k y = s * (y c - k) := rfl

@[simp]
theorem affRoot_linear (c : T.Lattice) (s k : ℝ) :
    (affRoot c s k).linear = s • evalDual c := rfl

/-- The denominator of the admissible levels: `1` in a reduced direction and `2` in a
multipliable direction. -/
def levelDen (i : Fin R.count) : ℤ :=
  match R.kind i with
  | .reduced _ => 1
  | .multipliable _ => 2

theorem levelDen_pos (i : Fin R.count) : 0 < R.levelDen i := by
  unfold levelDen; split <;> norm_num

theorem levelDen_ne_zero (i : Fin R.count) : (R.levelDen i : ℝ) ≠ 0 := by
  exact_mod_cast (R.levelDen_pos i).ne'

theorem levelDen_eq_of_kind_eq {i j : Fin R.count} (h : R.kind i = R.kind j) :
    R.levelDen i = R.levelDen j := by
  unfold levelDen; rw [h]

/-- The affine roots `±(y(c_i) - k)` with `k ∈ ℤ` in reduced directions and `k ∈ ½ℤ` in
multipliable directions. -/
def affineRoots : Set ((T.Lattice →+ ℝ) →ᵃ[ℝ] ℝ) :=
  {ψ | ∃ (i : Fin R.count) (s : ℝ) (n : ℤ), s * s = 1 ∧
    ψ = affRoot (R.coroot i) s ((n : ℝ) / (R.levelDen i : ℝ))}

theorem sign_cases {s : ℝ} (hs : s * s = 1) : s = 1 ∨ s = -1 := by
  have : (s - 1) * (s + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- The integrality used for the reflection of a level. -/
theorem exists_int_root_mul_level
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (i : Fin R.count) (c : T.Lattice) (n : ℤ) :
    ∃ e : ℤ, (R.root i c : ℝ) * ((n : ℝ) / (R.levelDen i : ℝ)) = e := by
  unfold levelDen
  cases hk : R.kind i with
  | reduced f => exact ⟨R.root i c * n, by push_cast; ring⟩
  | multipliable f =>
    obtain ⟨a, ha⟩ := hhalf i f hk
    refine ⟨a c * n, ?_⟩
    have h2 : (R.root i c : ℝ) = 2 * (a c : ℝ) := by
      have h : R.root i c = 2 • a c := by rw [← ha]; rfl
      rw [h, nsmul_eq_mul]; push_cast; ring
    simp only []
    rw [h2]; push_cast; ring

theorem isCoroot_affRoot [Finite B.W]
    (hkind : ∀ (w : B.W) (i j : Fin R.count),
      ((∀ τ, R.root i (R.act w τ) = R.root j τ) ∨ ∀ τ, R.root i (R.act w τ) = -R.root j τ) →
        R.kind i = R.kind j)
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (i : Fin R.count) (s : ℝ) (n : ℤ) (hs : s * s = 1) :
    AffineRootSystem.IsCoroot R.affineRoots
      (affRoot (R.coroot i) s ((n : ℝ) / (R.levelDen i : ℝ))) (s • realOf (R.root i)) := by
  refine ⟨?_, ?_⟩
  · simp only [affRoot_linear, LinearMap.smul_apply, evalDual_apply, AddMonoidHom.smul_apply,
      realOf_apply, R.coroot_pairing, smul_eq_mul]
    push_cast
    linear_combination 2 * hs
  · rintro η ⟨j, s', m, hs', rfl⟩
    obtain ⟨j', hj'⟩ := R.root_action (R.reflection i)⁻¹ j
    have hkj : R.kind j = R.kind j' := hkind _ j j' hj'
    obtain ⟨t, ht, hjt⟩ : ∃ t : ℤ, t * t = 1 ∧
        ∀ τ, R.root j (R.act (R.reflection i)⁻¹ τ) = t * R.root j' τ := by
      rcases hj' with h | h
      · exact ⟨1, by norm_num, fun τ => by rw [one_mul]; exact h τ⟩
      · exact ⟨-1, by norm_num, fun τ => by rw [neg_one_mul]; exact h τ⟩
    have hc := R.act_coroot (R.reflection i) j j' t ht hjt
    rw [R.act_reflection] at hc
    obtain ⟨e, he⟩ := R.exists_int_root_mul_level hhalf i (R.coroot j) n
    have ht' : (t : ℝ) * t = 1 := by exact_mod_cast ht
    refine ⟨j', s' * t, t * (m - R.levelDen j * e), ?_, ?_⟩
    · linear_combination ((t : ℝ) * t) * hs' + ht'
    · refine AffineMap.ext fun y => ?_
      have hy : y (R.coroot j) - (R.root i (R.coroot j) : ℝ) * y (R.coroot i) =
          (t : ℝ) * y (R.coroot j') := by
        have := congrArg y hc
        rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at this
        exact this
      have hdiv : (R.levelDen j : ℝ) * e / (R.levelDen j : ℝ) = e :=
        mul_div_cancel_left₀ _ (R.levelDen_ne_zero j)
      rw [← R.levelDen_eq_of_kind_eq hkj]
      simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        affRoot_apply, affRoot_linear, LinearMap.smul_apply, evalDual_apply,
        AddMonoidHom.smul_apply, realOf_apply, smul_eq_mul]
      push_cast
      linear_combination s' * hy
        + s' * (R.root i (R.coroot j) : ℝ) * ((n : ℝ) / (R.levelDen i : ℝ) - y (R.coroot i)) * hs
        + s' * he + s' * ((m : ℝ) / (R.levelDen j : ℝ) - (R.levelDen j : ℝ) * e /
          (R.levelDen j : ℝ)) * ht' - s' * hdiv

theorem coroot_ne_zero (i : Fin R.count) : R.coroot i ≠ 0 := by
  intro h
  have h2 := R.coroot_pairing i
  rw [h, map_zero] at h2
  exact absurd h2 (by norm_num)

/-- Every Weyl element moves a lattice point by an element of the coroot lattice, when the
Weyl group is generated by the reflections. -/
theorem act_sub_mem_closure_coroot
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤) (w : B.W) (τ : T.Lattice) :
    R.act w τ - τ ∈ AddSubgroup.closure (Set.range R.coroot) := by
  have hw : w ∈ Subgroup.closure (Set.range R.reflection) := hgen ▸ Subgroup.mem_top w
  induction hw using Subgroup.closure_induction generalizing τ with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    rw [R.act_reflection]
    have h : τ - R.root i τ • R.coroot i - τ = -(R.root i τ • R.coroot i) := by abel
    rw [h]
    exact AddSubgroup.neg_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _)
  | one => rw [R.act_one, sub_self]; exact AddSubgroup.zero_mem _
  | mul w v _ _ hw hv =>
    have h : R.act (w * v) τ - τ = (R.act w (R.act v τ) - R.act v τ) + (R.act v τ - τ) := by
      rw [R.act_mul]; abel
    rw [h]
    exact AddSubgroup.add_mem _ (hw _) (hv _)
  | inv w _ hw =>
    have h : R.act w⁻¹ τ - τ = -(R.act w (R.act w⁻¹ τ) - R.act w⁻¹ τ) := by
      rw [R.act_act_inv]; abel
    rw [h]
    exact AddSubgroup.neg_mem _ (hw _)

theorem act_sum_eq [Fintype B.W] (v : B.W) (τ : T.Lattice) :
    R.act v (∑ w : B.W, R.act w τ) = ∑ w : B.W, R.act w τ := by
  rw [map_sum]
  simp_rw [← R.act_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun _ => rfl

/-- A lattice point fixed by all reflections is zero when the roots and half-roots generate
the integral functionals. -/
theorem eq_zero_of_reflection_fixed (hlat : AddSubgroup.closure R.rootHalfSet = ⊤)
    {σ : T.Lattice} (hσ : ∀ i, R.act (R.reflection i) σ = σ) : σ = 0 := by
  have hroot : ∀ i, R.root i σ = 0 := by
    intro i
    have h := hσ i
    rw [R.act_reflection] at h
    exact (smul_eq_zero.1 (sub_eq_self.1 h)).resolve_right (R.coroot_ne_zero i)
  have hall : ∀ a : T.Lattice →+ ℤ, a σ = 0 := by
    intro a
    have ha : a ∈ AddSubgroup.closure R.rootHalfSet := hlat ▸ AddSubgroup.mem_top a
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      rcases ha with ⟨i, rfl⟩ | ⟨i, f, -, h2⟩
      · exact hroot i
      · have h1 := hroot i
        rw [← h2] at h1
        simpa using h1
    | zero => rfl
    | add a b _ _ ha hb => simp only [AddMonoidHom.add_apply, ha, hb, add_zero]
    | neg a _ ha => simp only [AddMonoidHom.neg_apply, ha, neg_zero]
  funext t
  exact hall (Pi.evalAddMonoidHom (fun _ : Fin T.rank => ℤ) t)

theorem card_zsmul_mem_closure_coroot [Fintype B.W]
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) (τ : T.Lattice) :
    (Fintype.card B.W : ℤ) • τ ∈ AddSubgroup.closure (Set.range R.coroot) := by
  have hS : ∑ w : B.W, R.act w τ = 0 :=
    R.eq_zero_of_reflection_fixed hlat fun i => R.act_sum_eq (R.reflection i) τ
  have h : (Fintype.card B.W : ℤ) • τ = ∑ w : B.W, (τ - R.act w τ) := by
    rw [Finset.sum_sub_distrib, hS, sub_zero, Finset.sum_const, Finset.card_univ, natCast_zsmul]
  rw [h]
  refine AddSubgroup.sum_mem _ fun w _ => ?_
  rw [← neg_sub]
  exact AddSubgroup.neg_mem _ (R.act_sub_mem_closure_coroot hgen w τ)

theorem evalDual_mem_span_of_mem_closure {c : T.Lattice}
    (hc : c ∈ AddSubgroup.closure (Set.range R.coroot)) :
    evalDual c ∈ Submodule.span ℝ (Set.range fun i => evalDual (R.coroot i)) := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc => obtain ⟨i, rfl⟩ := hc; exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    have h : evalDual (0 : T.Lattice) = 0 := LinearMap.ext fun y => map_zero y
    rw [h]; exact Submodule.zero_mem _
  | add c d _ _ hc hd =>
    have h : evalDual (c + d) = evalDual c + evalDual d := LinearMap.ext fun y => map_add y c d
    rw [h]; exact Submodule.add_mem _ hc hd
  | neg c _ hc =>
    have h : evalDual (-c) = -evalDual c := LinearMap.ext fun y => map_neg y c
    rw [h]; exact Submodule.neg_mem _ hc

theorem evalDual_mem_span [Fintype B.W]
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) (τ : T.Lattice) :
    evalDual τ ∈ Submodule.span ℝ (Set.range fun i => evalDual (R.coroot i)) := by
  have h := R.evalDual_mem_span_of_mem_closure (R.card_zsmul_mem_closure_coroot hgen hlat τ)
  have hcard : (Fintype.card B.W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have heq : evalDual τ =
      (Fintype.card B.W : ℝ)⁻¹ • evalDual ((Fintype.card B.W : ℤ) • τ) := by
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.smul_apply, evalDual_apply, smul_eq_mul]
    rw [map_zsmul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [heq]
  exact Submodule.smul_mem _ _ h

theorem span_evalDual_coroot_eq_top [Fintype B.W]
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) :
    Submodule.span ℝ (Set.range fun i => evalDual (R.coroot i)) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  have hτ : ∀ τ : T.Lattice, τ = ∑ t, τ t • (Pi.single t 1 : T.Lattice) := by
    intro τ
    funext s
    simp [Pi.single_apply]
  have hφ : φ = ∑ t : Fin T.rank,
      φ (realOf (Pi.evalAddMonoidHom (fun _ : Fin T.rank => ℤ) t)) •
        evalDual (Pi.single t 1 : T.Lattice) := by
    refine LinearMap.ext fun y => ?_
    have hy : y = ∑ t : Fin T.rank,
        y (Pi.single t 1) • realOf (Pi.evalAddMonoidHom (fun _ : Fin T.rank => ℤ) t) := by
      refine AddMonoidHom.ext fun τ => ?_
      rw [AddMonoidHom.finsetSum_apply]
      simp only [AddMonoidHom.smul_apply, realOf_apply, Pi.evalAddMonoidHom_apply,
        smul_eq_mul]
      conv_lhs => rw [hτ τ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, evalDual_apply,
      smul_eq_mul]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hφ]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (R.evalDual_mem_span hgen hlat _)

theorem span_derivativeRoots [Fintype B.W]
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) :
    Submodule.span ℝ (AffineRootSystem.derivativeRoots R.affineRoots) = ⊤ := by
  refine eq_top_iff.2
    ((R.span_evalDual_coroot_eq_top hgen hlat).symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  refine ⟨affRoot (R.coroot i) 1 (((0 : ℤ) : ℝ) / (R.levelDen i : ℝ)),
    ⟨i, 1, 0, by norm_num, rfl⟩, ?_⟩
  simp

theorem affRoot_linear_ne_zero (i : Fin R.count) {s : ℝ} (hs : s * s = 1) (k : ℝ) :
    (affRoot (R.coroot i) s k).linear ≠ 0 := by
  intro h
  have h2 := LinearMap.congr_fun h (realOf (R.root i))
  simp only [affRoot_linear, LinearMap.smul_apply, evalDual_apply, realOf_apply,
    R.coroot_pairing, LinearMap.zero_apply, smul_eq_mul] at h2
  push_cast at h2
  have hs0 : s = 0 := by linarith
  rw [hs0] at hs
  norm_num at hs

theorem finite_derivativeRoots : (AffineRootSystem.derivativeRoots R.affineRoots).Finite := by
  refine (Set.finite_range fun p : Fin R.count × Bool =>
    (if p.2 then (1 : ℝ) else -1) • evalDual (R.coroot p.1)).subset ?_
  rintro _ ⟨_, ⟨i, s, n, hs, rfl⟩, rfl⟩
  rcases sign_cases hs with rfl | rfl
  · exact ⟨(i, true), by simp⟩
  · exact ⟨(i, false), by simp⟩

theorem levelDen_le_two (i : Fin R.count) : R.levelDen i ≤ 2 := by
  unfold levelDen; split <;> norm_num

theorem int_mem_Icc_of_abs_le {d : ℤ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a B : ℝ} {n : ℤ}
    (h : |a - (n : ℝ) / (d : ℝ)| ≤ B) :
    n ∈ Set.Icc (-⌈2 * (|a| + |B|)⌉) ⌈2 * (|a| + |B|)⌉ := by
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd2' : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
  have hn : (n : ℝ) = d * ((n : ℝ) / d) := by field_simp
  set K := (n : ℝ) / d
  set M := |a| + |B|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg B)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have ha := abs_le.1 (le_refl |a|)
  have hB := le_abs_self B
  have hKu : K ≤ M := by linarith [neg_abs_le a]
  have hKl : -M ≤ K := by linarith [le_abs_self a]
  have hup : (n : ℝ) ≤ 2 * M := by
    rw [hn]; nlinarith [mul_le_mul_of_nonneg_left hKu (by linarith : (0 : ℝ) ≤ d)]
  have hlo : -(2 * M) ≤ (n : ℝ) := by
    rw [hn]; nlinarith [mul_le_mul_of_nonneg_left hKl (by linarith : (0 : ℝ) ≤ d)]
  have hc := Int.le_ceil (2 * M)
  constructor
  · have : (-(⌈2 * M⌉ : ℤ) : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have : (n : ℝ) ≤ (⌈2 * M⌉ : ℤ) := by linarith
    exact_mod_cast this

theorem finite_bounded (x : T.Lattice →+ ℝ) (bound : Module.Dual ℝ (T.Lattice →+ ℝ) → ℝ) :
    {ψ | ψ ∈ R.affineRoots ∧ |ψ x| ≤ bound ψ.linear}.Finite := by
  let N : Fin R.count → Bool → ℤ := fun i b =>
    ⌈2 * (|x (R.coroot i)| + |bound ((if b then (1 : ℝ) else -1) • evalDual (R.coroot i))|)⌉
  refine (Set.finite_iUnion fun p : Fin R.count × Bool =>
    ((Set.finite_Icc (-N p.1 p.2) (N p.1 p.2)).image fun n : ℤ =>
      affRoot (R.coroot p.1) (if p.2 then 1 else -1)
        ((n : ℝ) / (R.levelDen p.1 : ℝ)))).subset ?_
  rintro _ ⟨⟨i, s, n, hs, rfl⟩, hb⟩
  have hs1 : |s| = 1 := by
    rcases sign_cases hs with rfl | rfl <;> simp
  rw [affRoot_apply, abs_mul, hs1, one_mul, affRoot_linear] at hb
  obtain ⟨b, rfl⟩ : ∃ b : Bool, s = if b then 1 else -1 := by
    rcases sign_cases hs with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  exact Set.mem_iUnion.2 ⟨(i, b), n,
    int_mem_Icc_of_abs_le (R.levelDen_pos i) (R.levelDen_le_two i) hb, rfl⟩

/-- The affine roots form a locally finite reflection arrangement. -/
theorem isLocallyFiniteReflectionArrangement [Finite B.W]
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤)
    (hkind : ∀ (w : B.W) (i j : Fin R.count),
      ((∀ τ, R.root i (R.act w τ) = R.root j τ) ∨ ∀ τ, R.root i (R.act w τ) = -R.root j τ) →
        R.kind i = R.kind j)
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) :
    AffineRootSystem.IsLocallyFiniteReflectionArrangement R.affineRoots := by
  let := Fintype.ofFinite B.W
  exact
    { span_derivativeRoots_eq_top := R.span_derivativeRoots hgen hlat
      linear_ne_zero := by
        rintro _ ⟨i, s, n, hs, rfl⟩
        exact R.affRoot_linear_ne_zero i hs _
      finite_derivativeRoots := R.finite_derivativeRoots
      exists_isCoroot := by
        rintro _ ⟨i, s, n, hs, rfl⟩
        exact ⟨_, R.isCoroot_affRoot hkind hhalf i s n hs⟩
      finite_bounded_at := R.finite_bounded }

end Arrangement

/-! ### The Weyl group inside the affine Weyl group -/

section Generation

variable (R : RootData T)

/-- The dual action `y ↦ y ∘ w⁻¹` of the Weyl group on real functionals. -/
def dualAct (w : B.W) : (T.Lattice →+ ℝ) ≃ₗ[ℝ] (T.Lattice →+ ℝ) where
  toFun y := y.comp (R.act w⁻¹)
  invFun y := y.comp (R.act w)
  map_add' _ _ := AddMonoidHom.ext fun _ => rfl
  map_smul' _ _ := AddMonoidHom.ext fun _ => rfl
  left_inv y := AddMonoidHom.ext fun τ => by
    show y (R.act w⁻¹ (R.act w τ)) = y τ
    rw [R.act_inv_act]
  right_inv y := AddMonoidHom.ext fun τ => by
    show y (R.act w (R.act w⁻¹ τ)) = y τ
    rw [R.act_act_inv]

/-- The dual action as a homomorphism into the affine automorphisms. -/
def dualHom : B.W →* ((T.Lattice →+ ℝ) ≃ᵃ[ℝ] (T.Lattice →+ ℝ)) where
  toFun w := (R.dualAct w).toAffineEquiv
  map_one' := AffineEquiv.ext fun y => AddMonoidHom.ext fun τ => by
    show y (R.act 1⁻¹ τ) = y τ
    rw [inv_one, R.act_one]
  map_mul' w v := AffineEquiv.ext fun y => AddMonoidHom.ext fun τ => by
    show y (R.act (w * v)⁻¹ τ) = y (R.act v⁻¹ (R.act w⁻¹ τ))
    rw [mul_inv_rev, R.act_mul]

theorem affRoot_mem (i : Fin R.count) {s : ℝ} (hs : s * s = 1) (n : ℤ) :
    affRoot (R.coroot i) s ((n : ℝ) / (R.levelDen i : ℝ)) ∈ R.affineRoots :=
  ⟨i, s, n, hs, rfl⟩

theorem dualHom_apply (w : B.W) (y : T.Lattice →+ ℝ) (τ : T.Lattice) :
    R.dualHom w y τ = y (R.act w⁻¹ τ) := rfl

/-- A simple reflection acts as the reflection in the linear affine root `y ↦ y(c_i)`. -/
theorem dualHom_reflection [Finite B.W]
    (hkind : ∀ (w : B.W) (i j : Fin R.count),
      ((∀ τ, R.root i (R.act w τ) = R.root j τ) ∨ ∀ τ, R.root i (R.act w τ) = -R.root j τ) →
        R.kind i = R.kind j)
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (i : Fin R.count) :
    R.dualHom (R.reflection i) =
      AffineRootSystem.affineReflection
        (affRoot (R.coroot i) 1 (((0 : ℤ) : ℝ) / (R.levelDen i : ℝ)))
        (R.isCoroot_affRoot hkind hhalf i 1 0 (by norm_num)).1 := by
  refine AffineEquiv.ext fun y => AddMonoidHom.ext fun τ => ?_
  rw [dualHom_apply, R.act_reflection_inv, R.act_reflection, map_sub, map_zsmul, zsmul_eq_mul,
    AffineRootSystem.affineReflection_apply]
  simp only [vadd_eq_add, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, affRoot_apply,
    realOf_apply, smul_eq_mul, Int.cast_zero, zero_div, sub_zero]
  ring

theorem dualHom_mem [Finite B.W]
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤)
    (hkind : ∀ (w : B.W) (i j : Fin R.count),
      ((∀ τ, R.root i (R.act w τ) = R.root j τ) ∨ ∀ τ, R.root i (R.act w τ) = -R.root j τ) →
        R.kind i = R.kind j)
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (w : B.W) : R.dualHom w ∈ AffineRootSystem.affineWeylGroup R.affineRoots := by
  have hle : Subgroup.closure (Set.range R.reflection) ≤
      (AffineRootSystem.affineWeylGroup R.affineRoots).comap R.dualHom := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, R.dualHom_reflection hkind hhalf i]
    exact AffineRootSystem.affineReflection_mem_affineWeylGroup
      (R.affRoot_mem i (by norm_num) 0) (R.isCoroot_affRoot hkind hhalf i 1 0 (by norm_num))
  exact hle (hgen ▸ Subgroup.mem_top w)

/-- The product of the reflections at levels `k` and `0` in the direction `c_i` is the
translation by `k` times the root. -/
theorem translation_mem [Finite B.W]
    (hkind : ∀ (w : B.W) (i j : Fin R.count),
      ((∀ τ, R.root i (R.act w τ) = R.root j τ) ∨ ∀ τ, R.root i (R.act w τ) = -R.root j τ) →
        R.kind i = R.kind j)
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (i : Fin R.count) (n : ℤ) :
    AffineEquiv.constVAdd ℝ (T.Lattice →+ ℝ)
        (((n : ℝ) / (R.levelDen i : ℝ)) • realOf (R.root i)) ∈
      AffineRootSystem.affineWeylGroup R.affineRoots := by
  have h1 := R.isCoroot_affRoot hkind hhalf i 1 n (by norm_num)
  have h0 := R.isCoroot_affRoot hkind hhalf i 1 0 (by norm_num)
  have hm := Subgroup.mul_mem _
    (AffineRootSystem.affineReflection_mem_affineWeylGroup (R.affRoot_mem i (by norm_num) n) h1)
    (AffineRootSystem.affineReflection_mem_affineWeylGroup (R.affRoot_mem i (by norm_num) 0) h0)
  convert hm using 1
  refine AffineEquiv.ext fun y => AddMonoidHom.ext fun τ => ?_
  rw [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.constVAdd_apply]
  simp only [AffineRootSystem.affineReflection_apply, vadd_eq_add, AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply, affRoot_apply, realOf_apply, smul_eq_mul, R.coroot_pairing]
  push_cast
  ring

theorem realOf_add (a b : T.Lattice →+ ℤ) : realOf (a + b) = realOf a + realOf b :=
  AddMonoidHom.ext fun τ => by simp

theorem realOf_neg (a : T.Lattice →+ ℤ) : realOf (-a) = -realOf a :=
  AddMonoidHom.ext fun τ => by simp

theorem realOf_zero : realOf (0 : T.Lattice →+ ℤ) = 0 :=
  AddMonoidHom.ext fun τ => by simp

/-- Translations by integral functionals lie in the affine Weyl group. -/
theorem translation_realOf_mem [Finite B.W]
    (hkind : ∀ (w : B.W) (i j : Fin R.count),
      ((∀ τ, R.root i (R.act w τ) = R.root j τ) ∨ ∀ τ, R.root i (R.act w τ) = -R.root j τ) →
        R.kind i = R.kind j)
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤) (f : T.Lattice →+ ℤ) :
    AffineEquiv.constVAdd ℝ (T.Lattice →+ ℝ) (realOf f) ∈
      AffineRootSystem.affineWeylGroup R.affineRoots := by
  have hf : f ∈ AddSubgroup.closure R.rootHalfSet := hlat ▸ AddSubgroup.mem_top f
  induction hf using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩ | ⟨i, g, hg, h2⟩
    · have h := R.translation_mem hkind hhalf i (R.levelDen i)
      rwa [div_self (R.levelDen_ne_zero i), one_smul] at h
    · have h := R.translation_mem hkind hhalf i 1
      have hd : R.levelDen i = 2 := by unfold levelDen; rw [hg]
      convert h using 2
      refine AddMonoidHom.ext fun τ => ?_
      have h2τ : R.root i τ = 2 * a τ := by rw [← h2]; simp
      simp only [AddMonoidHom.smul_apply, realOf_apply, smul_eq_mul, hd, h2τ]
      push_cast
      ring
  | zero =>
    rw [realOf_zero, AffineEquiv.constVAdd_zero]
    exact Subgroup.one_mem _
  | add a b _ _ ha hb =>
    have h : AffineEquiv.constVAdd ℝ (T.Lattice →+ ℝ) (realOf (a + b)) =
        AffineEquiv.constVAdd ℝ _ (realOf a) * AffineEquiv.constVAdd ℝ _ (realOf b) := by
      rw [realOf_add]
      exact (AffineEquiv.constVAddHom ℝ (T.Lattice →+ ℝ)).map_mul
        (Multiplicative.ofAdd (realOf a)) (Multiplicative.ofAdd (realOf b))
    rw [h]
    exact Subgroup.mul_mem _ ha hb
  | neg a _ ha =>
    have h : AffineEquiv.constVAdd ℝ (T.Lattice →+ ℝ) (realOf (-a)) =
        (AffineEquiv.constVAdd ℝ _ (realOf a))⁻¹ := by
      rw [realOf_neg]
      exact (AffineEquiv.constVAddHom ℝ (T.Lattice →+ ℝ)).map_inv
        (Multiplicative.ofAdd (realOf a))
    rw [h]
    exact Subgroup.inv_mem _ ha

end Generation

/-! ### Unitary characters as points of the arrangement -/

section Unitary

variable (R : RootData T) (χ : B.UnramifiedCharacter)

theorem lattice_eq_sum (τ : T.Lattice) : τ = ∑ t, τ t • (Pi.single t 1 : T.Lattice) := by
  funext s
  simp [Pi.single_apply]

/-- A unitary unramified character is `τ ↦ exp(2πi x(τ))` on uniformizer points, for a real
functional `x`. -/
theorem exists_logParameter (hχ : χ.IsUnitary) :
    ∃ x : T.Lattice →+ ℝ, ∀ τ, ((χ.toMonoidHom (T.atUniformizer τ) : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (x τ : ℂ)) := by
  set u : Fin T.rank → ℂˣ := fun t => χ.toMonoidHom (T.atUniformizer (Pi.single t 1)) with hu
  let θ : Fin T.rank → ℝ := fun t => Complex.arg (u t : ℂ) / (2 * Real.pi)
  refine ⟨∑ t, θ t • realOf (Pi.evalAddMonoidHom (fun _ : Fin T.rank => ℤ) t), fun τ => ?_⟩
  have hprod : χ.toMonoidHom (T.atUniformizer τ) = ∏ t, u t ^ τ t := by
    have hcomp : ∀ σ : T.Lattice, χ.toMonoidHom (T.atUniformizer σ) =
        (χ.toMonoidHom.comp T.uniformizer) (Multiplicative.ofAdd σ) := fun _ => rfl
    conv_lhs => rw [lattice_eq_sum τ]
    rw [hcomp, ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [ofAdd_zsmul, map_zpow]
    rfl
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hu1 : ∀ t, Complex.exp (2 * Real.pi * Complex.I * (θ t : ℂ)) = u t := by
    intro t
    have hn : ‖(u t : ℂ)‖ = 1 := hχ _
    have h := Complex.norm_mul_exp_arg_mul_I (u t : ℂ)
    rw [hn, Complex.ofReal_one, one_mul] at h
    conv_rhs => rw [← h]
    congr 1
    simp only [θ]
    push_cast
    field_simp
  rw [hprod, Units.coe_prod]
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, realOf_apply,
    Pi.evalAddMonoidHom_apply, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← hu1 t, ← Complex.exp_int_mul]
  congr 1
  ring

theorem exists_int_of_mem_stabilizer {x : T.Lattice →+ ℝ}
    (hx : ∀ τ, ((χ.toMonoidHom (T.atUniformizer τ) : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (x τ : ℂ)))
    {w : B.W} (hw : w ∈ χ.stabilizer) (τ : T.Lattice) :
    ∃ n : ℤ, x (R.act w⁻¹ τ) - x τ = n := by
  have h := congrArg (fun u : ℂˣ => (u : ℂ)) ((mem_stabilizer_iff R χ w).1 hw τ)
  simp only [hx] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hc : ((x (R.act w⁻¹ τ) - x τ : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ h2pi
    linear_combination hn
  exact_mod_cast hc

/-- A coroot level in the admissible set gives the rank-one scalar test. -/
theorem rankOneScalar_of_eq {x : T.Lattice →+ ℝ}
    (hx : ∀ τ, ((χ.toMonoidHom (T.atUniformizer τ) : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (x τ : ℂ)))
    (i : Fin R.count) (n : ℤ) (h : x (R.coroot i) = (n : ℝ) / (R.levelDen i : ℝ)) :
    RankOneScalar R χ i := by
  have hz : R.z χ i =
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) / (R.levelDen i : ℝ) : ℝ) : ℂ)) := by
    rw [← h]
    exact hx (R.coroot i)
  unfold RankOneScalar
  unfold levelDen at hz
  cases hk : R.kind i with
  | reduced f =>
    simp only [hk] at hz ⊢
    rw [hz]
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    push_cast
    ring
  | multipliable f =>
    simp only [hk] at hz ⊢
    rw [hz]
    have he : Complex.exp (2 * Real.pi * Complex.I * ((((n : ℤ) : ℝ) / ((2 : ℤ) : ℝ) : ℝ) : ℂ)) =
        (-1) ^ n := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [he]
    rcases Int.even_or_odd n with hn | hn
    · left; exact hn.neg_one_zpow
    · right; exact hn.neg_one_zpow

end Unitary

/-! ### Generation of the stabilizer -/

/-- **Stabilizers of unitary unramified characters.** If the Weyl group acts faithfully, is
generated by the reflections, preserves the kinds of the roots, and the roots with the
half-roots generate the integral functionals, then the stabilizer of a unitary unramified
character is generated by the reflections passing the rank-one scalar test. -/
theorem stabilizer_eq_closure_scalarReflections
    (hinj : Function.Injective R.action)
    (hgen : Subgroup.closure (Set.range R.reflection) = ⊤)
    (hkind : ∀ (w : B.W) (i j : Fin R.count),
      ((∀ τ, R.root i (R.act w τ) = R.root j τ) ∨ ∀ τ, R.root i (R.act w τ) = -R.root j τ) →
        R.kind i = R.kind j)
    (hhalf : ∀ i f, R.kind i = .multipliable f → ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i)
    (hlat : AddSubgroup.closure R.rootHalfSet = ⊤)
    (χ : B.UnramifiedCharacter) (hχ : χ.IsUnitary) :
    χ.stabilizer = (Subgroup.closure (scalarReflections R χ) : Set B.W) := by
  have := R.finite_weyl hinj hlat
  have hΨ := R.isLocallyFiniteReflectionArrangement hgen hkind hhalf hlat
  obtain ⟨x, hx⟩ := exists_logParameter (T := T) χ hχ
  refine Set.Subset.antisymm (fun w hw => ?_) ?_
  · choose lamf hlamf using R.exists_int_of_mem_stabilizer χ hx hw
    let lam : T.Lattice →+ ℤ := AddMonoidHom.mk' lamf fun τ σ => by
      have h1 := hlamf (τ + σ)
      have h2 := hlamf τ
      have h3 := hlamf σ
      rw [map_add, map_add, map_add] at h1
      have h : ((lamf (τ + σ) : ℤ) : ℝ) = lamf τ + lamf σ := by linarith
      exact_mod_cast h
    let g := AffineEquiv.constVAdd ℝ (T.Lattice →+ ℝ) (realOf (-lam)) * R.dualHom w
    have hg : g ∈ AffineRootSystem.affineWeylGroup R.affineRoots :=
      Subgroup.mul_mem _ (R.translation_realOf_mem hkind hhalf hlat _)
        (R.dualHom_mem hgen hkind hhalf w)
    have hgx : g x = x := by
      refine AddMonoidHom.ext fun τ => ?_
      show (((-lamf τ : ℤ)) : ℝ) + x (R.act w⁻¹ τ) = x τ
      push_cast
      linarith [hlamf τ]
    have hmem := AffineRootSystem.mem_closure_pointReflections_of_apply_eq hΨ ⟨g, hg⟩ hgx
    let L : B.W →* ((T.Lattice →+ ℝ) ≃ₗ[ℝ] (T.Lattice →+ ℝ)) :=
      AffineEquiv.linearHom.comp R.dualHom
    have hle : Subgroup.closure (AffineRootSystem.pointReflections R.affineRoots x) ≤
        ((Subgroup.closure (scalarReflections R χ)).map L).comap AffineEquiv.linearHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, s, n, hs, rfl⟩, hψx, v, hv, rfl⟩
      have hvs : v = s • realOf (R.root i) :=
        AffineRootSystem.GalleryGeometry.isCoroot_unique hΨ hv
          (R.isCoroot_affRoot hkind hhalf i s n hs)
      have hxi : x (R.coroot i) = (n : ℝ) / (R.levelDen i : ℝ) := by
        rw [affRoot_apply] at hψx
        rcases mul_eq_zero.1 hψx with h | h
        · rw [h] at hs; norm_num at hs
        · linarith
      subst hvs
      rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_map]
      refine ⟨R.reflection i,
        Subgroup.subset_closure ⟨i, rfl, R.rankOneScalar_of_eq χ hx i n hxi⟩, ?_⟩
      refine LinearEquiv.ext fun y => AddMonoidHom.ext fun τ => ?_
      change y (R.act (R.reflection i)⁻¹ τ) = (Module.reflection hv.1 y) τ
      rw [Module.reflection_apply, R.act_reflection_inv, R.act_reflection, map_sub, map_zsmul,
        zsmul_eq_mul]
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, affRoot_linear,
        LinearMap.smul_apply, evalDual_apply, realOf_apply, smul_eq_mul]
      linear_combination (y (R.coroot i) * (R.root i τ : ℝ)) * hs
    obtain ⟨u, hu, hLu⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 (hle hmem))
    have hLw : AffineEquiv.linearHom g = L w := LinearEquiv.ext fun y => rfl
    have huw : u = w := by
      have hL : L u = L w := hLu.trans hLw
      have hinv : u⁻¹ = w⁻¹ := R.act_injective hinj fun τ => funext fun t => by
        have h := congrArg
          (fun e => (e (realOf (Pi.evalAddMonoidHom (fun _ : Fin T.rank => ℤ) t)) :
            T.Lattice →+ ℝ) τ) hL
        change ((R.act u⁻¹ τ t : ℤ) : ℝ) = ((R.act w⁻¹ τ t : ℤ) : ℝ) at h
        exact_mod_cast h
      exact inv_injective hinv
    rw [← huw]
    exact hu
  · have hle : Subgroup.closure (scalarReflections R χ) ≤ stabilizerSubgroup R χ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl, hi⟩
      exact reflection_mem_stabilizer R χ hhalf i hi
    exact hle

end RootData

end Langlands.BaseChange.Unitary.PrincipalSeries
