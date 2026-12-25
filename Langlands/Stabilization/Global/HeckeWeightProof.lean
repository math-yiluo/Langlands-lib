import Langlands.Stabilization.Global.HeckeWeight
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Elliptic weights for the three global twists: proof -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Global

open Endoscopy Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient Multiplicative
  Representation

universe u

namespace HeckeWeightProof

/-! ### Finite fixed points force a torsion quotient -/

/-- The units of `ℂ` form an infinite group. -/
theorem infinite_units : Infinite ℂˣ := by
  refine Infinite.of_injective (fun n : ℕ => Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)) ?_
  intro n k h
  have h' := congrArg (fun t : ℂˣ => (t : ℂ)) h
  simpa using h'

/-- If the twist-fixed characters of a finitely generated lattice form a finite group,
the coinvariants of the twist are torsion, so the moving lattice is everything. -/
theorem movingLattice_eq_top {X : Type} [AddCommGroup X] [Module.Finite ℤ X]
    (θ : X ≃ₗ[ℤ] X) (hK : Finite (Kappa θ)) : movingLattice θ = ⊤ := by
  classical
  let ρ := twistPowers θ
  let C := Coinvariants ρ
  let T := C ⧸ Submodule.torsion ℤ C
  let π : X →ₗ[ℤ] T := (Submodule.torsion ℤ C).mkQ ∘ₗ Coinvariants.mk ρ
  have hπ : Function.Surjective π :=
    (Submodule.mkQ_surjective _).comp (Coinvariants.mk_surjective ρ)
  have : Module.Finite ℤ T := Module.Finite.of_surjective π hπ
  have : Module.Free ℤ T := Module.free_of_finite_type_torsion_free'
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hπx : π x ≠ 0 := by
    intro h
    apply hx
    have h' : Coinvariants.mk ρ x ∈ Submodule.torsion ℤ C :=
      (Submodule.Quotient.mk_eq_zero (Submodule.torsion ℤ C)).mp h
    exact h'
  let b := Module.Free.chooseBasis ℤ T
  obtain ⟨i, -⟩ : ∃ i, b.repr (π x) i ≠ 0 := by
    by_contra h
    push Not at h
    apply hπx
    apply b.repr.injective
    ext i
    simp [h i]
  obtain ⟨x₀, hx₀⟩ := hπ (b i)
  let f : X →ₗ[ℤ] ℤ := b.coord i ∘ₗ π
  have hf : ∀ (σ : Multiplicative ℤ) (y : X), f (ρ σ y) = f y := by
    intro σ y
    show b.coord i ((Submodule.torsion ℤ C).mkQ (Coinvariants.mk ρ (ρ σ y))) =
      b.coord i ((Submodule.torsion ℤ C).mkQ (Coinvariants.mk ρ y))
    rw [Coinvariants.mk_self_apply]
  have hf0 : f x₀ = 1 := by
    simp only [f, LinearMap.comp_apply, hx₀, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  let χ : ℂˣ → (Multiplicative X →* ℂˣ) := fun t =>
    { toFun := fun y => t ^ f y.toAdd
      map_one' := by simp
      map_mul' := fun y z => by simp [zpow_add] }
  have hχ : ∀ t, χ t ∈ Kappa θ := by
    intro t σ y
    change t ^ f (ρ σ y) = t ^ f y
    rw [hf]
  let κ : ℂˣ → Kappa θ := fun t => ⟨χ t, hχ t⟩
  have hκ : Function.Injective κ := by
    intro s t h
    have h' := congrArg (fun k : Kappa θ => k.val (ofAdd x₀)) h
    change s ^ f x₀ = t ^ f x₀ at h'
    simpa [hf0] using h'
  have := infinite_units
  have := Infinite.of_injective κ hκ
  exact not_finite (Kappa θ)

/-! ### The fixed centre from one lift of each element -/

section Lifts

variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}

theorem mem_fixedG_iff {z : ComplexGL L.n} :
    z ∈ fixedG L ↔ z ∈ L.dual ∧ ∀ x ∈ L.group, x.1 * z = z * x.1 := by
  simp only [fixedG, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
    MonoidHom.inl_apply]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun x hx => congrArg Prod.fst (h x hx)⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun x hx => Prod.ext (h x hx) (by simp)⟩

/-- Two elements of the L-group over the same element of `W` differ by the dual group. -/
theorem mul_inv_mem_dual {x y : ComplexGL L.n × W} (hx : x ∈ L.group) (hy : y ∈ L.group)
    (h : x.2 = y.2) : x.1 * y.1⁻¹ ∈ L.dual := by
  show MonoidHom.inl (ComplexGL L.n) W (x.1 * y.1⁻¹) ∈ L.group
  have hm := L.group.mul_mem hx (L.group.inv_mem hy)
  convert hm using 1
  ext
  · simp
  · simp [h]

/-- A central element of the dual group commuting with one element of the L-group over each
`w` lies in the fixed centre. -/
theorem mem_center_iff {z : ComplexGL L.n} :
    z ∈ center L.toMatrixLGroup ↔ z ∈ L.dual ∧ ∀ h ∈ L.dual, h * z = z * h := by
  rw [center, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  rfl

theorem mem_fixedG_of_commute {z : ComplexGL L.n} (hz : z ∈ center L.toMatrixLGroup)
    (hlift : ∀ w : W, ∃ g : ComplexGL L.n, (g, w) ∈ L.group ∧ g * z = z * g) :
    z ∈ fixedG L := by
  obtain ⟨hz1, hz2⟩ := mem_center_iff.mp hz
  refine mem_fixedG_iff.mpr ⟨hz1, fun x hx => ?_⟩
  obtain ⟨g, hg, hgz⟩ := hlift x.2
  have hd : x.1 * g⁻¹ ∈ L.dual := mul_inv_mem_dual (y := (g, x.2)) hx hg rfl
  have hdz : (x.1 * g⁻¹) * z = z * (x.1 * g⁻¹) := hz2 _ hd
  calc x.1 * z = (x.1 * g⁻¹) * (g * z) := by group
    _ = (x.1 * g⁻¹) * (z * g) := by rw [hgz]
    _ = ((x.1 * g⁻¹) * z) * g := by group
    _ = (z * (x.1 * g⁻¹)) * g := by rw [hdz]
    _ = z * x.1 := by group

variable {D : Type} [Group D] (e : D ≃* L.dual) (act : W → D → D)

/-- A central element of the dual group comes from a central element of `D`. -/
theorem symm_mem_center {z : ComplexGL L.n} (hz1 : z ∈ L.dual)
    (hz : z ∈ center L.toMatrixLGroup) :
    e.symm ⟨z, hz1⟩ ∈ Subgroup.center D := by
  refine Subgroup.mem_center_iff.mpr fun x => e.injective (Subtype.ext ?_)
  simp only [map_mul, Subgroup.coe_mul, MulEquiv.apply_symm_apply]
  exact (mem_center_iff.mp hz).2 _ (e x).property

/-- The image of a central element of `D` is central. -/
theorem mem_center_of_central {y : D} (hy : y ∈ Subgroup.center D) :
    (e y).val ∈ center L.toMatrixLGroup := by
  refine mem_center_iff.mpr ⟨(e y).property, fun g hg => ?_⟩
  have h := congrArg (fun t => (e t).val) (Subgroup.mem_center_iff.mp hy (e.symm ⟨g, hg⟩))
  simpa using h

/-- A central element of `D` fixed by every `w` gives an element of the fixed centre. -/
theorem mem_fixedG_of_central (hL : HasLifts L e act) {y : D}
    (hy : y ∈ Subgroup.center D) (hw : ∀ w, act w y = y) : (e y).val ∈ fixedG L := by
  have hz : (e y).val ∈ center L.toMatrixLGroup := mem_center_of_central e hy
  refine mem_fixedG_of_commute hz fun w => ?_
  obtain ⟨g, hg, hact⟩ := hL w
  refine ⟨g, hg, ?_⟩
  have h := hact y
  rw [hw] at h
  calc g * (e y).val = g * (e y).val * g⁻¹ * g := by group
    _ = (e y).val * g := by rw [h]

/-- If every central element of `D` is fixed, the centre of the dual group is fixed. -/
theorem center_le_fixedG (hL : HasLifts L e act)
    (h : ∀ y ∈ Subgroup.center D, ∀ w, act w y = y) :
    center L.toMatrixLGroup ≤ fixedG L := by
  intro z hz
  have hz1 : z ∈ L.dual := (mem_center_iff.mp hz).1
  have hy := symm_mem_center e hz1 hz
  have hm := mem_fixedG_of_central e act hL hy (h _ hy)
  simpa using hm

end Lifts

/-! ### The central defect -/

section Defect

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}

/-- The central defect is trivial once the central lifts lie in `Ĝ' · Z(Ĝ)^Γ`. -/
theorem centralDefect_eq_one (hOut : OutKernelStatement.{u}) (hred : L.toMatrixLGroup.IsReductiveModel)
    (h : center L.toMatrixLGroup ⊓ D.aut ≤ D.dual ⊔ fixedG L) : centralDefect D = 1 := by
  rw [centralDefect, Subgroup.relIndex_eq_one, hOut L a D hred]
  exact sup_le le_sup_left h

/-- If the endoscopic dual group is trivial, every central lift is fixed: it commutes with a
lift in `𝒢'` of every element of `W`. -/
theorem le_fixedG_of_dual_eq_bot (hAut : AutomorphismIndicesStatement.{u}) {F : Type} [Field F]
    [NumberField F] (A : GlobalData F D) (hred : L.toMatrixLGroup.IsReductiveModel)
    (hcart : HasDiagonalCartan D.dual) (hD : D.dual = ⊥) :
    center L.toMatrixLGroup ⊓ D.aut ≤ fixedG L := by
  intro z hz
  obtain ⟨h1, -⟩ := hAut A hred hcart
  have hcomm : ∀ x ∈ D.group, x.1 * z = z * x.1 := by
    intro x hx
    have hm := ((h1 z hz.1).mp hz) x hx
    rw [hD, Subgroup.mem_bot] at hm
    calc x.1 * z = x.1 * z * x.1⁻¹ * z⁻¹ * (z * x.1) := by group
      _ = z * x.1 := by rw [hm, one_mul]
  obtain ⟨c, -, hc⟩ := D.split
  refine mem_fixedG_of_commute hz.1 fun w => ⟨(c w).1, ?_, hcomm _ (hc w).1⟩
  have hm := D.le (hc w).1
  have he : ((c w).1, w) = c w := Prod.ext rfl (hc w).2.symm
  rw [he]
  exact hm

end Defect

/-! ### Scalars -/

theorem continuous_scalar (N : ℕ) :
    Continuous (Matrix.GeneralLinearGroup.scalar (Fin N) : ℂˣ → ComplexGL N) := by
  apply Continuous.units_map
  change Continuous fun a : ℂ => Matrix.scalar (Fin N) a
  simp only [Matrix.scalar_apply]
  exact (continuous_pi fun _ => continuous_id).matrix_diagonal

theorem exists_scalar {N : ℕ} {y : ComplexGL N} (hy : y ∈ Subgroup.center (ComplexGL N)) :
    ∃ c : ℂˣ, Matrix.GeneralLinearGroup.scalar (Fin N) c = y := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hy
  exact hy

/-- The pinned inverse transpose inverts scalars. -/
theorem theta_scalar (N : ℕ) (c : ℂˣ) :
    UnitaryExtension.theta N (Matrix.GeneralLinearGroup.scalar (Fin N) c) =
      Matrix.GeneralLinearGroup.scalar (Fin N) c⁻¹ := by
  rw [UnitaryExtension.theta, glTwist_one, Shimura.KottwitzDual.twist_apply]
  have h : Shimura.KottwitzDual.transposeInv N ℂ (Matrix.GeneralLinearGroup.scalar (Fin N) c) =
      Matrix.GeneralLinearGroup.scalar (Fin N) c⁻¹ := by
    ext : 1
    rw [Shimura.KottwitzDual.transposeInv_val, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.scalar_apply]
  rw [h, ← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

/-! ### The three models -/

section Models

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}

omit [TopologicalSpace W] in
/-- Split model: the twist-free lifts fix the whole centre. -/
theorem split_center_le (N : ℕ) (e : ComplexGL N ≃* L.dual) (hL : HasLifts L e (fun _ => id)) :
    center L.toMatrixLGroup ≤ fixedG L :=
  center_le_fixedG e _ hL fun _ _ _ => rfl

/-- Quadratic model: the inverse scalar pairs lie in the endoscopic dual group. -/
theorem quadratic_mem_dual (N : ℕ) (e : (ComplexGL N × ComplexGL N) ≃* L.dual)
    (he : Continuous e)
    (hT : HasTwist L e (fun x =>
      (UnitaryExtension.theta N x.2, UnitaryExtension.theta N x.1))) (t : ℂˣ) :
    (e (Matrix.GeneralLinearGroup.scalar (Fin N) t,
      Matrix.GeneralLinearGroup.scalar (Fin N) t⁻¹)).val ∈ D.dual := by
  let sc := Matrix.GeneralLinearGroup.scalar (Fin N) (R := ℂ)
  let f : ℂˣ → ComplexGL L.n := fun t => (e (sc t, sc t⁻¹)).val
  have hf : Continuous f := continuous_subtype_val.comp
    (he.comp ((continuous_scalar N).prodMk ((continuous_scalar N).comp continuous_inv)))
  have hf1 : f 1 = 1 := by
    simp only [f, inv_one, map_one, Prod.mk_one_one, OneMemClass.coe_one]
  have hcentral : ∀ t, (sc t, sc t⁻¹) ∈ Subgroup.center (ComplexGL N × ComplexGL N) := by
    intro t
    refine Subgroup.mem_center_iff.mpr fun g => Prod.ext ?_ ?_
    · exact (Matrix.GeneralLinearGroup.scalar_commute t g.1).symm
    · exact (Matrix.GeneralLinearGroup.scalar_commute t⁻¹ g.2).symm
  have hsub : Set.range f ⊆ {g | g ∈ L.dual ∧ D.s * g = g * D.s} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨(e _).property, ?_⟩
    have hs : D.s * L.twist⁻¹ ∈ L.dual := D.s_mem
    set s' : L.dual := ⟨D.s * L.twist⁻¹, hs⟩
    have hsplit : D.s = s'.val * L.twist := by simp [s']
    have htw : L.twist * f t * L.twist⁻¹ = f t := by
      change L.twist * (e (sc t, sc t⁻¹)).val * L.twist⁻¹ = _
      rw [hT]
      simp only [f, sc, theta_scalar, inv_inv]
    have htw' : L.twist * f t = f t * L.twist := by
      calc L.twist * f t = L.twist * f t * L.twist⁻¹ * L.twist := by group
        _ = f t * L.twist := by rw [htw]
    have hcomm : s'.val * f t = f t * s'.val := by
      have h := congrArg (fun y => (e y).val)
        (Subgroup.mem_center_iff.mp (hcentral t) (e.symm s'))
      simpa [f] using h
    rw [hsplit]
    calc s'.val * L.twist * f t = s'.val * (L.twist * f t) := by rw [mul_assoc]
      _ = f t * (s'.val * L.twist) := by rw [htw', ← mul_assoc, hcomm, mul_assoc]
  have hpre : IsPreconnected (Set.range f) := isPreconnected_range hf
  have h1 : (1 : ComplexGL L.n) ∈ Set.range f := ⟨1, hf1⟩
  exact D.mem_dual_iff.mpr (hpre.subset_connectedComponentIn h1 hsub ⟨t, rfl⟩)

/-- Quadratic model: a central element is a fixed diagonal scalar times an inverse pair. -/
theorem quadratic_le (N : ℕ) (H : Subgroup W)
    (e : (ComplexGL N × ComplexGL N) ≃* L.dual) (he : Continuous e)
    (hL : HasLifts L e (by classical exact fun w x => if w ∈ H then x else x.swap))
    (hT : HasTwist L e (fun x =>
      (UnitaryExtension.theta N x.2, UnitaryExtension.theta N x.1))) :
    center L.toMatrixLGroup ≤ D.dual ⊔ fixedG L := by
  classical
  intro z hz
  let sc := Matrix.GeneralLinearGroup.scalar (Fin N) (R := ℂ)
  have hz1 : z ∈ L.dual := (mem_center_iff.mp hz).1
  obtain ⟨y, hyz, hy⟩ : ∃ y, (e y).val = z ∧ y ∈ Subgroup.center _ :=
    ⟨e.symm ⟨z, hz1⟩, by simp, symm_mem_center e hz1 hz⟩
  have hy1 : y.1 ∈ Subgroup.center (ComplexGL N) := Subgroup.mem_center_iff.mpr fun g =>
    congrArg Prod.fst (Subgroup.mem_center_iff.mp hy (g, 1))
  have hy2 : y.2 ∈ Subgroup.center (ComplexGL N) := Subgroup.mem_center_iff.mpr fun g =>
    congrArg Prod.snd (Subgroup.mem_center_iff.mp hy (1, g))
  obtain ⟨p, hp⟩ := exists_scalar hy1
  obtain ⟨q, hq⟩ := exists_scalar hy2
  obtain ⟨d₀, hd₀⟩ := IsAlgClosed.exists_pow_nat_eq ((p * q⁻¹ : ℂˣ) : ℂ) two_pos
  have hd0 : d₀ ≠ 0 := by
    rintro rfl
    exact Units.ne_zero (p * q⁻¹) (by simpa using hd₀.symm)
  let d : ℂˣ := Units.mk0 d₀ hd0
  have hd : d ^ 2 = p * q⁻¹ := Units.ext (by simpa [d] using hd₀)
  let c : ℂˣ := q * d
  have hcd : c * d = p := by
    calc c * d = q * d ^ 2 := by simp only [c, sq, mul_assoc]
      _ = p := by rw [hd, mul_comm p, ← mul_assoc, mul_inv_cancel, one_mul]
  have hcd' : c * d⁻¹ = q := by simp only [c, mul_inv_cancel_right]
  have hyeq : y = (sc c, sc c) * (sc d, sc d⁻¹) := by
    refine Prod.ext ?_ ?_
    · change y.1 = sc c * sc d
      rw [← map_mul, hcd]
      exact hp.symm
    · change y.2 = sc c * sc d⁻¹
      rw [← map_mul, hcd']
      exact hq.symm
  have hzeq : z = (e (sc c, sc c)).val * (e (sc d, sc d⁻¹)).val := by
    rw [← hyz, hyeq, map_mul, Subgroup.coe_mul]
  have hfix : (e (sc c, sc c)).val ∈ fixedG L := by
    refine mem_fixedG_of_central e _ hL (y := (sc c, sc c)) ?_ (fun w => ?_)
    · refine Subgroup.mem_center_iff.mpr fun g => Prod.ext ?_ ?_
      · exact (Matrix.GeneralLinearGroup.scalar_commute c g.1).symm
      · exact (Matrix.GeneralLinearGroup.scalar_commute c g.2).symm
    · split_ifs <;> rfl
  have hdual : (e (sc d, sc d⁻¹)).val ∈ D.dual := quadratic_mem_dual N e he hT d
  rw [hzeq, sup_comm]
  exact Subgroup.mul_mem_sup hfix hdual

omit [TopologicalSpace W] in
/-- Even orthogonal model in dimension at least four: all central elements are fixed. -/
theorem even_center_le (hEven : EvenFixedCentreStatement.{u}) (m : ℕ) (hm : m ≠ 0)
    (η : W →* ℤˣ) (disc : m = 0 → η ≠ 1) (e : EvenOrthogonal.dual m ≃* L.dual)
    (hL : HasLifts L e (fun w => EvenOrthogonal.twist m η w)) :
    center L.toMatrixLGroup ≤ fixedG L := by
  refine center_le_fixedG e _ hL fun y hy w => ?_
  obtain ⟨-, h1⟩ := hEven W m 1 (fun h => absurd h hm)
  obtain ⟨-, hη⟩ := hEven W m η disc
  have hy1 : y ∈ {z : EvenOrthogonal.dual m | z ∈ Subgroup.center (EvenOrthogonal.dual m) ∧
      ∀ γ, EvenOrthogonal.twist m (1 : W →* ℤˣ) γ z = z} := by
    refine ⟨hy, fun γ => ?_⟩
    simp [EvenOrthogonal.twist]
  have hyη := (hη y).mpr ((h1 y).mp hy1)
  exact hyη.2 w

/-- Binary orthogonal model: the twisted centralizer is finite, so `Ĝ'` is trivial. -/
theorem binary_dual_eq_bot (hEven : EvenFixedCentreStatement.{u}) (η : W →* ℤˣ)
    (disc : (0 : ℕ) = 0 → η ≠ 1) (e : EvenOrthogonal.dual 0 ≃* L.dual)
    (hT : HasTwist L e (EvenOrthogonal.dualAction 0 (-1)))
    (binary : ∀ x y : EvenOrthogonal.dual 0, x * y = y * x) : D.dual = ⊥ := by
  obtain ⟨hcard, -⟩ := hEven W 0 η disc
  set Z := {z : EvenOrthogonal.dual 0 | z ∈ Subgroup.center (EvenOrthogonal.dual 0) ∧
      ∀ γ, EvenOrthogonal.twist 0 η γ z = z} with hZ
  have hZfin : Z.Finite := by
    have : Finite Z := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    exact Set.toFinite _
  let S := {g : ComplexGL L.n | g ∈ L.dual ∧ D.s * g = g * D.s}
  have hS : S ⊆ (fun x => (e x).val) '' Z := by
    rintro g ⟨hg, hgs⟩
    obtain ⟨x, hxg⟩ : ∃ x, (e x).val = g := ⟨e.symm ⟨g, hg⟩, by simp⟩
    refine ⟨x, ⟨Subgroup.mem_center_iff.mpr fun y => binary y x, fun γ => ?_⟩, hxg⟩
    -- the twist fixes `x`
    have hs : D.s * L.twist⁻¹ ∈ L.dual := D.s_mem
    obtain ⟨y, hyv⟩ : ∃ y, (e y).val = D.s * L.twist⁻¹ := ⟨e.symm ⟨_, hs⟩, by simp⟩
    have htw : L.twist * g * L.twist⁻¹ = (e (EvenOrthogonal.dualAction 0 (-1) x)).val := by
      rw [← hxg]
      exact hT x
    have hfix : EvenOrthogonal.dualAction 0 (-1) x = x := by
      have h1 : (e y).val * (e (EvenOrthogonal.dualAction 0 (-1) x)).val =
          (e x).val * (e y).val := by
        rw [hyv, ← htw, hxg]
        calc D.s * L.twist⁻¹ * (L.twist * g * L.twist⁻¹) = D.s * g * L.twist⁻¹ := by group
          _ = g * D.s * L.twist⁻¹ := by rw [hgs]
          _ = g * (D.s * L.twist⁻¹) := by group
      have hxy : (e x).val * (e y).val = (e y).val * (e x).val := by
        have h := congrArg (fun t => (e t).val) (binary x y)
        simpa only [map_mul, Subgroup.coe_mul] using h
      have h2 : (e (y * EvenOrthogonal.dualAction 0 (-1) x)).val = (e (y * x)).val := by
        rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, h1, hxy]
      exact mul_left_cancel (e.injective (Subtype.ext h2))
    rcases Int.units_eq_one_or (η γ) with h | h
    · simp [EvenOrthogonal.twist, h]
    · simp only [EvenOrthogonal.twist, MonoidHom.coe_comp, Function.comp_apply, h]
      exact hfix
  have hSfin : S.Finite := (hZfin.image _).subset hS
  have h1S : (1 : ComplexGL L.n) ∈ S := ⟨L.dual.one_mem, by rw [one_mul, mul_one]⟩
  have : Finite S := hSfin.to_subtype
  rw [eq_bot_iff]
  intro g hg
  have hg' := D.mem_dual_iff.mp hg
  rw [connectedComponentIn_eq_image h1S, connectedComponent_eq_singleton,
    Set.image_singleton, Set.mem_singleton_iff] at hg'
  exact (Subgroup.mem_bot).mpr hg'

end Models

section Facts

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}

/-- The facts specific to each of the three models. -/
theorem model_facts (hAut : AutomorphismIndicesStatement.{u})
    (hEven : EvenFixedCentreStatement.{u}) (hKappa : KappaOrdersStatement.{u})
    (A : GlobalData F D) (hred : L.toMatrixLGroup.IsReductiveModel)
    (hcart : HasDiagonalCartan D.dual) {c : ℕ} (hM : HeckeCentre.Model L c) :
    componentOrder (kappaG L) = c ∧ Finite (kappaG L) ∧ 0 < c ∧
      center L.toMatrixLGroup ⊓ D.aut ≤ D.dual ⊔ fixedG L := by
  rcases hM with ⟨N, hN, e, he, hL, hT⟩ | ⟨N, hN, H, hH, e, he, hL, hT⟩ |
    ⟨m, η, disc, e, hL, hT, binary⟩
  · obtain ⟨hcard, hord⟩ := hKappa.1 L N hN e he hL hT
    refine ⟨hord, Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num), by norm_num, ?_⟩
    exact inf_le_left.trans ((split_center_le N e hL).trans le_sup_right)
  · obtain ⟨hcard, hord⟩ := hKappa.2.1 L N hN H hH e he hL hT
    refine ⟨hord, Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num), by norm_num, ?_⟩
    exact inf_le_left.trans (quadratic_le N H e he hL hT)
  · obtain ⟨hbot, hord⟩ := hKappa.2.2.1 L m η disc e hL
    refine ⟨hord, by rw [hbot]; infer_instance, by norm_num, ?_⟩
    by_cases hm : m = 0
    · subst hm
      have hD := binary_dual_eq_bot (D := D) hEven η disc e hT (binary rfl)
      exact (le_fixedG_of_dual_eq_bot hAut A hred hcart hD).trans le_sup_right
    · exact inf_le_left.trans ((even_center_le hEven m hm η disc e hL).trans le_sup_right)

/-- A finite κ gives finitely many twist-fixed characters of the split lattice. -/
theorem finite_kappa (hDet : ArthurDeterminantStatement.{u}) (A : GlobalData F D)
    (h : Finite (kappaG L)) : Finite (Kappa A.θ) := by
  obtain ⟨⟨eK, -, -⟩, -⟩ := hDet A
  exact Finite.of_equiv _ eK.toMulEquiv.toEquiv

/-- The general correction: the index and central-defect factors cancel. -/
theorem corrected_eq_mw (hMW : MWArthurCoefficientStatement.{u})
    (hDet : ArthurDeterminantStatement.{u}) (hAut : AutomorphismIndicesStatement.{u})
    (A : GlobalData F D) (hred : L.toMatrixLGroup.IsReductiveModel)
    (hcart : HasDiagonalCartan D.dual) :
    HeckeCentre.corrected A = mwCoefficient A := by
  obtain ⟨-, -, -, -, -, -, harthmw, -⟩ := hMW A hred hcart
  obtain ⟨-, hidx, -⟩ := hDet A
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hq, -⟩ := hAut A hred hcart
  unfold HeckeCentre.corrected
  rw [harthmw, mul_div_cancel_left₀]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hidx.ne') (Nat.cast_ne_zero.mpr hq.ne')

/-- When κ is finite the restriction map is surjective and `j A` is the component order. -/
theorem det_facts (hDet : ArthurDeterminantStatement.{u}) (A : GlobalData F D)
    (hfin : Finite (Kappa A.θ)) :
    Function.Surjective (kappaRestriction A.θ) ∧ j A = (componentOrder (kappaG L) : ℚ) := by
  have hs : Function.Surjective A.G.splitMap := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨m, rfl⟩ := Representation.Coinvariants.mk_surjective A.G.ρ x
    exact ⟨m, rfl⟩
  have : Module.Finite ℤ A.G.splitLattice :=
    Module.Finite.of_surjective A.G.splitMap.toAddMonoidHom.toIntLinearMap hs
  have h := hDet A
  have hjiff := h.2.2.2.2.2.1
  have hr : Function.Surjective (kappaRestriction A.θ) :=
    (h.2.2.2.2.2.2 (Or.inr (Or.inr (by rw [movingLattice_eq_top A.θ hfin, sup_top_eq])))).1
  exact ⟨hr, hjiff.mpr hr⟩

/-- With a surjective restriction and trivial central defect the coefficients agree. -/
theorem mw_facts (hMW : MWArthurCoefficientStatement.{u}) (A : GlobalData F D)
    (hred : L.toMatrixLGroup.IsReductiveModel) (hcart : HasDiagonalCartan D.dual)
    (hr : Function.Surjective (kappaRestriction A.θ)) (hq1 : centralDefect D = 1) :
    mwCoefficient A = arthurCoefficient A ∧
      ksCoefficient A = (componentOrder (kappaG L) : ℚ) * arthurCoefficient A := by
  have h := hMW A hred hcart
  have hqks := h.2.2.2.2.2.2.2.1
  have hiff := h.2.2.2.2.2.2.2.2.1
  refine ⟨hiff.mpr ⟨hr, hq1⟩, ?_⟩
  rw [hq1, Nat.cast_one, one_mul] at hqks
  exact hqks

/-- The conclusions for one of the three models. -/
theorem model_conclusion (hMW : MWArthurCoefficientStatement.{u})
    (hDet : ArthurDeterminantStatement.{u}) (hOut : OutKernelStatement.{u})
    (hAut : AutomorphismIndicesStatement.{u}) (hEven : EvenFixedCentreStatement.{u})
    (hKappa : KappaOrdersStatement.{u}) (hKer : KerOneStatement)
    (hHecke : HeckeKernelsStatement.{u}) (A : GlobalData F D)
    (hred : L.toMatrixLGroup.IsReductiveModel) (hcart : HasDiagonalCartan D.dual)
    {c : ℕ} (hM : HeckeCentre.Model L c) :
    componentOrder (kappaG L) = c ∧ j A = (c : ℚ) ∧
      Function.Surjective (kappaRestriction A.θ) ∧ centralDefect D = 1 ∧
      mwCoefficient A = arthurCoefficient A ∧
      mwCoefficient A = (c : ℚ)⁻¹ * ksCoefficient A ∧
      (HeckeCentre.CyclicPieces A.G.ρ → HeckeCentre.CyclicPieces A.H.ρ →
        k A = 1 ∧ mwCoefficient A = HeckeCentre.weight D c) := by
  have hmf := model_facts hAut hEven hKappa A hred hcart hM
  obtain ⟨hc, hfin, hcpos, hcd⟩ := hmf
  have hdf := det_facts hDet A (finite_kappa hDet A hfin)
  obtain ⟨hr, hjc⟩ := hdf
  have hj : j A = (c : ℚ) := by rw [hjc, hc]
  have hq1 : centralDefect D = 1 := centralDefect_eq_one hOut hred hcd
  have hmw := mw_facts hMW A hred hcart hr hq1
  obtain ⟨hma, hqks⟩ := hmw
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
  have hks : mwCoefficient A = (c : ℚ)⁻¹ * ksCoefficient A := by
    rw [hc] at hqks
    rw [hqks, ← hma, inv_mul_cancel_left₀ hcq]
  refine ⟨hc, hj, hr, hq1, hma, hks, fun hG hH => ?_⟩
  have hk := (hHecke hKer).2 A hG hH
  obtain ⟨-, -, hk1, harth⟩ := hk
  refine ⟨hk1, ?_⟩
  rw [hma, harth, hc, HeckeCentre.weight]

end Facts

end HeckeWeightProof

open HeckeWeightProof

/-- The precise correction in general, and the specialization of (3.2.4)–(3.2.6) for the
global twists. -/
theorem heckeWeight : HeckeWeightStatement.{u} := by
  intro hMW hDet hOut hAut hEven hKappa hKer hHecke W _ _ F _ _ L a D A hred hcart
  exact ⟨corrected_eq_mw hMW hDet hAut A hred hcart, fun _ hM =>
    model_conclusion hMW hDet hOut hAut hEven hKappa hKer hHecke A hred hcart hM⟩

end Langlands.Stabilization.Global
