import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure

/-!
# Stable conjugation of centralizers of regular points

For a ring with an algebra involution `σ`, a unit `a` and a unitary `v`, the conjugate
`a v a⁻¹` is unitary exactly when `σ(a) a` commutes with `v`. For the group
`G = productUnitaryGroup ι n p` and a regular point `γ` this shows that a conjugation by a unit
of `ι → M_n(ℂ)` that maps `γ` into `G` maps the whole centralizer of `γ` in `G`, and its Lie
algebra, into `G` and its Lie algebra.
-/

namespace Langlands.RealReductive

open Langlands.Shimura

noncomputable section

section Involution

variable {A : Type*} [Ring A] [Algebra ℝ A] (σ : AlgebraInvolution ℝ A)

/-- A unitary unit `v` has `σ(v) = v⁻¹`. -/
theorem units_eq_inv_of_mem_unitary {v : Aˣ} (hv : v ∈ σ.unitary) : σ.units v = v⁻¹ := by
  rw [σ.mem_unitary_iff] at hv
  apply Units.ext
  rw [AlgebraInvolution.units_val]
  calc σ (v : A) = ((v⁻¹ : Aˣ) : A) * ((v : A) * σ v) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((v⁻¹ : Aˣ) : A) := by rw [hv, mul_one]

/-- **Unitary conjugates.** For a unitary `v` and a unit `a`, the conjugate `a v a⁻¹` is
unitary exactly when `σ(a) a` commutes with `v`. -/
theorem conj_mem_unitary_iff (a : Aˣ) {v : Aˣ} (hv : v ∈ σ.unitary) :
    a * v * a⁻¹ ∈ σ.unitary ↔ Commute (σ.units a * a) v := by
  have hσv := units_eq_inv_of_mem_unitary σ hv
  have key : a * v * a⁻¹ * σ.units (a * v * a⁻¹) =
      a * (v * (σ.units a * a)⁻¹ * v⁻¹ * (σ.units a * a)) * a⁻¹ := by
    simp only [AlgebraInvolution.units_mul, AlgebraInvolution.units_inv, hσv]
    group
  have hmem : ∀ x : Aˣ, x ∈ σ.unitary ↔ x * σ.units x = 1 := fun x => by
    rw [σ.mem_unitary_iff, Units.ext_iff]
    rfl
  rw [hmem, key, conj_eq_one_iff, ← Commute.inv_left_iff]
  set b := σ.units a * a
  constructor
  · intro h
    have h1 : v * b⁻¹ * v⁻¹ = b⁻¹ := mul_eq_one_iff_eq_inv.1 (by simpa using h)
    calc b⁻¹ * v = v * b⁻¹ * v⁻¹ * v := by rw [h1]
      _ = v * b⁻¹ := by group
  · intro h
    rw [← h.eq]
    group

/-- **Skew conjugates.** For `X` with `σ(X) = -X` and a unit `a`, the conjugate `a X a⁻¹` is
again skew exactly when `σ(a) a` commutes with `X`. -/
theorem conj_skew_iff (a : Aˣ) {X : A} (hX : σ X = -X) :
    σ ((a : A) * X * ((a⁻¹ : Aˣ) : A)) = -((a : A) * X * ((a⁻¹ : Aˣ) : A)) ↔
      Commute (σ a * a) X := by
  set b : Aˣ := σ.units a with hb
  have hbinv : σ ((a⁻¹ : Aˣ) : A) = ((b⁻¹ : Aˣ) : A) := by
    rw [hb, ← AlgebraInvolution.units_inv, AlgebraInvolution.units_val]
  have hσ : σ ((a : A) * X * ((a⁻¹ : Aˣ) : A)) = -(((b⁻¹ : Aˣ) : A) * X * (b : A)) := by
    rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul, hbinv, hX]
    simp [hb, mul_assoc]
  have hba : σ (a : A) * a = (b : A) * a := by rw [hb, AlgebraInvolution.units_val]
  rw [hσ, neg_inj, hba]
  constructor
  · intro h
    change (b : A) * a * X = X * (b * a)
    calc (b : A) * a * X = b * ((a : A) * X * ((a⁻¹ : Aˣ) : A)) * a := by
          simp [mul_assoc]
      _ = b * (((b⁻¹ : Aˣ) : A) * X * b) * a := by rw [h]
      _ = X * (b * a) := by simp [← mul_assoc]
  · intro h
    have h' : (b : A) * a * X = X * (b * a) := h
    calc ((b⁻¹ : Aˣ) : A) * X * b
        = ((b⁻¹ : Aˣ) : A) * (X * (b * a)) * ((a⁻¹ : Aˣ) : A) := by simp [mul_assoc]
      _ = ((b⁻¹ : Aˣ) : A) * ((b : A) * a * X) * ((a⁻¹ : Aˣ) : A) := by rw [h']
      _ = (a : A) * X * ((a⁻¹ : Aˣ) : A) := by simp [← mul_assoc]

end Involution

section Unitary

variable {ι : Type*} {n : ℕ} {p : ι → ℕ}

local notation "σ" => productUnitaryInvolution ι n p
local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

/-- For a regular point `γ` and a unit `a` with `a γ a⁻¹ ∈ G`, the element `σ(a) a` commutes
with every matrix that commutes with `γ`. -/
theorem commute_of_conj_mem {γ : productUnitaryGroup ι n p} (hγ : IsRegularPoint ι n p γ)
    {a : (ProductMatrices ι n)ˣ}
    (ha : a * (γ : (ProductMatrices ι n)ˣ) * a⁻¹ ∈ productUnitaryGroup ι n p)
    {X : ProductMatrices ι n} (hX : Commute X (unitaryMatrices ι n p γ)) :
    Commute (((σ).units a * a : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) X := by
  have h := (conj_mem_unitary_iff σ a γ.2).1 ha
  exact commute_of_isRegularPoint hγ h.units_val hX

/-- Conjugation by a unit that maps a regular point `γ` into `G` maps every point of `G`
commuting with `γ` into `G`. -/
theorem conj_mem_of_commute {γ : productUnitaryGroup ι n p} (hγ : IsRegularPoint ι n p γ)
    {a : (ProductMatrices ι n)ˣ}
    (ha : a * (γ : (ProductMatrices ι n)ˣ) * a⁻¹ ∈ productUnitaryGroup ι n p)
    {w : productUnitaryGroup ι n p}
    (hw : Commute (unitaryMatrices ι n p w) (unitaryMatrices ι n p γ)) :
    a * (w : (ProductMatrices ι n)ˣ) * a⁻¹ ∈ productUnitaryGroup ι n p := by
  rw [conj_mem_unitary_iff σ a w.2]
  exact Units.ext (commute_of_conj_mem hγ ha hw).eq

/-- Conjugation by a unit that maps a regular point `γ` into `G` maps every vector of the Lie
algebra commuting with `γ` into the Lie algebra. -/
theorem conj_mem_unitaryLie_of_commute {γ : productUnitaryGroup ι n p}
    (hγ : IsRegularPoint ι n p γ) {a : (ProductMatrices ι n)ˣ}
    (ha : a * (γ : (ProductMatrices ι n)ˣ) * a⁻¹ ∈ productUnitaryGroup ι n p)
    {X : ProductMatrices ι n} (hXL : X ∈ unitaryLie ι n p)
    (hX : Commute X (unitaryMatrices ι n p γ)) :
    (a : ProductMatrices ι n) * X * ((a⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) ∈
      unitaryLie ι n p := by
  have hskew : σ X = -X := (mem_unitaryLie_iff X).1 hXL
  rw [mem_unitaryLie_iff]
  refine (conj_skew_iff σ a hskew).2 ?_
  have h := commute_of_conj_mem hγ ha hX
  simpa [Units.val_mul, AlgebraInvolution.units_val] using h


/-- Units `b` with `b u b⁻¹ = u` commute with `u` as matrices. -/
theorem commute_val_of_conj_eq {b u : Aˣ} (h : b * u * b⁻¹ = u) : Commute (b : A) (u : A) := by
  have h' : b * u = u * b := by rw [← h, inv_mul_cancel_right, h]
  exact congrArg Units.val h'

/-- If a unit `b` commutes with the matrices of a regular point `u`, and `γ` commutes with `u`,
then `b` commutes with `γ`, as units. -/
theorem conj_eq_of_isRegularPoint {u : G} (hu : IsRegularPoint ι n p u) {b γ : Aˣ}
    (hb : Commute (b : A) (unitaryMatrices ι n p u)) (hγ : Commute (γ : A) (unitaryMatrices ι n p u)) :
    b * γ * b⁻¹ = γ := by
  have hc : Commute (b : A) (γ : A) := commute_of_isRegularPoint hu hb hγ
  have : b * γ = γ * b := Units.ext hc.eq
  rw [this, mul_inv_cancel_right]

/-- **Centralizers of regular points.** A regular point `u` commuting with a regular point `γ`
has the same centralizer as `γ`. -/
theorem pointCentralizer_eq_of_mem {γ u : G} (hγ : IsRegularPoint ι n p γ)
    (hu : IsRegularPoint ι n p u) (hmem : u ∈ pointCentralizer ι n p γ) :
    pointCentralizer ι n p u = pointCentralizer ι n p γ := by
  have huγ := mem_pointCentralizer_iff_commute.1 hmem
  ext x
  rw [mem_pointCentralizer_iff_commute, mem_pointCentralizer_iff_commute]
  exact ⟨fun hx => commute_of_isRegularPoint hu hx huγ.symm,
    fun hx => commute_of_isRegularPoint hγ hx huγ⟩

/-- A regular point `u` commuting with a regular point `γ` has the same centralizer Lie algebra
as `γ`. -/
theorem centralizerLie_eq_of_mem {γ u : G} (hγ : IsRegularPoint ι n p γ)
    (hu : IsRegularPoint ι n p u) (hmem : u ∈ pointCentralizer ι n p γ) :
    centralizerLie ι n p (unitaryMatrices ι n p u) =
      centralizerLie ι n p (unitaryMatrices ι n p γ) := by
  have huγ := mem_pointCentralizer_iff_commute.1 hmem
  ext X
  simp only [centralizerLie, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  refine and_congr_right fun _ => ⟨fun hX => ?_, fun hX => ?_⟩
  · exact (commute_of_isRegularPoint hu (Commute.symm hX) huγ.symm).eq.symm
  · exact (commute_of_isRegularPoint hγ (Commute.symm hX) huγ).eq.symm

/-- Conjugation by a unit `a` with `a γ a⁻¹ = δ`, for a regular point `γ`, maps the centralizer
of `γ` into the centralizer of `δ`. -/
def conjCentralizerHom {γ δ : G} (hγ : IsRegularPoint ι n p γ) (a : Aˣ)
    (hδ : (δ : Aˣ) = a * γ * a⁻¹) :
    pointCentralizer ι n p γ →* pointCentralizer ι n p δ where
  toFun u := ⟨⟨a * (u : Aˣ) * a⁻¹, conj_mem_of_commute hγ (hδ ▸ δ.2)
      (mem_pointCentralizer_iff_commute.1 u.2)⟩, by
    rw [mem_pointCentralizer_iff_commute]
    have hu : (u : Aˣ) * γ = γ * u :=
      Units.ext (mem_pointCentralizer_iff_commute.1 u.2).eq
    have : a * (u : Aˣ) * a⁻¹ * δ = δ * (a * (u : Aˣ) * a⁻¹) := by
      rw [hδ]
      calc a * (u : Aˣ) * a⁻¹ * (a * γ * a⁻¹) = a * ((u : Aˣ) * γ) * a⁻¹ := by group
        _ = a * (γ * (u : Aˣ)) * a⁻¹ := by rw [hu]
        _ = a * γ * a⁻¹ * (a * (u : Aˣ) * a⁻¹) := by group
    exact congrArg Units.val this⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    simp
  map_mul' u v := by
    apply Subtype.ext; apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group


@[simp] theorem conjCentralizerHom_apply {γ δ : G} (hγ : IsRegularPoint ι n p γ) (a : Aˣ)
    (hδ : (δ : Aˣ) = a * γ * a⁻¹) (u : pointCentralizer ι n p γ) :
    ((conjCentralizerHom hγ a hδ u : G) : Aˣ) = a * (u : Aˣ) * a⁻¹ := rfl

theorem continuous_conjCentralizerHom {γ δ : G} (hγ : IsRegularPoint ι n p γ) (a : Aˣ)
    (hδ : (δ : Aˣ) = a * γ * a⁻¹) : Continuous (conjCentralizerHom hγ a hδ) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  change Continuous fun u : pointCentralizer ι n p γ => a * ((u : G) : Aˣ) * a⁻¹
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
    continuous_const

/-- **Stable conjugation of centralizers.** For regular points `γ` and `δ = a γ a⁻¹` with
`a ∈ ∏_i GL_n(ℂ)`, conjugation by `a` is an isomorphism of topological groups from the centralizer
of `γ` onto the centralizer of `δ`. -/
def conjCentralizerEquiv {γ δ : G} (hγ : IsRegularPoint ι n p γ) (hδr : IsRegularPoint ι n p δ)
    (a : Aˣ) (hδ : (δ : Aˣ) = a * γ * a⁻¹) :
    pointCentralizer ι n p γ ≃ₜ* pointCentralizer ι n p δ where
  toFun := conjCentralizerHom hγ a hδ
  invFun := conjCentralizerHom hδr a⁻¹ (by rw [hδ]; group)
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    simp only [conjCentralizerHom_apply]
    group
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext
    simp only [conjCentralizerHom_apply]
    group
  map_mul' := map_mul _
  continuous_toFun := continuous_conjCentralizerHom hγ a hδ
  continuous_invFun := continuous_conjCentralizerHom hδr a⁻¹ _

@[simp] theorem conjCentralizerEquiv_apply {γ δ : G} (hγ : IsRegularPoint ι n p γ)
    (hδr : IsRegularPoint ι n p δ) (a : Aˣ) (hδ : (δ : Aˣ) = a * γ * a⁻¹)
    (u : pointCentralizer ι n p γ) :
    ((conjCentralizerEquiv hγ hδr a hδ u : G) : Aˣ) = a * (u : Aˣ) * a⁻¹ := rfl

/-- **Simultaneous conjugacy.** Let `x` be regular and `y` commute with `x`. If the conjugates
`a x a⁻¹` and `b x b⁻¹` are points of `G` that are conjugate in `G`, then so are the points
`a y a⁻¹` and `b y b⁻¹`. -/
theorem isConj_conj_of_isConj {x y : G} (hx : IsRegularPoint ι n p x)
    (hyx : Commute (unitaryMatrices ι n p y) (unitaryMatrices ι n p x)) {a b : Aˣ}
    {x₁ x₂ y₁ y₂ : G} (hx₁ : (x₁ : Aˣ) = a * x * a⁻¹) (hx₂ : (x₂ : Aˣ) = b * x * b⁻¹)
    (hy₁ : (y₁ : Aˣ) = a * y * a⁻¹) (hy₂ : (y₂ : Aˣ) = b * y * b⁻¹) (h : IsConj x₁ x₂) :
    IsConj y₁ y₂ := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  have hg' : (g : Aˣ) * (a * x * a⁻¹) * (g : Aˣ)⁻¹ = b * x * b⁻¹ := by
    rw [← hx₁, ← hx₂, ← hg]
    rfl
  set c : Aˣ := b⁻¹ * g * a with hc
  have hcx : c * x * c⁻¹ = x := by
    calc c * x * c⁻¹ = b⁻¹ * ((g : Aˣ) * (a * x * a⁻¹) * (g : Aˣ)⁻¹) * b := by
          rw [hc]; group
      _ = x := by rw [hg']; group
  have hcy : c * y * c⁻¹ = y :=
    conj_eq_of_isRegularPoint hx (commute_val_of_conj_eq hcx) hyx
  refine isConj_iff.2 ⟨g, Subtype.ext ?_⟩
  change (g : Aˣ) * y₁ * (g : Aˣ)⁻¹ = y₂
  rw [hy₁, hy₂]
  calc (g : Aˣ) * (a * y * a⁻¹) * (g : Aˣ)⁻¹ = b * (c * y * c⁻¹) * b⁻¹ := by
        rw [hc]; group
    _ = b * y * b⁻¹ := by rw [hcy]

end Unitary

end

end Langlands.RealReductive
