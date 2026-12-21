import Langlands.Endoscopy.Data.OutUnitaryForm
import Langlands.Algebra.KrekninCharZero

/-! # A torus normalized by a finite-order automorphism of a compact matrix group

Let `K ≤ U(n)` be a compact connected matrix group with Lie algebra `𝔨`, and let `d` be an
invertible matrix of finite order normalizing `K`, with `θ = Ad d`. For a maximal commutative
subspace `𝔱'` of the fixed algebra `𝔨^θ`, the commutant `𝔪` of `𝔱'` in `𝔨` is `θ`-stable with
`𝔪^θ = 𝔱'` central in `𝔪`; Kreknin's theorem makes `𝔪` solvable, hence commutative because it
consists of skew-Hermitian matrices. So `𝔱 = 𝔪` is a `θ`-stable maximal commutative subspace of
`𝔨` containing a `θ`-fixed regular element, and an element of `K` commuting with `𝔨^θ` is the
exponential of an element of `𝔱`.
-/

noncomputable section
set_option autoImplicit false

open Matrix NormedSpace Langlands.LinearLieGroup

namespace Langlands.Endoscopy.Data.OutKernel

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- Conjugation `X ↦ d X d⁻¹` by an invertible matrix, as a real linear map. -/
def conjLin (d : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := (d : Matrix (Fin n) (Fin n) ℂ) * X * ((d⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' c X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem conjLin_apply (d : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    conjLin d X =
      (d : Matrix (Fin n) (Fin n) ℂ) * X * ((d⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

theorem conjLin_mul (d : GL (Fin n) ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    conjLin d (X * Y) = conjLin d X * conjLin d Y := by
  simp only [conjLin_apply, mul_assoc]
  rw [← mul_assoc ((d⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (d : Matrix (Fin n) (Fin n) ℂ),
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem conjLin_commute (d : GL (Fin n) ℂ) {X Y : Matrix (Fin n) (Fin n) ℂ} (h : Commute X Y) :
    Commute (conjLin d X) (conjLin d Y) := by
  rw [Commute, SemiconjBy, ← conjLin_mul, ← conjLin_mul, h.eq]

theorem conjLin_mul_left (d e : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    conjLin (d * e) X = conjLin d (conjLin e X) := by
  simp only [conjLin_apply, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

theorem conjLin_one (X : Matrix (Fin n) (Fin n) ℂ) : conjLin 1 X = X := by
  simp [conjLin_apply]

theorem conjLin_pow_apply (d : GL (Fin n) ℂ) (k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (conjLin d ^ k) X = conjLin (d ^ k) X := by
  induction k with
  | zero => simp [conjLin_one]
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', conjLin_mul_left]

/-- `exp (d X d⁻¹) = d exp X d⁻¹`. -/
theorem expUnit_conjLin (d : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    expUnit (Matrix (Fin n) (Fin n) ℂ) (conjLin d X) =
      d * expUnit (Matrix (Fin n) (Fin n) ℂ) X * d⁻¹ :=
  expUnit_conj d X

/-- Conjugation by an element normalizing a closed subgroup preserves its Lie algebra. -/
theorem conjLin_mem_lieSubmodule {K : Subgroup (GL (Fin n) ℂ)} (hK : IsClosed (K : Set (GL (Fin n) ℂ)))
    {d : GL (Fin n) ℂ} (hdK : ∀ k ∈ K, d * k * d⁻¹ ∈ K) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieSubmodule K hK) : conjLin d X ∈ lieSubmodule K hK := by
  intro t
  rw [← map_smul, expUnit_conjLin]
  exact hdK _ (hX t)

/-- Units commuting as matrices commute. -/
theorem units_commute_iff {u v : GL (Fin n) ℂ} :
    Commute u v ↔ Commute (u : Matrix (Fin n) (Fin n) ℂ) (v : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro h
    exact congrArg Units.val h
  · intro h
    exact Units.ext h

/-- **A `θ`-stable maximal torus through a fixed regular element.** Let `K ≤ U(n)` be compact
and connected with Lie algebra `𝔨`, and `d` of finite order normalizing `K`. If `u ∈ K` commutes
with every `θ`-fixed element of `𝔨` (`θ = Ad d`), there is a maximal commutative subspace `𝔱` of
`𝔨` stable under `θ`, containing a `θ`-fixed element `H₀` whose commutant in `𝔨` is `𝔱`, with
`u = exp Y` for some `Y ∈ 𝔱`. -/
theorem exists_fixed_torus (K : Subgroup (GL (Fin n) ℂ)) (hKU : K ≤ unitaryUnits n)
    (hKc : IsCompact (K : Set (GL (Fin n) ℂ))) (hKconn : IsConnected (K : Set (GL (Fin n) ℂ)))
    (d : GL (Fin n) ℂ) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1)
    (hdK : ∀ k ∈ K, d * k * d⁻¹ ∈ K) {u : GL (Fin n) ℂ} (hu : u ∈ K)
    (huc : ∀ X ∈ lieSubmodule K hKc.isClosed, conjLin d X = X →
      Commute (u : Matrix (Fin n) (Fin n) ℂ) X) :
    ∃ 𝔱 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      IsMaximalCommutative (lieSubmodule K hKc.isClosed) 𝔱 ∧
      (∀ X ∈ 𝔱, conjLin d X ∈ 𝔱) ∧
      (∃ H₀ ∈ 𝔱, conjLin d H₀ = H₀ ∧
        ∀ X ∈ lieSubmodule K hKc.isClosed, Commute H₀ X → X ∈ 𝔱) ∧
      ∃ Y ∈ 𝔱, expUnit (Matrix (Fin n) (Fin n) ℂ) Y = u := by
  classical
  set 𝔨 := lieSubmodule K hKc.isClosed with h𝔨
  have hskew : ∀ X ∈ 𝔨, Xᴴ = -X := fun X hX => conjTranspose_eq_neg_of_mem_lieAlgebra hKU hX
  have hθ : ∀ X ∈ 𝔨, conjLin d X ∈ 𝔨 := fun X hX => conjLin_mem_lieSubmodule _ hdK hX
  -- The fixed algebra `𝔨^θ` and a maximal commutative subspace `𝔱'` of it.
  let 𝔨θ : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {X | X ∈ 𝔨 ∧ conjLin d X = X}
      add_mem' := fun ha hb => ⟨𝔨.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
      zero_mem' := ⟨𝔨.zero_mem, map_zero _⟩
      smul_mem' := fun c X hX => ⟨𝔨.smul_mem c hX.1, by rw [map_smul, hX.2]⟩ }
  obtain ⟨𝔱', h𝔱'⟩ := exists_isMaximalCommutative 𝔨θ
  have h𝔱'𝔨 : ∀ T ∈ 𝔱', T ∈ 𝔨 := fun T hT => (h𝔱'.le hT).1
  have h𝔱'θ : ∀ T ∈ 𝔱', conjLin d T = T := fun T hT => (h𝔱'.le hT).2
  -- The commutant `𝔪` of `𝔱'` in `𝔨`.
  let 𝔪 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {X | X ∈ 𝔨 ∧ ∀ T ∈ 𝔱', Commute T X}
      add_mem' := fun ha hb =>
        ⟨𝔨.add_mem ha.1 hb.1, fun T hT => (ha.2 T hT).add_right (hb.2 T hT)⟩
      zero_mem' := ⟨𝔨.zero_mem, fun T _ => Commute.zero_right T⟩
      smul_mem' := fun c X hX => ⟨𝔨.smul_mem c hX.1, fun T hT => (hX.2 T hT).smul_right c⟩ }
  have hmem𝔪 : ∀ {X}, X ∈ 𝔪 ↔ X ∈ 𝔨 ∧ ∀ T ∈ 𝔱', Commute T X := Iff.rfl
  have h𝔱'𝔪 : ∀ T ∈ 𝔱', T ∈ 𝔪 := fun T hT => ⟨h𝔱'𝔨 T hT, fun S hS => h𝔱'.commute S hS T hT⟩
  have hθ𝔪 : ∀ X ∈ 𝔪, conjLin d X ∈ 𝔪 := by
    intro X hX
    refine ⟨hθ X hX.1, fun T hT => ?_⟩
    have := conjLin_commute d (hX.2 T hT)
    rwa [h𝔱'θ T hT] at this
  let 𝔪L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    { 𝔪 with
      lie_mem' := by
        intro X Y hX hY
        refine ⟨?_, fun T hT => ?_⟩
        · rw [LieRing.of_associative_ring_bracket]
          exact Langlands.RealReductive.mul_sub_mul_mem_lieSubmodule hKc.isClosed hX.1 hY.1
        · rw [LieRing.of_associative_ring_bracket]
          exact ((hX.2 T hT).mul_right (hY.2 T hT)).sub_right
            ((hY.2 T hT).mul_right (hX.2 T hT)) }
  -- `θ` restricted to `𝔪`.
  let σ : 𝔪L →ₗ⁅ℝ⁆ 𝔪L :=
    { toFun := fun X => ⟨conjLin d (X : Matrix (Fin n) (Fin n) ℂ), hθ𝔪 X X.2⟩
      map_add' := fun X Y => Subtype.ext (map_add (conjLin d) (X : Matrix (Fin n) (Fin n) ℂ) Y)
      map_smul' := fun c X => Subtype.ext (map_smul (conjLin d) c (X : Matrix (Fin n) (Fin n) ℂ))
      map_lie' := by
        intro X Y
        apply Subtype.ext
        simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, map_sub,
          conjLin_mul] }
  have hσ : σ.toLinearMap ^ m = 1 := by
    have key : ∀ k : ℕ, ∀ X : 𝔪L, (((σ.toLinearMap ^ k) X : 𝔪L) : Matrix (Fin n) (Fin n) ℂ) =
        conjLin (d ^ k) (X : Matrix (Fin n) (Fin n) ℂ) := by
      intro k
      induction k with
      | zero => intro X; simp [conjLin_one]
      | succ k ih =>
        intro X
        rw [pow_succ', Module.End.mul_apply, pow_succ', conjLin_mul_left, ← ih]
        rfl
    ext X : 1
    apply Subtype.ext
    rw [key, hdm, conjLin_one, Module.End.one_apply]
  have hfix : ∀ x : 𝔪L, σ x = x → ∀ y : 𝔪L, ⁅x, y⁆ = 0 := by
    intro x hx y
    have hxθ : conjLin d x = x := congrArg Subtype.val hx
    have hx𝔱' : (x : Matrix (Fin n) (Fin n) ℂ) ∈ 𝔱' :=
      h𝔱'.maximal _ ⟨x.2.1, hxθ⟩ fun T hT => (x.2.2 T hT).symm
    have hxy : Commute (x : Matrix (Fin n) (Fin n) ℂ) y := y.2.2 _ hx𝔱'
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, hxy.eq, sub_self]
    rfl
  have : LieAlgebra.IsSolvable 𝔪L := Langlands.Algebra.Kreknin.isSolvable_of_pow_eq_one σ hm hσ hfix
  have hcomm𝔪 : ∀ X ∈ 𝔪, ∀ Y ∈ 𝔪, Commute X Y := fun X hX Y hY =>
    commute_of_isSolvable 𝔪L (fun Z hZ => hskew Z hZ.1) hX hY
  have hmax : IsMaximalCommutative 𝔨 𝔪 :=
    { le := fun X hX => hX.1
      commute := hcomm𝔪
      maximal := fun X hX hc => ⟨hX, fun T hT => (hc T (h𝔱'𝔪 T hT)).symm⟩ }
  -- A regular element of `𝔱'`.
  obtain ⟨H₀, hH₀, hreg⟩ := exists_regular_of_commute (B := traceForm n)
    (fun X hX => traceForm_pos hX) 𝔱' h𝔱'.commute
    (fun T hT X Y => traceForm_commutator_skew (hskew T (h𝔱'𝔨 T hT)) X Y)
  refine ⟨𝔪, hmax, hθ𝔪, ⟨H₀, h𝔱'𝔪 H₀ hH₀, h𝔱'θ H₀ hH₀, fun X hX hc => ⟨hX, hreg X hc⟩⟩, ?_⟩
  -- The exponential: work in the identity component of the centralizer of `u` in `K`.
  set Z := K ⊓ Subgroup.centralizer {u} with hZdef
  have hZc : IsClosed (Z : Set (GL (Fin n) ℂ)) := isClosed_inf_centralizer hKc.isClosed u
  set Ku := identityComponent Z with hKudef
  have hKuZ : Ku ≤ Z := identityComponent_le Z
  have hKuK : Ku ≤ K := hKuZ.trans inf_le_left
  have hKuc : IsCompact (Ku : Set (GL (Fin n) ℂ)) :=
    hKc.of_isClosed_subset (isClosed_identityComponent hZc) hKuK
  have hKuconn : IsConnected (Ku : Set (GL (Fin n) ℂ)) := isConnected_identityComponent Z
  have hmemZ : ∀ {g : GL (Fin n) ℂ}, g ∈ Z ↔ g ∈ K ∧ Commute (u : Matrix (Fin n) (Fin n) ℂ) g := by
    intro g
    rw [hZdef, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (congrArg Units.val h2).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (Units.ext h2.eq).symm⟩
  -- `u ∈ Ku`.
  have huKu : u ∈ Ku := by
    obtain ⟨W, hW, hWu⟩ := subset_expUnit_image_of_isCompact isInvariantPositiveForm_traceForm
      hKU hKc hKconn hu
    have hX : ∀ t : ℝ, expUnit (Matrix (Fin n) (Fin n) ℂ) (t • W) ∈ Z := by
      intro t
      refine hmemZ.2 ⟨hW t, ?_⟩
      rw [← hWu, coe_expUnit, coe_expUnit]
      exact ((Commute.refl W).smul_right t).exp_right.exp_left
    have := expUnit_smul_mem_identityComponent hX 1
    rwa [one_smul, hWu] at this
  -- `𝔱'` lies in the Lie algebra of `Ku`.
  have h𝔱'Ku : ∀ T ∈ 𝔱', T ∈ lieSubmodule Ku hKuc.isClosed := by
    intro T hT t
    refine expUnit_smul_mem_identityComponent (fun s => hmemZ.2 ⟨h𝔱'𝔨 T hT s, ?_⟩) t
    rw [coe_expUnit]
    exact ((huc T (h𝔱'𝔨 T hT) (h𝔱'θ T hT)).smul_right s).exp_right
  have hKu𝔨 : ∀ X ∈ lieSubmodule Ku hKuc.isClosed, X ∈ 𝔨 := fun X hX t => hKuK (hX t)
  let 𝔰 := 𝔪 ⊓ lieSubmodule Ku hKuc.isClosed
  have h𝔰 : IsMaximalCommutative (lieSubmodule Ku hKuc.isClosed) 𝔰 :=
    { le := inf_le_right
      commute := fun X hX Y hY => hcomm𝔪 X hX.1 Y hY.1
      maximal := fun X hX hc => ⟨⟨hKu𝔨 X hX, fun T hT =>
        (hc T ⟨h𝔱'𝔪 T hT, h𝔱'Ku T hT⟩).symm⟩, hX⟩ }
  have hu𝔰 : ∀ X ∈ 𝔰, Commute (u : Matrix (Fin n) (Fin n) ℂ) X := by
    intro X hX
    apply commute_of_forall_commute_exp
    intro t
    have := (hmemZ.1 (hKuZ (hX.2 t))).2
    rwa [coe_expUnit] at this
  obtain ⟨Y, hY, hYu⟩ := exists_mem_expUnit_eq_of_commute isInvariantPositiveForm_traceForm
    (hKuK.trans hKU) hKuc hKuconn h𝔰 huKu hu𝔰
  exact ⟨Y, hY.1, hYu⟩

end Langlands.Endoscopy.Data.OutKernel
