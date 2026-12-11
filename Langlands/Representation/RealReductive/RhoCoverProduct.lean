import Langlands.Representation.RealReductive.CartanFourierCoefficientStatement
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-! # The product decomposition of the ρ-cover -/

set_option autoImplicit false

noncomputable section

open Langlands.Analysis
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The Cartan subgroup inherits a commutative group structure for connected real points. -/
@[instance_reducible]
def cartanSubgroupCommGroup (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsCartanSubalgebra 𝔥) :
    CommGroup (R.cartanSubgroup 𝔥) :=
  { (inferInstance : Group (R.cartanSubgroup 𝔥)) with
    mul_comm := fun x y =>
      Subtype.ext (R.commute_of_mem_cartanSubgroup hR h𝔥 x.2 y.2).eq }

/-- The character defining the ρ-cover is continuous. -/
theorem continuous_rhoSquareCharacter (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    Continuous (R.rhoSquareCharacter 𝔥 Φ) := by
  change Continuous fun h => R.rhoSquareCharacter 𝔥 Φ h
  simp only [rhoSquareCharacter_apply]
  exact continuous_finsetProd _ fun α _ => R.continuous_cartanRootCharacter 𝔥 α

/-- A continuous complex character of a compact group has unit norm. -/
theorem norm_char_eq_one_of_compact {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] (ψ : K →* ℂˣ) (hψ : Continuous ψ) (x : K) :
    ‖(ψ x : ℂ)‖ = 1 := by
  have hc : Continuous (fun t => ‖(ψ t : ℂ)‖) := (Units.continuous_val.comp hψ).norm
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hpos : 0 < ‖(ψ y : ℂ)‖ := norm_pos_iff.mpr (ψ y).ne_zero
  have hle (t : K) : ‖(ψ t : ℂ)‖ ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hpos
    have hbound : ‖(ψ (t * y) : ℂ)‖ ≤ ‖(ψ y : ℂ)‖ := hy (Set.mem_univ _)
    simpa only [map_mul, Units.val_mul, norm_mul, one_mul] using hbound
  refine le_antisymm (hle x) ?_
  calc
    1 = ‖(ψ x : ℂ)‖ * ‖(ψ x⁻¹ : ℂ)‖ := by
      rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
    _ ≤ ‖(ψ x : ℂ)‖ := mul_le_of_le_one_right (norm_nonneg _) (hle x⁻¹)

/-- The factors above the compact part of a Cartan subgroup form a compact group. -/
theorem compactSpace_rhoCoverCompactPart (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    CompactSpace (R.rhoCoverCompactPart 𝔥 Φ) := by
  let T := R.cartanCompactPart 𝔥
  let C := R.rhoCoverCompactPart 𝔥 Φ
  let ψ := R.rhoSquareCharacter 𝔥 Φ
  let i : T →* R.cartanSubgroup 𝔥 := Subgroup.inclusion inf_le_left
  let : CompactSpace T := isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔥)
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hψ : Continuous (ψ.comp i) := (continuous_rhoSquareCharacter Φ).comp hi
  have hunit (t : T) : ‖(ψ (i t) : ℂ)‖ = 1 := norm_char_eq_one_of_compact (ψ.comp i) hψ t
  have hCircle : Continuous Circle.toUnits :=
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
  let S : Set (T × Circle) := {y | Circle.toUnits y.2 ^ 2 = ψ (i y.1)}
  have hS : IsClosed S :=
    isClosed_eq ((hCircle.comp continuous_snd).pow 2) (hψ.comp continuous_fst)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let f : S → C := fun y => ⟨⟨(i y.val.1, Circle.toUnits y.val.2), y.2⟩, y.val.1.2⟩
  have hf : Continuous f :=
    (((hi.comp continuous_fst).prodMk (hCircle.comp continuous_snd)).comp
      continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  have hsurj : Function.Surjective f := by
    intro x
    let t : T := ⟨((x.val.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup), x.2⟩
    have hnorm : ‖(x.val.val.2 : ℂ)‖ = 1 := by
      have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) x.val.2
      change ‖((x.val.val.2 ^ 2 : ℂˣ) : ℂ)‖ = ‖(ψ (i t) : ℂ)‖ at h
      rw [Units.val_pow_eq_pow_val, norm_pow, hunit] at h
      exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (x.val.val.2 : ℂ)])
    let z : Circle := ⟨(x.val.val.2 : ℂ), mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hz : Circle.toUnits z = x.val.val.2 := Units.ext rfl
    refine ⟨⟨(t, z), ?_⟩, Subtype.ext (Subtype.ext (Prod.ext rfl hz))⟩
    change (Circle.toUnits z) ^ 2 = ψ (i t)
    rw [hz]
    exact x.val.2
  exact ⟨hsurj.range_eq ▸ isCompact_range hf⟩

private theorem exists_cartanSubgroupPolarMul (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) :
    ∃ e : R.cartanCompactPart 𝔥 × Multiplicative (R.cartanSplitSubspace 𝔥) ≃ₜ*
        R.cartanSubgroup 𝔥,
      ∀ (t : R.cartanCompactPart 𝔥) (X : R.cartanSplitSubspace 𝔥),
        ((e (t, Multiplicative.ofAdd X) : R.zeroGroup) : G) =
          ((t : R.zeroGroup) : G) * R.exp X := by
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥
  refine ⟨ContinuousMulEquiv.mk' e ?_, he⟩
  rintro ⟨t, X⟩ ⟨s, Y⟩
  apply Subtype.ext
  apply Subtype.ext
  change (((e (t * s, X.toAdd + Y.toAdd) : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) =
    (((e (t, X.toAdd) : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) *
      (((e (s, Y.toAdd) : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)
  simp only [he, Subgroup.coe_mul]
  have hXY := R.commute_of_mem_thetaStableCartan h𝔥 X.toAdd.2.1 Y.toAdd.2.1
  rw [Submodule.coe_add, R.exp_add_of_commute hXY]
  have hXs := (R.commute_of_mem_cartanSubgroup hR h𝔥.1 (e (1, X.toAdd)).2 s.2.1).map
    R.zeroGroup.subtype
  have hXs' : Commute (R.exp X.toAdd) ((s : R.zeroGroup) : G) := by
    change Commute (((e (1, X.toAdd) : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)
      ((s : R.zeroGroup) : G) at hXs
    simpa only [he, Subgroup.coe_one, one_mul] using hXs
  calc
    _ = (t : G) * (((s : G) * R.exp X.toAdd) * R.exp Y.toAdd) := by
      simp only [mul_assoc]
    _ = _ := by rw [← hXs'.eq]; simp only [mul_assoc]

/-- The ρ-cover is the product of the preimage of the compact part and a real
vector group. The square root on the split factor comes from halving the
exponential parameter. -/
theorem exists_rhoCoverProduct (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    Nonempty (R.rhoCover 𝔥 Φ ≃ₜ*
      R.rhoCoverCompactPart 𝔥 Φ ×
        Multiplicative (Fin (Module.finrank ℝ (R.cartanSplitSubspace 𝔥)) → ℝ)) := by
  let := cartanSubgroupCommGroup hR h𝔥.1
  obtain ⟨e, he⟩ := exists_cartanSubgroupPolarMul hR h𝔥
  let V := R.cartanSplitSubspace 𝔥
  let M := Multiplicative V
  let L := R.rhoCover 𝔥 Φ
  let C := R.rhoCoverCompactPart 𝔥 Φ
  let π := R.rhoCoverProjection 𝔥 Φ
  have hπ : Continuous π := continuous_subtype_val.fst
  let p : L →* M := (MonoidHom.snd _ _).comp (e.symm.toMulEquiv.toMonoidHom.comp π)
  have hp : Continuous p := (e.symm.continuous.comp hπ).snd
  let s : M →* R.cartanSubgroup 𝔥 :=
    e.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)
  have hs : Continuous s := e.continuous.comp (continuous_const.prodMk continuous_id)
  let half : M →* M :=
    { toFun := fun X => Multiplicative.ofAdd ((2 : ℝ)⁻¹ • X.toAdd)
      map_one' := congrArg Multiplicative.ofAdd (smul_zero (A := V) (2 : ℝ)⁻¹)
      map_mul' := fun X Y => congrArg Multiplicative.ofAdd
        (smul_add (2 : ℝ)⁻¹ X.toAdd Y.toAdd) }
  have hhalfVal : Continuous (fun X : M => (2 : ℝ)⁻¹ • X.toAdd) :=
    (continuous_const : Continuous (fun _ : M => (2 : ℝ)⁻¹)).smul continuous_toAdd
  have hhalf : Continuous half := continuous_ofAdd.comp hhalfVal
  let ψ := R.rhoSquareCharacter 𝔥 Φ
  let a := s.prod ((ψ.comp s).comp half)
  have ha (X : M) : a X ∈ L := by
    change (ψ (s (half X))) ^ 2 = ψ (s X)
    rw [← map_pow, ← map_pow, pow_two]
    congr 2
    change ((2 : ℝ)⁻¹ • X.toAdd) + ((2 : ℝ)⁻¹ • X.toAdd) = X.toAdd
    rw [← add_smul]
    norm_num
  let σ : M →* L := MonoidHom.codRestrict a L ha
  have hσ : Continuous σ :=
    (hs.prodMk ((continuous_rhoSquareCharacter Φ).comp (hs.comp hhalf))).subtype_mk ha
  have hps (X : M) : p (σ X) = X := by
    change (e.symm (e (1, X))).2 = X
    rw [e.symm_apply_apply]
  have he_zero (t : R.cartanCompactPart 𝔥) :
      ((e (t, 1) : R.zeroGroup) : G) = ((t : R.zeroGroup) : G) := by
    simpa only [ofAdd_zero, ZeroMemClass.coe_zero, exp_zero, mul_one] using he t 0
  have hker (x : L) : x ∈ C ↔ p x = 1 := by
    change (π x : R.zeroGroup) ∈ R.cartanCompactPart 𝔥 ↔ (e.symm (π x)).2 = 1
    constructor
    · intro hx
      let t : R.cartanCompactPart 𝔥 := ⟨(π x : R.zeroGroup), hx⟩
      have ht : e (t, 1) = π x := Subtype.ext (Subtype.ext (he_zero t))
      rw [← ht, e.symm_apply_apply]
    · intro hx
      let t := (e.symm (π x)).1
      have ht : (t, 1) = e.symm (π x) := Prod.ext rfl hx.symm
      have heq : e (t, 1) = π x := by rw [ht, e.apply_symm_apply]
      have heq' : (π x : R.zeroGroup) = (t : R.zeroGroup) :=
        Subtype.ext ((congrArg (fun h : R.cartanSubgroup 𝔥 => ((h : R.zeroGroup) : G))
          heq).symm.trans (he_zero t))
      exact heq'.symm ▸ t.2
  have hcompact (x : L) : x * (σ (p x))⁻¹ ∈ C := by
    apply (hker _).mpr
    rw [p.map_mul, p.map_inv, hps]
    exact mul_inv_cancel (p x)
  let E : L ≃ₜ* C × M :=
    { toFun := fun x => (⟨x * (σ (p x))⁻¹, hcompact x⟩, p x)
      invFun := fun (c, X) => c.val * σ X
      left_inv := fun _ => inv_mul_cancel_right _ _
      right_inv := by
        rintro ⟨c, X⟩
        have hc : p c.val = 1 := (hker c.val).mp c.2
        have heq : p (c.val * σ X) = X := by rw [map_mul, hc, hps, one_mul]
        apply Prod.ext
        · apply Subtype.ext
          change c.val * σ X * (σ (p (c.val * σ X)))⁻¹ = c.val
          rw [heq, mul_inv_cancel_right]
        · exact heq
      map_mul' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change x * y * (σ (p (x * y)))⁻¹ = x * (σ (p x))⁻¹ * (y * (σ (p y))⁻¹)
          rw [p.map_mul, σ.map_mul, mul_inv_rev]
          ac_rfl
        · exact p.map_mul x y
      continuous_toFun := (continuous_id.mul (hσ.comp hp).inv).subtype_mk _ |>.prodMk hp
      continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul
        (hσ.comp continuous_snd) }
  let eV := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let eCoord : C × M ≃ₜ* C × Multiplicative (Fin (Module.finrank ℝ V) → ℝ) :=
    ContinuousMulEquiv.mk' ((Homeomorph.refl C).prodCongr eV.toHomeomorph)
      (fun x y => Prod.ext rfl (eV.map_add x.2.toAdd y.2.toAdd))
  exact ⟨E.trans eCoord⟩

end Langlands.RealReductive.RealReductiveGroup
