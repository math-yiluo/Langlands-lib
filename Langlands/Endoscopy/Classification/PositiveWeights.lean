import Langlands.Endoscopy.Classification.PositivePresentation
import Langlands.Endoscopy.Parameter.WeilConstituents
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Separation of good summands from nonzero exponents -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind Parameter.GlobalGL Matrix CoTempered.PacketCoordinates
open scoped Classical
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W]

private theorem zero_of_bounded_power [IsTopologicalGroup W]
    (ν : WeilNorm W) (hn : ∃ w, 1 < ν.norm w) (s : ℝ) (hs : s ≠ 0)
    {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    (f : Y → ℂ) (hf : Continuous f) (c : ℂ)
    (h : ∀ w, ∃ b ∈ K, f b = ((ν.norm w ^ s : ℝ) : ℂ) * c) : c = 0 := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨w,hw⟩ := hn
  obtain ⟨v,hv⟩ : ∃ v, 1 < ν.norm v ^ s := by
    rcases lt_or_gt_of_ne hs with hs | hs
    · refine ⟨w⁻¹,Real.one_lt_rpow_of_pos_of_lt_one_of_neg (ν.positive _) ?_ hs⟩
      rw [map_inv]; exact inv_lt_one_of_one_lt₀ hw
    · exact ⟨w,Real.one_lt_rpow hw hs⟩
  by_contra hc
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / ‖c‖) hv
  obtain ⟨b,hb,hf'⟩ := h (v ^ n)
  specialize hM b hb
  rw [hf',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (Real.rpow_pos_of_pos (ν.positive _) _),map_pow,← Real.rpow_natCast_mul
      (ν.positive v).le,mul_comm (n : ℝ), Real.rpow_mul_natCast (ν.positive v).le] at hM
  exact (not_lt_of_ge hM) ((div_lt_iff₀ (norm_pos_iff.mpr hc)).mp hn)

variable {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {n m : ℕ}

/-- A family of operators vanishing on zero, of given exponent on the Weil
subgroup. The matrices after removing the norm twist lie in one compact set. -/
structure WeightModel (ν : WeilNorm G.Weil) (s : ℝ)
    (U : ASource nonarchimedean G.Weil → (Fin m → ℂ) → Fin m → ℂ) where
  zero : ∀ z, U z 0 = 0
  core : G.Weil → Matrix (Fin m) (Fin m) ℂ
  bound : Set (Matrix (Fin m) (Fin m) ℂ)
  compact : IsCompact bound
  mem : ∀ w, core w ∈ bound
  action : ∀ w x, U ((w,1),1) x = ((ν.norm w ^ s : ℝ) : ℂ) • (core w *ᵥ x)

private theorem conjugate_weil (w : G.Weil) : ∃ v : G.Weil,
    (familyConj G).c ((w,1),1) = ((v,1),1) := by
  cases G <;> exact ⟨_,rfl⟩

namespace WeightModel
variable {s : ℝ} {U : ASource nonarchimedean G.Weil → (Fin m → ℂ) → Fin m → ℂ}
    (D : WeightModel ν s U)

include D in
theorem no_good (hn : ∃ w, 1 < ν.norm w) (hs : s ≠ 0)
    (hc : ∀ z, ν.norm ((familyConj G).c z).1.1 = ν.norm z.1.1)
    (a : AHom nonarchimedean G.Weil n) (hi : (matrixObject a).IsIrreducible)
    {ε : ℂ} (hp : HasParity (familyConj G) a ε)
    (T : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (ht : ∀ z x, T ((a z).val *ᵥ x) = U z (T x)) : T = 0 := by
  let ker : Subrepresentation (matrixObject a).representation :=
    ⟨LinearMap.ker T,by
      intro z x hx
      change Fin n → ℂ at x
      change T x = 0 at hx
      change T ((a z).val *ᵥ x) = 0
      rw [ht,hx,D.zero]⟩
  rcases eq_bot_or_eq_top ker with hk | hk
  · have hker : LinearMap.ker T = ⊥ := congrArg Subrepresentation.toSubmodule hk
    obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective hker
    have hl (x : Fin n → ℂ) : L (T x) = x := LinearMap.congr_fun hL x
    obtain ⟨_,B,hB,_⟩ := hp
    have he (w : G.Weil) (x : Fin n → ℂ) :
        (a ((w,1),1)).val *ᵥ x = ((ν.norm w ^ s : ℝ) : ℂ) • L (D.core w *ᵥ T x) := by
      rw [← hl ((a ((w,1),1)).val *ᵥ x),ht,D.action,map_smul]
    have van (x y : Fin n → ℂ) : B x y = 0 := by
      let f (b : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ) :=
        B (L (b.1 *ᵥ T x)) (L (b.2 *ᵥ T y))
      have hf : Continuous f :=
        (B.toContinuousBilinearMap.continuous.comp
          (L.continuous_of_finiteDimensional.comp (continuous_fst.matrix_mulVec continuous_const))).clm_apply
          (L.continuous_of_finiteDimensional.comp (continuous_snd.matrix_mulVec continuous_const))
      apply zero_of_bounded_power ν hn (-(s+s)) (by grind) (D.compact.prod D.compact) f hf
      intro w
      obtain ⟨v,hv⟩ := conjugate_weil (G := G) w
      have ew : ν.norm v = ν.norm w := by simpa only [hv] using hc ((w,1),1)
      refine ⟨(D.core v,D.core w),⟨D.mem _,D.mem _⟩,?_⟩
      have hχ : ((ν.norm w ^ s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (ν.positive w) s).ne'
      have e := hB.2 ((w,1),1) x y
      rw [hv,he,he,ew,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at e
      rw [← e,Real.rpow_neg (ν.positive w).le,Real.rpow_add (ν.positive w),
        Complex.ofReal_inv,Complex.ofReal_mul]
      unfold f
      field_simp
    exact LinearMap.ext fun x => by rw [hB.1.1 x (van x),map_zero]; rfl
  · exact LinearMap.ker_eq_top.mp (congrArg Subrepresentation.toSubmodule hk)

end WeightModel

variable {B : PacketTable.{u,v,w,i,g,r,o} G.extension}

namespace PositiveFactor
variable (F : PositiveFactor (G := G) B) (ν : WeilNorm G.Weil)

def upModel : WeightModel ν F.exponent (F.up ν) where
  zero z := by simp [up]
  core w := (aWeil F.ρ.val w).val
  bound := Units.val '' closure (Set.range (aWeil F.ρ.val))
  compact := F.ρ.property.2.image Units.continuous_val
  mem w := ⟨_,subset_closure ⟨w,rfl⟩,rfl⟩
  action _ _ := rfl

def downModel : WeightModel ν (-F.exponent) (F.down ν) where
  zero z := by simp [down]
  core w := (((F.ρ.val ((familyConj G).c ((w,1),1)))⁻¹).val)ᵀ
  bound := (fun A : ComplexGL F.dim => (A⁻¹).valᵀ) '' closure (Set.range (aWeil F.ρ.val))
  compact := F.ρ.property.2.image Units.continuous_coe_inv.matrix_transpose
  mem w := by
    obtain ⟨v,hv⟩ := conjugate_weil (G := G) w
    rw [hv]
    exact ⟨_,subset_closure ⟨v,rfl⟩,rfl⟩
  action _ _ := rfl

end PositiveFactor

namespace PositivePresentation
variable {x : G.PlusParam} (p : PositivePresentation B ν x)

def projUp (j : Fin p.t) : (Fin G.degree → ℂ) →ₗ[ℂ] (p.gl j).Space where
  toFun y := (p.split y).2.1 j
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

def projDown (j : Fin p.t) : (Fin G.degree → ℂ) →ₗ[ℂ] (p.gl j).Space where
  toFun y := (p.split y).2.2 j
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

/-- Every irreducible of either parity maps entirely into the residual space. -/
theorem good_image (a : AHom nonarchimedean G.Weil n) (hi : (matrixObject a).IsIrreducible)
    {ε : ℂ} (hp : HasParity (familyConj G) a ε)
    (T : (Fin n → ℂ) →ₗ[ℂ] (Fin G.degree → ℂ))
    (ht : ∀ z y, T ((a z).val *ᵥ y) = (p.total.val z).val *ᵥ T y)
    (y : Fin n → ℂ) : (p.split (T y)).2 = 0 := by
  apply Prod.ext
  · funext j
    have h := ((p.gl j).upModel ν).no_good p.nontrivial (p.gl j).positive.ne'
      p.invariant a hi hp ((p.projUp j).comp T) (by
        intro z v
        simp only [LinearMap.comp_apply,projUp,LinearMap.coe_mk,AddHom.coe_mk,ht,p.intertwines])
    exact LinearMap.congr_fun h y
  · funext j
    have h := ((p.gl j).downModel ν).no_good p.nontrivial (neg_ne_zero.mpr (p.gl j).positive.ne')
      p.invariant a hi hp ((p.projDown j).comp T) (by
        intro z v
        simp only [LinearMap.comp_apply,projDown,LinearMap.coe_mk,AddHom.coe_mk,ht,p.intertwines])
    exact LinearMap.congr_fun h y

include p in
/-- A nonempty positive presentation always lies outside the bounded locus. -/
theorem unbounded : ¬ WeilBounded x.val := by
  rw [← p.total_eq,weilBounded_iff]
  intro h
  let j : Fin p.t := ⟨0,p.nonempty⟩
  let k : Fin (p.gl j).dim := ⟨0,(p.gl j).dim_pos⟩
  let y := p.split.symm (0,Pi.single j (fun _ => (1 : ℂ)),0)
  have hy : p.projUp j y k = 1 := by
    change (p.split y).2.1 j k = 1
    simp [y]
  let f (b : ComplexGL G.degree × ComplexGL (p.gl j).dim) :=
    ((b.2⁻¹).val *ᵥ (p.projUp j (b.1.val *ᵥ y))) k
  have hf : Continuous f := (continuous_apply k).comp
    ((Units.continuous_coe_inv.comp continuous_snd).matrix_mulVec
      ((p.projUp j).continuous_of_finiteDimensional.comp
        ((Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_const)))
  apply one_ne_zero (α := ℂ)
  apply zero_of_bounded_power ν p.nontrivial (p.gl j).exponent (p.gl j).positive.ne'
    (h.prod (p.gl j).ρ.property.2) f hf
  intro w
  refine ⟨(aWeil p.total.val w, aWeil (p.gl j).ρ.val w),
    ⟨subset_closure ⟨w,rfl⟩,subset_closure ⟨w,rfl⟩⟩,?_⟩
  have he : p.projUp j ((aWeil p.total.val w).val *ᵥ y) =
      ((ν.norm w ^ (p.gl j).exponent : ℝ) : ℂ) •
        ((aWeil (p.gl j).ρ.val w).val *ᵥ p.projUp j y) := by
    change (p.split ((p.total.val ((w,1),1)).val *ᵥ y)).2.1 j = _
    rw [p.intertwines]
    rfl
  change (((aWeil (p.gl j).ρ.val w)⁻¹).val *ᵥ
    p.projUp j ((aWeil p.total.val w).val *ᵥ y)) k = _
  rw [he, mulVec_smul, mulVec_mulVec, ← Units.val_mul,inv_mul_cancel,Units.val_one,
    one_mulVec,Pi.smul_apply,hy,smul_eq_mul]

end PositivePresentation
end Langlands.Endoscopy.Classification.PacketTable
