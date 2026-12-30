import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenFlags

/-! # The split even orthogonal Levi with a maximal isotropic step -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks SplitBC SplitBC.LeviBlocks

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

private theorem no_middle (x : Index .sp (m + 1 - c.finish.last)) : False := by
  have h := x.isLt
  simp [EvenOrthogonal.Cuts.last_finish, SplitBC.size] at h

variable {K : Type*} [RCLike K]

private theorem sign_finish (x : Index .sp (m+1)) :
    gramSign .sp (m+1) K x = if cutLabel .sp c.finish x < 0 then 1 else -1 := by
  obtain ⟨u, rfl⟩ := cellPos_surjective c.finish x
  rcases u with ⟨k, i⟩ | p | ⟨k, i⟩
  · rw [cutLabel_cellPos_inl, ite_eq_left (key_neg c.finish k.2)]
    exact gramSign_blockPos c.finish K k i
  · exact (no_middle c p).elim
  · rw [cutLabel_cellPos_inr, ite_eq_right (not_lt.mpr (neg_nonneg.mpr (key_neg c.finish k.2).le))]
    exact gramSign_rev_blockPos c.finish K k i

local notation "G" => GeneralLinear (size SplitBC.Family.sp (m+1)) K
local notation "L" => cutLabel SplitBC.Family.sp c.finish

/-- On the block diagonal subgroup, the reversal signs of the symplectic
form cancel since the label distinguishes the two isotropic halves. -/
theorem twist_gramUnit_finish (g : G) (hg : IsBlockDiagonal L (g⁻¹ : G).val) :
    SelfDualBlocks.twist (gramUnit .sp (m+1) K) g =
      SelfDualBlocks.twist (evenGram m true K) g := by
  ext x y
  rw [twist_gramUnit_apply, twist_evenGram_apply]
  change _ = (g⁻¹ : G).val y.rev x.rev
  by_cases h : L y.rev = L x.rev
  · have he : gramSign .sp (m+1) K y.rev = gramSign .sp (m+1) K x.rev := by
      rw [sign_finish c, sign_finish c, h]
    rw [he, LeviBlocks.inv_mul_mul_cancel]
  · rw [hg y.rev x.rev h, mul_zero, zero_mul]

/-- Block matrix on the chosen maximal isotropic space and the inverse
transpose on its paired space. -/
def wingMatrix : c.finish.Blocks K →* G :=
  (leviHom .sp c.finish K).comp (MonoidHom.inl _ _)

theorem wingMatrix_blockDiagonal (a : c.finish.Blocks K) :
    IsBlockDiagonal L (wingMatrix c a).val :=
  (mem_leviSubgroup_iff K (cutLabel_monotone c.finish) _).mp
    (leviHom_mem_leviSubgroup c.finish a 1)

theorem wingMatrix_mem (a : c.finish.Blocks K) : wingMatrix c a ∈ evenSO m true K := by
  refine ⟨(mem_isometries_iff _ _).mpr ?_, MonoidHom.mem_ker.mpr ?_⟩
  · have hd : IsBlockDiagonal L ((wingMatrix c a)⁻¹ : G).val := by
      rw [← map_inv]
      exact wingMatrix_blockDiagonal c _
    rw [← twist_gramUnit_finish c _ hd]
    change SelfDualBlocks.twist _ (leviHom .sp c.finish K (a, 1)) = _
    rw [twist_leviHom, map_one]
    rfl
  · apply Units.ext
    change (leviHom .sp c.finish K (a, 1)).val.det = 1
    rw [det_leviHom, Units.val_one, Matrix.det_one]

def wingBlocks (g : G) (hg : IsBlockDiagonal L g.val)
    (hi : IsBlockDiagonal L (g⁻¹ : G).val) : c.finish.Blocks K :=
  (blockUnits (b := .sp) c.finish g hg hi).1

theorem wingMatrix_wingBlocks (g : G) (hg hi) (ho : g ∈ evenO m true K) :
    wingMatrix c (wingBlocks c g hg hi) = g := by
  have hs : g ∈ points .sp (m+1) K := by
    rw [SplitBC.mem_points_iff, twist_gramUnit_finish c _ hi]
    exact ⟨(mem_isometries_iff _ _).mp ho, by simp [detCut]⟩
  have he : (blockUnits (b := .sp) c.finish g hg hi).2 = 1 :=
    Units.ext (Matrix.ext fun x _ => (no_middle c x).elim)
  change leviHom .sp c.finish K ((blockUnits c.finish g hg hi).1, 1) = g
  rw [← he, Prod.mk.eta, leviHom_blockUnits c.finish g hg hi hs]

theorem wingBlocks_wingMatrix (a : c.finish.Blocks K) (hg hi) :
    wingBlocks c (wingMatrix c a) hg hi = a :=
  congrArg Prod.fst (blockUnits_leviHom (b := .sp) c.finish a 1 hg hi)

/-- Both orthogonal groups give the same matrix chart. -/
def wingLeviEquiv {H : Subgroup G} (M : Subgroup H) (hS : evenSO m true K ≤ H)
    (hO : H ≤ evenO m true K)
    (hM : ∀ g : H, g ∈ M ↔ IsBlockDiagonal L g.val.val) : c.finish.Blocks K ≃ₜ* M where
  toFun a := ⟨⟨wingMatrix c a, hS (wingMatrix_mem c a)⟩,
    (hM _).mpr (wingMatrix_blockDiagonal c a)⟩
  invFun g := wingBlocks c g.val.val ((hM g.val).mp g.2) ((hM g.val⁻¹).mp (inv_mem g.2))
  left_inv a := wingBlocks_wingMatrix c a _ _
  right_inv g := Subtype.ext (Subtype.ext (wingMatrix_wingBlocks c _ _ _ (hO g.val.2)))
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul (wingMatrix c) a b))
  continuous_toFun := (((continuous_leviHom c.finish).comp
    (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hg : Continuous fun g : M => g.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    exact continuous_pi fun k => Units.continuous_iff.mpr
      ⟨(Units.continuous_val.comp hg).matrix_submatrix _ _,
        (Units.continuous_coe_inv.comp hg).matrix_submatrix _ _⟩

variable [IsModuleTopology ℝ (evenMat m K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

/-- GL product for the special orthogonal flag ending at the first isotropic half. -/
def specialWingEquiv : c.finish.Blocks K ≃ₜ*
    (specialFlag m true K hp L (cutLabel_isSelfDual c.finish)).pair.leviSubgroup :=
  wingLeviEquiv c _ le_rfl inf_le_left
    (special_levi m true K hp (by simp) L (cutLabel_isSelfDual c.finish))

/-- GL product for the same flag in the full orthogonal group. -/
def fullWingEquiv : c.finish.Blocks K ≃ₜ*
    (orthogonalFlag m true K hp L (cutLabel_isSelfDual c.finish)).pair.leviSubgroup :=
  wingLeviEquiv c _ inf_le_left le_rfl fun g => by
    rw [orthogonal_levi m true K hp (by simp) L (cutLabel_isSelfDual c.finish)]
    exact and_iff_left fun he => by
      obtain ⟨i, _, _, hi, _⟩ := he.2
      exact (EvenOrthogonal.MatrixModel.cutLabel_finish_ne_zero c i hi).elim

theorem specialWingEquiv_apply (a : c.finish.Blocks K) :
    (specialWingEquiv c hp a).val.val = wingMatrix c a := rfl

theorem fullWingEquiv_apply (a : c.finish.Blocks K) :
    (fullWingEquiv c hp a).val.val = wingMatrix c a := rfl

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
