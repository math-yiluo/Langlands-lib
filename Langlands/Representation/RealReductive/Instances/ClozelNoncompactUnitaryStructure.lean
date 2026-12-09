import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.ZeroReductive
import Langlands.Shimura.Unitary.HarrisUnitaryConnectedness

/-!
# Basic structure of the real reductive group `U(n - 1, 1)`

For the real reductive group `clozelNoncompactUnitary n` (the unitary group `U(n - 1, 1)` of
the involution `ClozelRealPlace.noncompactInvolution n` on `Unit → M_n(ℂ)`), this module proves
that it is of inner type, that `⁰G = G`, that it is connected for `0 < n`, and that its Lie
algebra is `{X | X + σ X = 0}`. See the paired Markdown.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

/-- `U(n - 1, 1)` is of inner type: its real points are connected, so Harish-Chandra's
inner-type condition holds. -/
theorem clozelNoncompactUnitary_isInnerType (n : ℕ) : (clozelNoncompactUnitary n).IsInnerType :=
  connectedRealPointsInnerType _ _ (clozelNoncompactUnitary n)
    (clozelNoncompactUnitaryConnectedRealPoints n)

/-- For `U(n - 1, 1)` the subgroup `⁰G` is the whole group. -/
theorem clozelNoncompactUnitary_zeroGroup (n : ℕ) : (clozelNoncompactUnitary n).zeroGroup = ⊤ :=
  (generalLinearStructure n).2.2.2

/-- For `0 < n` the unitary group `U(n - 1, 1)` is connected. -/
theorem connectedSpace_clozelNoncompactUnitary {n : ℕ} (hn : 0 < n) :
    ConnectedSpace (ClozelRealPlace.noncompactInvolution n).unitary := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  exact harrisUnitaryConnectedness (r := r) (I := Unit) (d := ())

/-- For `0 < n` the subgroup `⁰G` of `U(n - 1, 1)` is connected. -/
theorem connectedSpace_clozelNoncompactUnitary_zeroGroup {n : ℕ} (hn : 0 < n) :
    ConnectedSpace (clozelNoncompactUnitary n).zeroGroup := by
  have := connectedSpace_clozelNoncompactUnitary hn
  have h : IsConnected ((clozelNoncompactUnitary n).zeroGroup :
      Set (ClozelRealPlace.noncompactInvolution n).unitary) := by
    rw [clozelNoncompactUnitary_zeroGroup, Subgroup.coe_top]
    exact isConnected_univ
  exact Subtype.connectedSpace h

namespace RealReductiveGroup

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If `⁰G = G`, then `⁰(⁰G)` is all of `⁰G`. -/
theorem zeroReductive_zeroGroup_eq_top (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (h : R.zeroGroup = ⊤) : (R.zeroReductive hR).zeroGroup = ⊤ := by
  rw [eq_top_iff]
  intro g _ χ hχ
  let e : G →* R.zeroGroup :=
    (MonoidHom.id G).codRestrict R.zeroGroup fun x => h ▸ Subgroup.mem_top x
  have he : Continuous e := continuous_id.subtype_mk _
  exact g.2 (χ.comp e) (hχ.comp he)

/-- If `⁰G = G`, then `⁰G` and `G` have the same Lie algebra. -/
theorem zeroReductive_lieAlgebra_eq (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (h : R.zeroGroup = ⊤) : (R.zeroReductive hR).lieAlgebra = R.lieAlgebra := by
  refine LieSubalgebra.ext _ _ fun X => ?_
  rw [mem_lieAlgebra, mem_lieAlgebra]
  refine forall_congr' fun t => ⟨fun ⟨g, hg⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ?_⟩
  exact ⟨⟨g, h ▸ Subgroup.mem_top g⟩, hg⟩

end RealReductiveGroup

/-- A subgroup equal to `⊤` is isomorphic, as a topological group, to the whole group. -/
def topSubgroupEquiv {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) (h : H = ⊤) :
    G ≃ₜ* H where
  toFun x := ⟨x, h ▸ Subgroup.mem_top x⟩
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- The Lie algebra of `U(n - 1, 1)` is the real form `{X | X + σ X = 0}` of the involution
`σ = ClozelRealPlace.noncompactInvolution n`. -/
theorem mem_clozelNoncompactUnitary_lieAlgebra {n : ℕ} {X : 𝕄 n} :
    X ∈ (clozelNoncompactUnitary n).lieAlgebra ↔
      X + ClozelRealPlace.noncompactInvolution n X = 0 := by
  let σ := ClozelRealPlace.noncompactInvolution n
  let := moduleNormedRing (𝕄 n)
  let := moduleNormedAlgebra (𝕄 n)
  have := moduleNormedRing_completeSpace (𝕄 n)
  rw [RealReductiveGroup.mem_lieAlgebra]
  constructor
  · intro hX
    have hcurve (t : ℝ) :
        NormedSpace.exp (t • X) * NormedSpace.exp (t • σ X) = 1 := by
      obtain ⟨g, hg⟩ := hX t
      change ((g : (𝕄 n)ˣ) : 𝕄 n) = NormedSpace.exp (t • X) at hg
      have h := (σ.mem_unitary_iff (g : (𝕄 n)ˣ)).mp g.2
      rwa [hg, involution_apply_exp, σ.apply_smul] at h
    have hd (Y : 𝕄 n) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const Y (0 : ℝ)
    have hprod : HasDerivAt
        (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • σ X)) (X + σ X) 0 := by
      simpa only [Pi.mul_def, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] using
        (hd X).mul (hd (σ X))
    rw [funext hcurve] at hprod
    exact hprod.unique (hasDerivAt_const (0 : ℝ) (1 : 𝕄 n))
  · intro hX t
    have hσX : σ X = -X := eq_neg_of_add_eq_zero_right hX
    refine ⟨⟨LinearLieGroup.expUnit (𝕄 n) (t • X), ?_⟩, rfl⟩
    rw [σ.mem_unitary_iff]
    change NormedSpace.exp (t • X) * σ (NormedSpace.exp (t • X)) = 1
    rw [involution_apply_exp, σ.apply_smul, hσX, smul_neg,
      ← LinearLieGroup.exp_add_of_commute' ((Commute.refl (t • X)).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]

end Langlands.RealReductive
