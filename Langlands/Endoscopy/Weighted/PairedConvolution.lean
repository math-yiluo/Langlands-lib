import Langlands.Endoscopy.Weighted.InducedConvolution
import Langlands.Endoscopy.Weighted.PairedInducedBlocks
import Langlands.Endoscopy.Weighted.TransverseDirections

/-! # Products of paired tables of ordinary values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction

universe v w z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem SplitsOn.bottom {Place : Type*} {ι : Type*} [PartialOrder ι] [OrderBot ι] [Fintype ι]
    {P : PlacePartition Place} {k : ι → ι → ι → ℝ} {J : Set Place → ι → ℂ}
    (h : SplitsOn P k J) (ht : IsTriangularSplitting k) :
    J P.whole ⊥ = J P.keep ⊥ * J P.remove ⊥ := by
  have hz {A B : ι} (hn : k ⊥ A B ≠ 0) : A = ⊥ ∧ B = ⊥ :=
    (ht.2 _ _ _ hn).resolve_left (not_lt_of_ge bot_le)
  rw [h, Fintype.sum_eq_single ⊥]
  · rw [Fintype.sum_eq_single ⊥]
    · rw [ht.1, Complex.ofReal_one, one_mul]
    intro i hi
    rw [show k ⊥ ⊥ i = 0 from by_contra fun hn => hi (hz hn).2, Complex.ofReal_zero,
      zero_mul, zero_mul]
  intro i hi
  exact Finset.sum_eq_zero fun j _ => by
    rw [show k ⊥ i j = 0 from by_contra fun hn => hi (hz hn).1, Complex.ofReal_zero,
      zero_mul, zero_mul]

namespace PairedCut
variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}

/-- Ordinary values on the two systems of induced root subsystems. -/
structure Table (M : LeviPair ρ) where
  left : Node M.first → ℂ
  right : Node M.second → ℂ

namespace Table
variable (X Y : Table M) (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)
  {Place : Type z} (P : PlacePartition Place)

local notation "I" => interval M hd
local notation "T" => splitting M hd he

def Matches : Prop := ∀ L,
  (rootTower ρ.first M.first).stable X.left ((I).cuts₁.face L).roots =
    (pairedScalar M ((I).pair L) : ℂ) *
      (rootTower ρ.second M.second).stable X.right ((I).cuts₂.face L).roots

/-- The bottom stable value on the first side, where there is no subtraction. -/
def mass : ℂ := X.left ((I).cuts₁.face ⊥).roots

/-- Convolve on the native Levi intervals using the two transported frames. -/
def product (e : V ≃ₗ[ℝ] RealCocharacters A) : Table M where
  left := hd.cut.convolution (trivial M.levi₁) e X.left Y.left
  right := (cut₂ M hd.cut).convolution (trivial M.levi₂) (e.trans (realPush ψ)) X.right Y.right

local notation "J" => P.assemble X.left Y.left (Table.left (X.product Y hd e))
local notation "K" => P.assemble X.right Y.right (Table.right (X.product Y hd e))

theorem ordinary_left : ((I).centers₁ (T).first (T).complements).rows.Ordinary P (J) :=
  hd.cut.convolution_ordinary he (hd.cut.centers hd (hd.chamber M.levi₁) he) P X.left Y.left

theorem ordinary_right : ((I).centers₂ (T).second LinearIsometry.id
    (T).identity (T).complements).rows.Ordinary P (K) := by
  intro L R hr
  have he' := (invariantFrame_realPush_iff ρ e).mp he
  have hd' := hd.paired M
  have h := (cut₂ M hd.cut).convolution_ordinary he'
    ((cut₂ M hd.cut).centers hd' (hd'.chamber M.levi₂) he') P X.right Y.right
  refine (h (iso M hd.cut L) R hr).trans (Eq.symm ?_)
  refine Fintype.sum_equiv (iso M hd.cut).toEquiv _ _ fun U => ?_
  refine Fintype.sum_equiv (iso M hd.cut).toEquiv _ _ fun W => ?_
  change ((hd.cut.spaces e).d L U W : ℂ) * _ * _ = _
  rw [d_iso M hd e]
  rfl

private def two : PlacePartition Bool :=
  ⟨{false}, {true}, by simp, Set.singleton_nonempty _, Set.singleton_nonempty _⟩

include he in
theorem matches_product (hx : X.Matches hd) (hy : Y.Matches hd) : (X.product Y hd e).Matches hd := by
  have h := (I).matches_union _ _ (T).first (T).second LinearIsometry.id (T).identity
    (T).complements two (X.ordinary_left Y hd he two) (X.ordinary_right Y hd he two)
  simp only [PairedInterval.Matches, RootInduction.Cuts.stable, PlacePartition.assemble_keep,
    PlacePartition.assemble_remove, PlacePartition.assemble_whole] at h
  exact h hx hy

include he in
theorem mass_product : (X.product Y hd e).mass hd = X.mass hd * Y.mass hd := by
  have h := ((I).cuts₁.stable_splits _ two _ (X.ordinary_left Y hd he two)).bottom
    ((T).spaces.e_triangular (I).cuts₁.antitone)
  simp only [RootInduction.Cuts.stable_base, PlacePartition.assemble_keep,
    PlacePartition.assemble_remove, PlacePartition.assemble_whole] at h
  exact h

/-- A comparison for the whole product and a removable factor determines
all the retained stable values, in particular that of the full group. -/
theorem peels (hw : (X.product Y hd e).Matches hd) (hy : Y.Matches hd) (hn : Y.mass hd ≠ 0) :
    (T).Peels.{0} (fun i => X.left i.val) (fun i => X.right i.val) := by
  refine ⟨Bool, two, _, _, X.ordinary_left Y hd he two, X.ordinary_right Y hd he two,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PairedInterval.Matches, Matches, RootInduction.Cuts.stable,
      PlacePartition.assemble_whole] using hw
  · simpa only [PairedInterval.Matches, Matches, RootInduction.Cuts.stable,
      PlacePartition.assemble_remove] using hy
  · rwa [RootInduction.Cuts.stable_base, PlacePartition.assemble_remove]
  · intro i
    rw [PlacePartition.assemble_keep]
  · intro i
    rw [PlacePartition.assemble_keep]

end Table
end PairedCut
end Langlands.Endoscopy.Weighted
