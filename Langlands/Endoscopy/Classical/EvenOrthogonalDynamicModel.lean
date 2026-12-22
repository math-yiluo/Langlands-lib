import Langlands.Endoscopy.Classical.EvenOrthogonalScalarAction
import Langlands.Endoscopy.Tempered.EvenLeviTopologyProof
import Langlands.Endoscopy.CoTempered.DynamicModel

/-! # Continuous product coordinates and dynamic models for single-space even orthogonal flags -/

noncomputable section
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped Matrix Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open Comparison Cuts CoTempered Tempered Tempered.EvenLeviTopology GroupScheme
open scoped PadicPoints
universe u
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {m r : ℕ} {d : K.Carrierˣ}
local notation "𝕂" => K.Carrier

private theorem scalar_columns {s : StandardFlag m d} (g a : (standardParabolic K s).M)
    (v w : Index m → Space m 𝕂)
    (hv : ∀ i j, (1 : (standardParabolic K s).M).val.val.val (coord m i) (coord m j) = v j i)
    (hw : ∀ i j, a.val.val.val (coord m i) (coord m j) = w j i)
    (h : ∀ j, Matrix.toLin' g.val.val.val (transport m 𝕂 (v j)) = transport m 𝕂 (w j)) : g = a := by
  have hv' (j) : transport m 𝕂 (v j) = Pi.single (coord m j) 1 := by
    funext x
    obtain ⟨i, rfl⟩ := (coordEquiv m).surjective x
    rw [coordEquiv_apply, transport_apply, ← hv]
    change (1 : Matrix (Coord m) (Coord m) 𝕂) _ _ = _
    rw [Matrix.one_apply, Pi.single_apply]
  refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun x y => ?_)))
  obtain ⟨i, rfl⟩ := (coordEquiv m).surjective x
  obtain ⟨j, rfl⟩ := (coordEquiv m).surjective y
  have hj := congrFun (h j) (coord m i)
  rw [hv', Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    transport_apply, ← hw] at hj
  exact hj

section Common
variable (d) (i : Fin m)
local notation "C" => single i
local notation "s₀" => commonFlag d i
local notation "P" => standardParabolic K s₀

def commonChart : ((C).Blocks 𝕂 × points (m - (C).last) d) ≃ₜ* (P).M :=
  (exists_blockChart K m d s₀ (Or.inl rfl)).choose

/-- The block product attached to a single common subspace. -/
def commonLevi : ClassicalLevi 𝕂 (P).P where
  M := (P).M
  U := (P).N
  decomp := (P).split
  closed := (P).closed
  k := (C).width (only i)
  pos := by rw [width_single]; exact Nat.succ_pos _
  H := points (m - (C).last) d
  equiv := (commonChart K d i).symm.trans (singleEquiv i 𝕂 _)

theorem commonLevi_rank : (commonLevi K d i).k = i.val + 1 := width_single i

theorem commonLevi_scalar (g : (commonLevi K d i).M) (t : 𝕂ˣ)
    (hg : ScalarAction.HasWeights s₀ g.val.val t) :
    (commonLevi K d i).equiv g = (GeneralLinear.scalar t, 1) := by
  let e := commonChart K d i
  let a : (C).Blocks 𝕂 := fun _ => GeneralLinear.scalar t
  have he : IsEvenBlockChart K s₀ e := (exists_blockChart K m d s₀ (Or.inl rfl)).choose_spec
  have hentry (b : (C).Blocks 𝕂) (x y : Index m) :
      (e (b, 1)).val.val.val (coord m x) (coord m y) =
        (C).blockAction b (1 : full (m - (C).last) d) (Pi.single y 1) x := by
    have h := he b 1 x y
    rw [map_one] at h
    exact h
  have h₁ := hentry 1
  have ho : e (1, 1) = 1 := map_one e
  simp only [ho] at h₁
  have h : g = e (a, 1) := scalar_columns K (s := s₀) g (e (a, 1)) _ _ h₁ (hentry a)
    (fun j => ScalarAction.common _ _ hg (Pi.single j 1))
  change singleEquiv i 𝕂 _ (e.symm g) = _
  rw [h, e.symm_apply_apply]
  rfl
end Common

section Terminal

/-- The unique block of the completed empty chain. -/
def lastBlock (m : ℕ) : (emptyCuts m).finish.ends := ⟨m + 1, Finset.mem_insert_self _ _⟩

theorem lastBlock_eq (j : (emptyCuts m).finish.ends) : lastBlock m = j :=
  Subtype.ext (Finset.mem_singleton.mp j.2).symm

theorem lastBlock_width (m : ℕ) : (emptyCuts m).finish.width (lastBlock m) = m+1 := by
  simp [width, lastBlock, start, finish, emptyCuts, Finset.filter_singleton]

variable (m)
local notation "C" => Cuts.finish (emptyCuts m)

def terminalEquiv : (C).Blocks 𝕂 ≃ₜ*
    (GeneralLinear ((C).width (lastBlock m)) 𝕂 × PUnit.{u+1}) where
  toFun x := (x (lastBlock m), 1)
  invFun x := fun j => (lastBlock_eq j) ▸ x.1
  left_inv x := by
    funext j
    cases lastBlock_eq j
    rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply _).prodMk continuous_const
  continuous_invFun := by
    refine continuous_pi fun j => ?_
    cases lastBlock_eq j
    exact continuous_fst

variable (z : {w : K.Carrier // w ^ 2 = d.val})
local notation "s₀" => terminalFlag (d := d) m z
local notation "P" => standardParabolic K s₀

def terminalChart : (C).Blocks 𝕂 ≃ₜ* (standardParabolic K (terminalFlag m z)).M :=
  (exists_wingChart K m d (emptyCuts m) z).choose

/-- The maximal-isotropic Levi, with trivial residual group. -/
def terminalLevi : ClassicalLevi 𝕂 (P).P where
  M := (P).M
  U := (P).N
  decomp := (P).split
  closed := (P).closed
  k := (C).width (lastBlock m)
  pos := by rw [lastBlock_width]; exact Nat.succ_pos _
  H := PUnit.{u+1}
  equiv := (terminalChart K (d := d) m z).symm.trans (terminalEquiv K m)

theorem terminalLevi_rank : (terminalLevi K m z).k = m + 1 := lastBlock_width m

theorem terminalLevi_scalar (g : (terminalLevi K m z).M) (t : 𝕂ˣ)
    (hg : ScalarAction.HasWeights s₀ g.val.val t) :
    (terminalLevi K m z).equiv g = (GeneralLinear.scalar t, 1) := by
  let e := terminalChart K m z
  let a : (C).Blocks 𝕂 := fun _ => GeneralLinear.scalar t
  have he : IsEvenWingChart K (d := d) (emptyCuts m) z e :=
    (exists_wingChart K m d (emptyCuts m) z).choose_spec
  have h₁ (x y : Index m) :
      (1 : (P).M).val.val.val (coord m x) (coord m y) =
        (emptyCuts m).wingAction z 1 (Pi.single y 1) x := by
    rw [← map_one e]
    exact he 1 x y
  have h : g = e a := scalar_columns K (s := s₀) g (e a) _ _ h₁ (he a)
    (fun j => ScalarAction.terminal _ _ hg (Pi.single j 1))
  change terminalEquiv K m (e.symm g) = _
  rw [h, e.symm_apply_apply]
  rfl
end Terminal

variable (b : Frame m d r) (h : splitRank (scheme m d) ≤ r)

def Frame.realization : RationalRealization 𝕂 (points m d) := ⟨b.chart h, equiv m d⟩

def commonModel (i : Fin m) : (commonLevi K d i).DynamicModel (b.realization K h) where
  χ := flagHom (commonFlag d i)
  pointP y := (flag_membership K (commonFlag d i) y).1
  pointM y := (flag_membership K (commonFlag d i) y).2.1
  pointU y := (flag_membership K (commonFlag d i) y).2.2
  scalar g t hg := by
    rw [commonLevi_scalar K d i g t (by unfold ScalarAction.HasWeights; rw [hg]; exact flag_eval K _ t)]
    rfl

def terminalModel (z : {z : 𝕂 // z ^ 2 = d.val}) :
    (terminalLevi K m z).DynamicModel (b.realization K h) where
  χ := flagHom (terminalFlag m z)
  pointP y := (flag_membership K (terminalFlag m z) y).1
  pointM y := (flag_membership K (terminalFlag m z) y).2.1
  pointU y := (flag_membership K (terminalFlag m z) y).2.2
  scalar g t hg := by
    rw [terminalLevi_scalar K m z g t (by unfold ScalarAction.HasWeights; rw [hg]; exact flag_eval K _ t)]
    rfl

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
