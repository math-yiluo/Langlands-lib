import Langlands.Endoscopy.Tempered.FilteredDensityStatement
import Langlands.Endoscopy.Tempered.WeightFiltrationProof
import Langlands.Endoscopy.Tempered.RadicalDensityProof

/-! # The commutator trace form on filtration degree minus one -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix

variable {F ι : Type} [Field F] [Fintype ι] {W : ℤ → Submodule F (ι → F)}
  {L : Submodule F (Matrix ι ι F)}

/-- Weight shifts add under multiplication. -/
theorem weightMaps_mul {k l : ℤ} {u v : Matrix ι ι F}
    (hu : u ∈ weightMaps W k) (hv : v ∈ weightMaps W l) : u * v ∈ weightMaps W (k + l) := by
  intro a y hy
  rw [← mulVec_mulVec, add_comm k l, ← add_assoc]
  exact hu _ _ (hv _ _ hy)

/-- Higher filtration steps are smaller. -/
theorem weightMaps_anti {k l : ℤ} (hk : k ≤ l) : weightMaps W l ≤ weightMaps W k := by
  intro u hu a v hv
  have he : gradeAtLeast W (a + l) ≤ gradeAtLeast W (a + k) :=
    iSup_le fun j => le_iSup (fun z : {i : ℤ // a + k ≤ i} => W z.val)
      ⟨j.val, (add_le_add_right hk a).trans j.property⟩
  exact he (hu _ _ hv)

/-- Commutators add the two weight shifts in either order. -/
theorem weightMaps_comm {k l m : ℤ} {u v : Matrix ι ι F} (he : k + l = m)
    (hu : u ∈ weightMaps W k) (hv : v ∈ weightMaps W l) :
    u * v - v * u ∈ weightMaps W m := by
  apply Submodule.sub_mem
  · rw [← he]
    exact weightMaps_mul hu hv
  · rw [← he, add_comm k l]
    exact weightMaps_mul hv hu

namespace FilteredDensity
variable (U P V : Submodule F L)

private def pair : LinearMap.BilinForm F U :=
  LinearMap.mk₂ F (fun a b : U => (a.val.val * b.val.val).trace)
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

private def comm (z : V) : LinearMap.BilinForm F U :=
  LinearMap.mk₂ F (fun a b : U =>
    (a.val.val * (z.val.val * b.val.val - b.val.val * z.val.val)).trace)
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp only [Submodule.coe_add, mul_add, add_mul, add_sub_add_comm, trace_add])
    (by intros; simp only [Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, trace_smul, smul_eq_mul])

private theorem comm_refl (z : V) : (comm U V z).IsRefl := by
  have ha : (comm U V z).IsAlt := by
    intro a
    change (a.val.val * (z.val.val * a.val.val - a.val.val * z.val.val)).trace = 0
    rw [mul_sub, trace_sub, trace_mul_cycle', sub_self]
  exact LinearMap.BilinForm.IsAlt.isRefl (M₁ := U) (R₁ := F) (B₁ := comm U V z) ha

variable [DecidableEq ι]

private theorem conjugate_mul (g : (Matrix ι ι F)ˣ) (a b : Matrix ι ι F) :
    (g.val * a * (g⁻¹).val) * (g.val * b * (g⁻¹).val) = g.val * (a * b) * (g⁻¹).val := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]

private theorem conjugate_trace (g : (Matrix ι ι F)ˣ) (a : Matrix ι ι F) :
    (g.val * a * (g⁻¹).val).trace = a.trace := by
  rw [trace_mul_cycle, Units.inv_mul, one_mul]

set_option maxHeartbeats 800000 in
private theorem of_radicals [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (x : V) (hj : P ≤ U) (hi : V ≤ U)
    (hβ : ∀ a : U, a.val ∈ V ↔ ∀ b : U, (a.val.val * b.val.val).trace = 0)
    (hP : ∀ z : V, ∀ a : U, a.val ∈ P → ∀ b : U,
      (a.val.val * (z.val.val * b.val.val - b.val.val * z.val.val)).trace = 0)
    (hx : ∀ a : U, (∀ b : U,
      (a.val.val * (x.val.val * b.val.val - b.val.val * x.val.val)).trace = 0) → a.val ∈ P) :
    HasConjugationDensity U P V x := by
  let j := Submodule.inclusion hj
  let i := Submodule.inclusion hi
  have hr : (pair U).IsRefl := fun a b h => (trace_mul_comm b.val.val a.val.val).trans h
  have hk : (pair U).ker = LinearMap.range i := by
    ext a
    constructor
    · intro ha
      exact ⟨⟨a.val,(hβ a).mpr fun b => DFunLike.congr_fun (LinearMap.mem_ker.mp ha) b⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.ext fun b => (hβ _).mp v.property b)
  have hp : ∀ z, LinearMap.range j ≤ (comm U V z).ker := by
    rintro z _ ⟨p,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun b => hP z (j p) p.property b)
  have he : (comm U V x).ker = LinearMap.range j := by
    refine le_antisymm ?_ (hp x)
    intro a ha
    exact ⟨⟨a.val,hx a fun b => DFunLike.congr_fun (LinearMap.mem_ker.mp ha) b⟩,rfl⟩
  have hc : ∀ a b, Continuous fun z => comm U V z a b := by
    intro a b
    have hz : Continuous (fun z : V => z.val.val) := continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_const.mul ((hz.mul continuous_const).sub
      (continuous_const.mul hz))).matrix_trace
  obtain ⟨w,hw,hwx,hh⟩ := radicalDensity (F := F) (U := U) (P := P) (V := V)
    j i (Submodule.inclusion_injective hj)
    (Submodule.inclusion_injective hi) (pair U) (comm U V) x hr hk (comm_refl U V) hp he hc
  refine ⟨w,hw,hwx,?_⟩
  intro g A S T hA hS hT
  refine hh A S T ?_ ?_ ?_ ?_
  · intro p
    exact Subtype.ext (Subtype.ext ((hS p).trans (hA (j p)).symm))
  · intro v
    exact Subtype.ext (Subtype.ext ((hT v).trans (hA (i v)).symm))
  · intro a b
    change ((A a).val.val * (A b).val.val).trace = (a.val.val * b.val.val).trace
    rw [hA, hA, conjugate_mul, conjugate_trace]
  · intro z a b
    change ((A a).val.val * ((T z).val.val * (A b).val.val -
      (A b).val.val * (T z).val.val)).trace = _
    rw [hA, hA, hT, mul_sub, trace_sub, conjugate_mul, conjugate_mul, conjugate_mul,
      conjugate_mul, conjugate_trace, conjugate_trace, ← trace_sub, ← mul_sub]
    rfl

end FilteredDensity

set_option maxHeartbeats 800000 in
/-- Combine the trace annihilators and the two commutator lifts with the
relative determinant construction. -/
theorem filteredDensity : FilteredDensityStatement := by
  intro F ι _ _ _ _ _ _ _ L h hl hn W R ht x hp
  obtain ⟨hd,hy⟩ := weightFiltration h.val x.val.val L (hl _ h.property) hn ht hp
  constructor
  · intro z
    obtain ⟨u,hu,hk,he⟩ := hy 2 (by decide) z.val.val z.val.property z.property
    exact ⟨⟨⟨u,hu⟩,hk⟩,he⟩
  refine FilteredDensity.of_radicals (R (-1)) (R 0) (R 2) x
    (fun _ hu => weightMaps_anti (W := W) (show (-1 : ℤ) ≤ 0 by decide) hu)
    (fun _ hu => weightMaps_anti (W := W) (show (-1 : ℤ) ≤ 2 by decide) hu) ?_ ?_ ?_
  · intro a
    constructor
    · intro ha b
      exact (hd 2 _ a.val.property).mp ha _ b.val.property b.property
    · intro ha
      exact (hd 2 _ a.val.property).mpr fun b hb hbk => ha ⟨⟨b,hb⟩,hbk⟩
  · intro z a ha b
    have hm := weightMaps_comm (W := W) (u := z.val.val) (v := b.val.val)
      (show (2 : ℤ) + -1 = 1 - 0 by decide) z.property b.property
    exact (hd 0 a.val.val a.val.property).mp ha _
      (hl z.val.val z.val.property b.val.val b.val.property) hm
  · intro a ha
    apply (hd 0 _ a.val.property).mpr
    intro y hyl hyk
    obtain ⟨b,hb,hbk,he⟩ := hy 1 (by decide) y hyl hyk
    rw [← he]
    exact ha ⟨⟨b,hb⟩,hbk⟩

end Langlands.Endoscopy.Tempered
