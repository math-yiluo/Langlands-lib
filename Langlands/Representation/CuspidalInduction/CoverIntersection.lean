import Langlands.Representation.CuspidalInduction.CoverAgreement
import Langlands.Representation.CuspidalInduction.WildOrder
import Langlands.Representation.OrbitSpan

/-! On some pair of subgroups where two splittings occur, a translate
of one fixed vector has nonzero average for the other. Genuineness
then forces agreement on the entire intersection. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Cohomology
variable {G E T V : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    [AddCommGroup V] [Module κ V] {q : E →* G}
    {χ : q.ker →* κˣ} {π : Representation κ E V} {K : T → Subgroup G}

omit [TopologicalSpace G] [TopologicalSpace E] in
theorem scalar_test (gen : Genuine χ π) (T : Module.End κ V)
    {v : V} (nv : T v ≠ 0) {a b : E} (eq : q a = q b)
    (fix : π a v = v) (invar : ∀ w, T (π b w) = T w) : a = b := by
  let z : q.ker := ⟨a*b⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]⟩
  have e : a = z.val * b := (inv_mul_cancel_right a b).symm
  have hv : (χ z : κ) • T v = T v := by
    rw [e,map_mul,Module.End.mul_apply,gen.2] at fix
    simpa only [map_smul,invar] using congrArg T fix
  have ez : z = 1 := by
    apply gen.1
    rw [map_one]
    apply Units.ext
    apply smul_left_injective κ nv
    exact hv.trans (one_smul κ _).symm
  rw [e,ez,Subgroup.coe_one,one_mul]

omit [TopologicalSpace E] in
theorem translate_test (irr : π.IsIrreducible) {v : V} (nv : v ≠ 0)
    (P : Module.End κ V) {w : V} (nw : w ≠ 0) (hw : P w = w) :
    ∃ e : E, P (π e v) ≠ 0 := by
  by_contra! kill
  have le : Submodule.span κ (Set.range fun e : E => π e v) ≤ P.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact kill e
  rw [span_range_orbit_eq_top irr nv] at le
  exact nw (hw.symm.trans (LinearMap.mem_ker.mp (le (show w ∈ (⊤ : Submodule κ V) from trivial))))

theorem common_pair [IsTopologicalGroup E] [MulAction G T] [IsTopologicalGroup G] [T2Space G]
    {p : ℕ} (pro : ∀ x, IsProPSubgroup p (K x)) (hp : (p : κ) ≠ 0)
    (smooth : IsSmooth π) (irr : π.IsIrreducible) (gen : Genuine χ π)
    (conj : ∀ g : G, ∀ x, MovesGroup g (K x) (K (g • x)))
    {j k : SectionAt q K} (hj : Appears j π) (hk : Appears k π) :
    ∃ x y, Common j k x y := by
  obtain ⟨x,v,nv,hv⟩ := hj
  obtain ⟨y,w,nw,hw⟩ := hk
  let _ := (pro y).compactSpace
  have cp : IsCompact ((k.lift y).range : Set E) := isCompact_range (k.cont y)
  have hu := section_proOrder (pro y) hp (k.lift y) (k.cont y)
  let B := normalizedAverage π smooth (k.lift y).range cp hu
  have fix : B w = w := by
    apply normalizedAverage_id
    rintro _ ⟨a,rfl⟩
    exact hw a
  obtain ⟨e,ne⟩ := translate_test irr nv _ nw fix
  refine ⟨q e • x,y,?_⟩
  intro a b eq
  apply scalar_test gen _ ne (by rw [j.proj,k.proj,eq]) _ (normalizedAverage_apply π smooth _ cp hu ⟨b,rfl⟩)
  let c := (q e)⁻¹ * a.val * q e
  have h : q e * c * (q e)⁻¹ = a.val := by simp [c,mul_assoc]
  let d : K x := ⟨c,(conj (q e) x c).mpr (by rw [h]; exact a.property)⟩
  rw [j.equiv e x _ d a h.symm,← Module.End.mul_apply,← map_mul,
    inv_mul_cancel_right,map_mul,Module.End.mul_apply,hv]

end CuspidalInduction.Cover
