import Langlands.Representation.CuspidalInduction.CoverAgreement

/-! On contracted elements equivariance and a finite, discrete kernel already
force all continuous local splittings to agree. No assumption on the kernel order. -/
noncomputable section
namespace CuspidalInduction.Cover
open Filter Topology
variable {G E T S : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E]
    {q : E →* G} {K : T → Subgroup G} {L : S → Subgroup G}

def Small (a : G) : Prop := ∀ U ∈ 𝓝 (1 : G), ∃ g : G, g * a * g⁻¹ ∈ U

theorem small_agree (ext : Extension q) (j : SectionAt q K)
    (k : SectionAt q L) {x : T} {y : S} (ox : IsOpen (K x : Set G))
    (oy : IsOpen (L y : Set G)) (a : K x) (b : L y) (eq : a.val = b.val) (ha : Small a.val) :
    j.lift x a = k.lift y b := by
  let _ : Finite q.ker := ext.finite
  let H := K x ⊓ L y
  let A : H →* K x := Subgroup.inclusion inf_le_left
  let B : H →* L y := Subgroup.inclusion inf_le_right
  let d : H → q.ker := fun u => ⟨j.lift x (A u) * (k.lift y (B u))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, j.proj, k.proj]
    exact mul_inv_cancel _⟩
  have hd : Continuous d := by
    have l : Continuous A := continuous_subtype_val.subtype_mk _
    have r : Continuous B := continuous_subtype_val.subtype_mk _
    exact (((j.cont x).comp l).mul ((k.cont y).comp r).inv).subtype_mk _
  have ho : IsOpen (H : Set G) := ox.inter oy
  let W := d ⁻¹' ({1} : Set q.ker)
  have wo : IsOpen W := (isOpen_discrete _).preimage hd
  have one : (1 : G) ∈ Subtype.val '' W := by
    refine ⟨1,?_,rfl⟩
    change d 1 = 1
    apply Subtype.ext
    change j.lift x (A 1) * (k.lift y (B 1))⁻¹ = 1
    simp
  obtain ⟨g,u,hu,he⟩ := ha _ ((ho.isOpenMap_subtype_val W wo).mem_nhds one)
  obtain ⟨e,rfl⟩ := ext.onto g
  have test : j.lift x (A u) * (k.lift y (B u))⁻¹ = 1 :=
    congrArg Subtype.val (show d u = 1 from hu)
  have h := mul_inv_eq_one.mp test
  rw [j.equiv e x x a _ he,k.equiv e y y b _ (by rw [← eq]; exact he)] at h
  exact (MulAut.conj e).injective h

end CuspidalInduction.Cover
