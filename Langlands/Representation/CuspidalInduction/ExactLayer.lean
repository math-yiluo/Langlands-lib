import Langlands.Representation.CuspidalInduction.SplitCoordinate

/-! The strict image cuts the full preimage down to a central extension.
No quotient or splitting of the central kernel is taken. -/
noncomputable section
namespace CuspidalInduction.Cover
open SectionAt
universe u v w t
variable {G : Type u} {E : Type v} [Group G] [Group E]
    {T : Type t} [TopologicalSpace G] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G} {Q : Type w} [Group Q]

def kernelIn (q : E →* G) (H : Subgroup G) : q.ker →* H.comap q :=
  Subgroup.inclusion (show q.ker ≤ H.comap q from fun g hg =>
    Subgroup.mem_comap.mpr ((MonoidHom.mem_ker.mp hg).symm ▸ H.one_mem))

def CentralExact {L : Type*} [Group L] (ι : q.ker →* L) (d : L →* Q) : Prop :=
  Function.Injective ι ∧ Function.Surjective d ∧ ι.range = d.ker ∧ ι.range ≤ Subgroup.center L

variable (ext : Extension q) (j : SectionAt q K) (x : T)
    (H : Subgroup G) (red : H →* Q)

abbrev strictInPreimage := (j.lift x).range.subgroupOf (H.comap q)

include ext in
theorem central_layer (onto : Function.Surjective red)
    (ker : red.ker = (K x).subgroupOf H)
    [hn : (strictInPreimage j x H).Normal] :
    ∃ d : ((H.comap q) ⧸ strictInPreimage j x H) →* Q,
      d.comp (QuotientGroup.mk' (strictInPreimage j x H)) = red.comp (down q H) ∧
      CentralExact ((QuotientGroup.mk' (strictInPreimage j x H)).comp (kernelIn q H)) d := by
  let N := strictInPreimage j x H
  let m := QuotientGroup.mk' N
  let a := red.comp (down q H)
  have sub : N ≤ a.ker := by
    intro g hg
    obtain ⟨u,hu⟩ := show g.val ∈ (j.lift x).range from hg
    change down q H g ∈ red.ker
    rw [ker]
    change q g.val ∈ K x
    rw [← hu,j.proj]
    exact u.property
  let d := QuotientGroup.lift N a sub
  have eq (g : H.comap q) : d (m g) = red (down q H g) := rfl
  refine ⟨d,rfl,?_,?_,?_,?_⟩
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro z hz
    have mem : kernelIn q H z ∈ N := by
      rw [← QuotientGroup.ker_mk' N]
      exact hz
    obtain ⟨u,hu⟩ := show z.val ∈ (j.lift x).range from mem
    have hu1 : u = 1 := Subtype.ext (by
      rw [← j.proj x u,hu]
      exact MonoidHom.mem_ker.mp z.property)
    exact Subtype.ext (by rw [← hu,hu1,map_one]; rfl)
  · intro b
    obtain ⟨g,rfl⟩ := onto b
    obtain ⟨u,hu⟩ := ext.onto g.val
    let e : H.comap q := ⟨u, Subgroup.mem_comap.mpr (hu.symm ▸ g.property)⟩
    exact ⟨m e,(eq e).trans (congrArg red (Subtype.ext hu))⟩
  · apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      apply MonoidHom.mem_ker.mpr
      change d (m (kernelIn q H z)) = 1
      rw [eq,show down q H (kernelIn q H z) = 1 from Subtype.ext (MonoidHom.mem_ker.mp z.property),
        map_one]
    · intro b hb
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N b
      have mem : down q H g ∈ red.ker := hb
      rw [ker] at mem
      let u : (K x).comap q := ⟨g.val,mem⟩
      let z := j.coordinate x u
      refine ⟨z,?_⟩
      have hz : (kernelIn q H z)⁻¹ * g ∈ N := by
        refine show ((kernelIn q H z)⁻¹ * g).val ∈ (j.lift x).range from ⟨down q (K x) u,?_⟩
        change _ = z.val⁻¹ * u.val
        exact (eq_inv_mul_iff_mul_eq.mpr (j.recover x u))
      rw [← QuotientGroup.ker_mk' N,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hz
      exact hz
  · rintro _ ⟨z,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro b
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N b
    change m g * m (kernelIn q H z) = m (kernelIn q H z) * m g
    rw [← map_mul,← map_mul]
    exact congrArg m (Subtype.ext (Subgroup.mem_center_iff.mp (ext.central z.property) g.val))

end CuspidalInduction.Cover
