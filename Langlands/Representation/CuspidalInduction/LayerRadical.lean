import Langlands.Representation.CuspidalInduction.ExactLayer

/-! The strict subgroup of the incident point realizes a lift of the
residual radical even for a non-split finite extension. -/
noncomputable section
namespace CuspidalInduction.Cover
open SectionAt
variable {G E Q T : Type*} [Group G] [Group E] [Group Q]
    [TopologicalSpace G] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G}
    (j : SectionAt q K) (x : T) {H : Subgroup G} (red : H →* Q)

def Incident (U : Subgroup Q) (Y : Subgroup G) : Prop :=
  (U.comap red).map H.subtype = Y

theorem Incident.sub {U : Subgroup Q} {Y : Subgroup G} (i : Incident red U Y) :
    Y ≤ H := by
  rw [← show _ = Y from i]
  rintro _ ⟨g,_,rfl⟩
  exact g.property

theorem Incident.mem {U : Subgroup Q} {Y : Subgroup G} (i : Incident red U Y) (g : H) :
    g.val ∈ Y ↔ red g ∈ U := by
  rw [← show _ = Y from i]
  exact ⟨fun ⟨a,ha,e⟩ => (show a = g from Subtype.ext e) ▸ (show red a ∈ U from ha),
    fun hg => ⟨g,hg,rfl⟩⟩

variable [hn : (strictInPreimage j x H).Normal]

abbrev residualLift (H : Subgroup G) [(strictInPreimage j x H).Normal] (y : T) :=
  (strictInPreimage j y H).map (QuotientGroup.mk' (strictInPreimage j x H))

theorem residual_isomorphism (onto : Function.Surjective red)
    (ker : red.ker = (K x).subgroupOf H)
    (d : ((H.comap q) ⧸ strictInPreimage j x H) →* Q)
    (eq : d.comp (QuotientGroup.mk' (strictInPreimage j x H)) = red.comp (down q H))
    {U : Subgroup Q} {y : T} (i : Incident red U (K y)) :
    (residualLift j x H y).map d = U ∧
    (residualLift j x H y) ⊓ d.ker = ⊥ := by
  let N := strictInPreimage j x H
  let m := QuotientGroup.mk' N
  have eqm (g : H.comap q) : d (m g) = red (down q H g) := DFunLike.congr_fun eq g
  constructor
  · apply le_antisymm
    · rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      obtain ⟨a,ha⟩ := show g.val ∈ (j.lift y).range from hg
      change d (m g) ∈ U
      rw [eqm,← i.mem red]
      change q g.val ∈ K y
      rw [← ha,j.proj]
      exact a.property
    intro a ha
    obtain ⟨g,rfl⟩ := onto a
    let b : K y := ⟨g.val,(i.mem red g).mpr ha⟩
    let e : H.comap q := ⟨j.lift y b, by
      rw [Subgroup.mem_comap,j.proj]
      exact g.property⟩
    refine ⟨m e,⟨e,show e.val ∈ (j.lift y).range from ⟨b,rfl⟩,rfl⟩,?_⟩
    rw [eqm]
    exact congrArg red (Subtype.ext (j.proj y b))
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨g,hg,rfl⟩,hk⟩
  have hz : down q H g ∈ red.ker := MonoidHom.mem_ker.mpr
    ((eqm g).symm.trans (MonoidHom.mem_ker.mp hk))
  rw [ker] at hz
  let a : K x := ⟨q g.val,hz⟩
  have gn : g ∈ N := by
    obtain ⟨b,hb⟩ := show g.val ∈ (j.lift y).range from hg
    refine show g.val ∈ (j.lift x).range from ⟨a,?_⟩
    exact (j.overlap b a (by change q g.val = b.val; rw [← hb,j.proj])).trans hb
  rw [← QuotientGroup.ker_mk' N] at gn
  exact MonoidHom.mem_ker.mp gn

end CuspidalInduction.Cover
