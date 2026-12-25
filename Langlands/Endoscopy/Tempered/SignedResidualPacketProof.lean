import Langlands.Endoscopy.Tempered.SignedResidualPacketStatement
import Langlands.Endoscopy.Tempered.ResidualGenericOrbitsProof
import Langlands.Endoscopy.Tempered.OuterGenericFiberProof
import Langlands.Endoscopy.Classification.LocalAubertTransfer

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a j t q

private theorem hasOnSummand {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (S : Splitting.{g,r,r,t} π) {U : Subgroup G} {χ : U →* ℂˣ}
    (ℓ : functionals U χ π) (hn : ℓ.val ≠ 0) :
    ∃ k, HasFunctional (N := U) (θ := χ) (S.rep k) := by
  by_contra h
  apply hn
  ext v
  rw [← S.total v, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (functionalsComap (S.inc k) ℓ).val = 0 :=
    Classical.byContradiction fun hne => h ⟨k, _, hne⟩
  exact LinearMap.congr_fun hk (S.proj k v)

private theorem onRestriction {G : Type g} [Group G] {H N : Subgroup G}
    {ψ : N →* ℂˣ} (e : G) (hN : N ≤ H) (he : Outer.Preserves e N ψ) :
    ∀ u : N.subgroupOf H, ∃ u' : N.subgroupOf H,
      (ψ.comp (Subgroup.subgroupOfEquivOfLe hN).toMonoidHom) u' =
      (ψ.comp (Subgroup.subgroupOfEquivOfLe hN).toMonoidHom) u ∧
      e * (u.val : G) = (u'.val : G) * e := by
  intro u
  let a := Subgroup.subgroupOfEquivOfLe hN
  obtain ⟨v, hv, hψ⟩ := he (a u)
  exact ⟨a.symm v, hψ, hv⟩

set_option maxHeartbeats 2500000 in
/-- Apply the lower-degree packet identity only in the outer case.
On the identity component the connected labels suffice. -/
theorem signedResidualPacket : SignedResidualPacketStatement.{u,v,w,i,g,r,o,a,j,t,q} := by
  intro W _ _ K B D x p hx ht y hp hmf ecr s ε hc N ψ hN sel houter
  have hdim := hx.2.mp ht
  rw [p.blocks] at hdim
  have hy : y.G.Tempered y.ψ := hp.1.2.mpr fun b hb =>
    hdim b (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))
  have ha := PacketTable.sArthur_eq_zero hp.1 hy
  refine ⟨p.smaller, hy, ha, fun k => ⟨p.gl_smaller k, ?_⟩, ?_⟩
  · exact hdim _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)))))
  let H := residualGroup B y
  let U := N.subgroupOf H
  let d := Subgroup.subgroupOfEquivOfLe hN
  let χ := ψ.comp d.toMonoidHom
  obtain ⟨hcoset, S, J, V, _, _, ρ, tag, label, htag, he, hl, P, pick, hm, hg⟩ := sel
  have hrep (z : (B.group y).X) : ∃ (e : (B.group y).X) (h : H), z = e * h ∧
      ∀ u : U, ∃ u' : U, χ u' = χ u ∧ e * (u.val : (B.group y).X) =
        (u'.val : (B.group y).X) * e := by
    obtain ⟨e, h, hz, hpres⟩ := hcoset z
    exact ⟨e, h, hz, onRestriction e hN hpres⟩
  obtain ⟨_, hone, hplus, hstrong⟩ := residualGenericOrbits B y hp hmf s ε hc U χ hrep
    S ρ tag label htag he hl pick hm hg
  have hsign (k) (hk : Nontrivial (functionals N ψ (packetRep B y k))) (z : ConnectedElements B y) :
      B.sign y k z.val = 1 := by
    obtain ⟨ℓ, hn⟩ := exists_ne (0 : functionals N ψ (packetRep B y k))
    let ω : functionals U χ (residualRep B y k) := ⟨ℓ.val, fun n v => ℓ.property (d n) v⟩
    obtain ⟨l, h⟩ := hasOnSummand (S k) ω (fun hz => hn (Subtype.ext hz))
    obtain ⟨e⟩ := he k l
    obtain ⟨f, hf⟩ := (hasFunctional_iff_of_equiv e).mp h
    rw [← hl k l z]
    exact hone _ (nontrivial_of_ne f 0 (fun hz => hf (congrArg Subtype.val hz))) z
  refine ⟨hsign, ?_⟩
  by_cases hε : ε = 1
  · refine ⟨fun hs => Or.inl ⟨hε, hs.elim (hplus hε) id,
      fun k hk z hz => hsign k hk ⟨z, fun _ => hz⟩⟩, ?_⟩
    intro k ℓ
    by_cases hn : ℓ = 0
    · rw [hn]
      exact LinearMap.zero_comp _
    have h1 := hsign k (nontrivial_of_ne ℓ 0 hn) ⟨s, hplus hε⟩
    change B.sign y k s = 1 at h1
    rw [h1, one_smul, hε, map_one]
    rfl
  obtain ⟨hdeg, hinj, hd⟩ := houter hε
  rcases hc with ⟨_, h⟩ | ⟨ho, _, _, _, _, e, _, he', h2, hr⟩
  · exact absurd h hε
  have hs : s ∉ (B.P y).family.plus := fun h => hε (by rw [hr, ite_eq_left h])
  rw [ite_eq_right hs] at hr
  rw [← hr] at he' h2
  obtain ⟨_, htwo, hfix⟩ := outerGenericFiber B D x.G p.levi ecr y rfl hdeg hy ho hp ha
    hinj s ε hs he' h2 N ψ U χ d.symm.toMonoidHom d.symm.surjective
    (fun _ => rfl) (fun _ => rfl) hd S ρ tag label he hl (hstrong hε).2
  exact ⟨fun _ => Or.inr ⟨ho, hp, hs, he', h2, hd, htwo⟩, hfix⟩

end Langlands.Endoscopy.Tempered
