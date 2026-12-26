import Langlands.Endoscopy.Tempered.ExteriorRestrictionStatement
import Langlands.Endoscopy.Tempered.ResidualWhittakerCount
import Langlands.Representation.Clifford.Twist

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker FiniteIndexRestriction
open scoped Classical

universe u v w i g r o

namespace ExteriorRestriction

section Subgroup
variable {G : Type g} [Group G] {H : Subgroup G} {V W : Type r}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {τ : Representation ℂ G W}

private theorem extend {ε : G} (cov : ∀ z : G, z * ε ∈ H ∨ z ∈ H) (he : ε ^ 2 = 1)
    (f : Representation.IntertwiningMap (π.comp H.subtype) (τ.comp H.subtype))
    (hf : ∀ v, f (π ε v) = τ ε (f v)) :
    ∀ z : G, f.toLinearMap ∘ₗ π z = τ z ∘ₗ f.toLinearMap := by
  have good (z : G) (hz : z ∈ H) (v : V) : f (π z v) = τ z (f v) :=
    LinearMap.congr_fun (f.isIntertwining' ⟨z,hz⟩) v
  intro z
  apply LinearMap.ext
  intro v
  change f (π z v) = τ z (f v)
  rcases cov z with hz | hz
  · have eq : z = z * ε * ε := by rw [mul_assoc, ← pow_two, he, mul_one]
    rw [eq, map_mul π, map_mul τ, Module.End.mul_apply, Module.End.mul_apply, good _ hz, hf]
  · exact good z hz v

private theorem irreducible [TopologicalSpace G] (hi : π.IsIrreducible)
    (S : Splitting.{g,r,r,0} (π.comp H.subtype))
    (hc : ∀ f : Representation.IntertwiningMap (π.comp H.subtype) (π.comp H.subtype),
      ∀ z : G, f.toLinearMap ∘ₗ π z = π z ∘ₗ f.toLinearMap) :
    Representation.IsIrreducible (π.comp H.subtype) := by
  obtain ⟨k⟩ : Nonempty S.I := by
    by_contra! h
    obtain ⟨v,hv⟩ := exists_ne_zero π hi
    exact hv (by simpa using (S.total v).symm)
  let p := (S.inc k).comp (S.proj k)
  let P : π.IntertwiningMap π := ⟨p.toLinearMap,hc p⟩
  have hn : P ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := exists_ne_zero _ (S.irr k)
    have hz : S.inc k (S.proj k (S.inc k v)) = 0 := DFunLike.congr_fun h (S.inc k v)
    rw [S.retract] at hz
    exact hv (by rw [← S.retract k v, hz, map_zero])
  have : π.IsIrreducible := hi
  have hs := ((Representation.IsIrreducible.bijective_or_eq_zero P).resolve_right hn).2
  apply Clifford.isIrreducible_of_equiv ((S.inc k).ofBijective
    ⟨Function.LeftInverse.injective (S.retract k), ?_⟩) (S.irr k)
  intro v
  obtain ⟨w, hw⟩ := hs v
  exact ⟨S.proj k w, hw⟩

end Subgroup

section Packet
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    {s : A (B.P x).I} {ε : (B.group x).X}

private theorem opposite (d : B.S.DetTwist (B.P x).group) (D : B.Action x d)
    (hs : s ∉ (B.P x).family.plus) (b : (B.packet x).Occ) :
    B.sign x (D.perm b) s = -B.sign x b s := by
  have hd : (B.P x).family.det s = 1 := by
    have dich : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    exact (dich _).resolve_left (fun h => hs (by simpa only [GoodFamily.plus, LinearMap.mem_ker] using h))
  unfold PacketTable.sign
  rw [D.weight, hd]
  simp [parityCharacter]

private theorem commutes (hp : B.Paired x) (nat : ResidualNatural B x s ε)
    (cov : ∀ z : (B.group x).X, z * ε ∈ residualGroup B x ∨ z ∈ residualGroup B x)
    (he : ε ^ 2 = 1) (b a : (B.packet x).Occ) (hs : B.sign x b s = B.sign x a s)
    (f : Representation.IntertwiningMap (residualRep B x b) (residualRep B x a)) :
    ∀ z, f.toLinearMap ∘ₗ packetRep B x b z = packetRep B x a z ∘ₗ f.toLinearMap := by
  apply extend cov he f
  intro v
  have h : f (B.sign x b s • packetRep B x b ε v) =
      B.sign x a s • packetRep B x a ε (f v) := LinearMap.congr_fun (nat b a f) v
  rw [map_smul, hs] at h
  have hn : B.sign x a s ≠ 0 := by
    rcases hp.2 a s with h | h <;> rw [h] <;> norm_num
  exact smul_right_injective _ hn h

end Packet
end ExteriorRestriction

open ExteriorRestriction

set_option maxHeartbeats 2400000 in
theorem exteriorRestriction : ExteriorRestrictionStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B x hp hf s ε hc hε
  have nat := residualNaturality B x (fun _ _ h => congrArg (B.packet x).pairing (hf h)) s ε hc
  rcases hc with ⟨-, h⟩ | ⟨-, -, ht, ⟨d, ⟨D⟩⟩, δ, e, hδ, he, he2, hx⟩
  · exact (hε h).elim
  split_ifs at hx with hs
  · exact (hε hx).elim
  subst ε
  let H := residualGroup B x
  have cov (z : (B.group x).X) : z * e ∈ H ∨ z ∈ H := by
    by_cases hz : z ∈ (B.group x).identity
    · exact .inr hz
    left
    have h : (δ (z * e) : ℂ) = 1 := by simp [hδ, he, hz]
    change z * e ∈ (B.group x).identity
    by_contra hn
    rw [hδ, ite_eq_right hn] at h
    norm_num at h
  have index : H.index = 2 := Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨e,he,cov⟩
  have : H.Normal := Subgroup.normal_of_index_eq_two index
  have : H.FiniteIndex := ⟨by rw [index]; decide⟩
  have rest (b : (B.packet x).Occ) : IsAdmissible (residualRep B x b) ∧
      Representation.IsIrreducible (residualRep B x b) := by
    have hi : (packetRep B x b).IsIrreducible := ((B.packet x).label b).val.exists_eq.choose_spec.choose
    obtain ⟨had,⟨S⟩⟩ := residualSplitting (B.group x).identity (packetRep B x b)
      ((B.packet x).label b).property hi
    exact ⟨had, irreducible hi S (commutes B x hp nat cov he2 b b rfl)⟩
  constructor
  · intro b
    have hsg := opposite B x d D hs b
    have hne : D.perm b ≠ b := by
      intro h
      rw [h] at hsg
      rcases hp.2 b s with h | h <;> rw [h] at hsg <;> norm_num at hsg
    refine ⟨(rest b).1, (rest b).2, D.perm b, hne, hsg, ?_⟩
    obtain ⟨E⟩ := ResidualCount.actualTwist B x δ hδ ht d D b
    have hk : H ≤ δ.ker := by
      intro z hz
      apply Units.ext
      exact (hδ z).trans (ite_eq_left hz)
    have r : Nonempty (Representation.Equiv (residualRep B x b) (residualRep B x (D.perm b))) := by
      change Nonempty (Representation.Equiv ((packetRep B x b).comp H.subtype) _)
      rw [← Clifford.twist_comp_subtype hk]
      exact ⟨.mk E.toLinearEquiv fun z => E.isIntertwining' z.val⟩
    have same (a c : (B.packet x).Occ)
        (F : Representation.Equiv (residualRep B x a) (residualRep B x c))
        (h : B.sign x a s = B.sign x c s) : a = c :=
      ResidualCount.distinct B x hf a c
        ⟨.mk F.toLinearEquiv (commutes B x hp nat cov he2 a c h F.toIntertwiningMap)⟩
    intro a
    constructor
    · rintro ⟨F⟩
      by_cases h : B.sign x a s = B.sign x b s
      · exact .inl (same a b F.symm h)
      apply Or.inr
      apply same a _ (F.symm.trans r.some)
      rw [hsg]
      rcases hp.2 a s with h₁ | h₁ <;> rcases hp.2 b s with h₂ | h₂ <;>
        rw [h₁, h₂] at h ⊢ <;> simp_all only [not_true_eq_false, neg_neg]
    · rintro (rfl | rfl)
      · exact ⟨.refl _⟩
      · exact r
  · intro N ψ h line b
    let F := ResidualCount.restrict h ψ (packetRep B x b)
    rcases line _ _ (rest b).1 (rest b).2 with hl | hl
    · exact .inl (F.injective.subsingleton)
    · exact .inr (F.finrank_eq.trans hl)

end Langlands.Endoscopy.Tempered
