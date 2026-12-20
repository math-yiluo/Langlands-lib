import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Twist.SubquotientProof

/-! # Naturality of the paired residual action on restriction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet HarmonicAnalysis
open scoped Classical

universe u v w i g r o

section Restriction

variable {G V U : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V} {τ : Representation ℂ G U}

private theorem paired_full (hρ : ρ.IsIrreducible) (hτ : τ.IsIrreducible)
    {c d : ℂ} (h : ρ.Equiv τ → c = d) (ε : G) (p : ρ.IntertwiningMap τ) :
    p.toLinearMap ∘ₗ (c • ρ ε) = (d • τ ε) ∘ₗ p.toLinearMap := by
  rcases Representation.IsIrreducible.bijective_or_eq_zero p with hb | hp
  · rw [h (p.ofBijective hb), LinearMap.comp_smul, LinearMap.smul_comp, p.isIntertwining']
  · subst p
    simp

private theorem act_twice (ρ : Representation ℂ G V) {e : G} (he : e ^ 2 = 1) (v : V) :
    ρ e (ρ e v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, ← sq, he, map_one, Module.End.one_apply]

/-- The two unnormalized projections of a connected intertwiner add to twice
that map. The negative projection takes values in the determinant twist. -/
private theorem split_map (H : Subgroup G) (χ : G →* ℂˣ) (e : G)
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ H then 1 else -1) (he : e ∉ H) (he2 : e ^ 2 = 1)
    (f : V →ₗ[ℂ] U) (hf : ∀ z ∈ H, ∀ v, f (ρ z v) = τ z (f v)) :
    ∃ (p : ρ.IntertwiningMap τ) (q : ρ.IntertwiningMap (twist χ τ)),
      p.toLinearMap + q.toLinearMap = f + f := by
  let j := τ e ∘ₗ f ∘ₗ ρ e
  have mem (z : G) (hz : (χ z : ℂ) = 1) : z ∈ H := by
    by_contra hn
    rw [hχ, ite_eq_right hn] at hz
    norm_num at hz
  have move (z : G) (v : V) :
      (f + j) (ρ z v) = τ z ((f + j) v) ∧
      (f - j) (ρ z v) = (χ z : ℂ) • τ z ((f - j) v) := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, hχ z]
    by_cases hz : z ∈ H
    · have hmem : e * z * e ∈ H := mem _ (by
        simp only [map_mul, Units.val_mul, hχ e, hχ z, ite_eq_right he, ite_eq_left hz]
        norm_num)
      have hj : j (ρ z v) = τ z (j v) := by
        have hh := hf _ hmem (ρ e v)
        simp only [map_mul, Module.End.mul_apply, act_twice ρ he2] at hh
        change τ e (f (ρ e (ρ z v))) = τ z (τ e (f (ρ e v)))
        rw [hh, act_twice τ he2]
      rw [ite_eq_left hz, one_smul, hf z hz, hj]
      exact ⟨rfl, rfl⟩
    · have h₁ : e * z ∈ H := mem _ (by simp [hχ, he, hz])
      have h₂ : z * e ∈ H := mem _ (by simp [hχ, he, hz])
      have hj : j (ρ z v) = τ z (f v) := by
        have hh := hf _ h₁ v
        simp only [map_mul, Module.End.mul_apply] at hh
        change τ e (f (ρ e (ρ z v))) = τ z (f v)
        rw [hh, act_twice τ he2]
      have hfj : f (ρ z v) = τ z (j v) := by
        have hh := hf _ h₂ (ρ e v)
        simp only [map_mul, Module.End.mul_apply, act_twice ρ he2] at hh
        exact hh
      rw [ite_eq_right hz, neg_one_smul, hfj, hj, neg_sub]
      exact ⟨add_comm _ _, rfl⟩
  refine ⟨⟨f + j, fun z => LinearMap.ext fun v => (move z v).1⟩,
    ⟨f - j, fun z => LinearMap.ext fun v => (move z v).2⟩, ?_⟩
  change (f + j) + (f - j) = f + f
  abel

private theorem paired_restriction (hρ : ρ.IsIrreducible) (hτ : τ.IsIrreducible)
    (H : Subgroup G) (χ : G →* ℂˣ) (e : G)
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ H then 1 else -1) (he : e ∉ H) (he2 : e ^ 2 = 1)
    {c d : ℂ} (ε : G) (hpos : ρ.Equiv τ → c = d)
    (hneg : ρ.Equiv (twist χ τ) → c = (χ ε : ℂ) * d)
    (f : V →ₗ[ℂ] U) (hf : ∀ z ∈ H, ∀ v, f (ρ z v) = τ z (f v)) :
    f ∘ₗ (c • ρ ε) = (d • τ ε) ∘ₗ f := by
  obtain ⟨p, q, hsum⟩ := split_map H χ e hχ he he2 f hf
  have hp := paired_full hρ hτ hpos ε p
  have hq := paired_full hρ ((isIrreducible_twist_iff χ τ).mpr hτ) hneg ε q
  have cancel : ((χ ε : ℂ) * d) • twist χ τ ε = d • τ ε := by
    change ((χ ε : ℂ) * d) • ((χ ε : ℂ) • τ ε) = _
    rw [hχ]
    split <;> simp
  rw [cancel] at hq
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [two_smul, two_smul, ← LinearMap.add_comp, ← LinearMap.comp_add, ← hsum,
    LinearMap.add_comp, LinearMap.comp_add, hp, hq]

end Restriction

private theorem sign_locallyConstant (L : LocalGroup.{g}) (χ : L.X →* ℂˣ)
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ L.identity then 1 else -1) :
    IsLocallyConstant (fun z => (χ z : ℂ)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro z
  by_cases hz : z ∈ L.identity
  · refine ⟨L.identity, L.identity.isOpen, hz, fun y hy => ?_⟩
    change y ∈ L.identity at hy
    rw [hχ y, hχ z, ite_eq_left hz, ite_eq_left hy]
  · refine ⟨(L.identity : Set L.X)ᶜ, L.identity.isClosed.isOpen_compl, hz, fun y hy => ?_⟩
    change y ∉ L.identity at hy
    rw [hχ y, hχ z, ite_eq_right hz, ite_eq_right hy]

section PacketLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (a b : (B.packet x).Occ)

private theorem packet_irreducible : Representation.IsIrreducible (packetRep B x a) :=
  ((B.packet x).label a).val.exists_eq.choose_spec.choose

private theorem same_label (E : Representation.Equiv (packetRep B x a) (packetRep B x b)) :
    (B.packet x).label a = (B.packet x).label b := by
  apply Subtype.ext
  obtain ⟨ha, ea⟩ := ((B.packet x).label a).val.exists_eq.choose_spec
  obtain ⟨hb, eb⟩ := ((B.packet x).label b).val.exists_eq.choose_spec
  exact ea.symm.trans ((SmoothRep.irreducibleIsoClass_eq_of_equiv ha hb E).trans eb)

/-- On a test supported in component `t`, the character of an actual twist
has the same parity factor as the prescribed twist of labels. -/
private theorem theta_component (χ : (B.group x).X →* ℂˣ)
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1)
    (E : Representation.Equiv (packetRep B x a) (twist χ (packetRep B x b)))
    (t : ZMod 2) (f : B.S.Test (B.P x).group) (hf : B.S.OnComponent t f) :
    B.S.theta (B.P x).group ((B.packet x).label a) f =
      parityCharacter t * B.S.theta (B.P x).group ((B.packet x).label b) f := by
  have hl := sign_locallyConstant (B.group x) χ hχ
  have hw : Character.weightedTest χ hl f =
      parityCharacter t • (f : SchwartzBruhat (B.group x).X) := by
    apply Subtype.ext
    funext z
    change (χ z : ℂ) * f.val z = parityCharacter t * f.val z
    by_cases hz : B.S.component (B.P x).group z = t
    · rw [← hz, hχ]
      change _ = parityCharacter (if z ∈ (B.group x).identity then 0 else 1) * f.val z
      split <;> simp [parityCharacter]
    · rw [hf z hz, mul_zero, mul_zero]
  have ha : IsAdmissible (packetRep B x a) := ((B.packet x).label a).property
  have hb : IsAdmissible (packetRep B x b) := ((B.packet x).label b).property
  have ht := isAdmissible_of_equiv E ha
  change Character.distribution (B.group x).haar (packetRep B x a) ha f =
    parityCharacter t * Character.distribution (B.group x).haar (packetRep B x b) hb f
  rw [Character.distribution_eq_of_equiv _ ha ht E,
    Character.distribution_twist_weightedTest _ _ hb χ hl ht, hw, map_smul, smul_eq_mul]

private theorem twisted_label (χ : (B.group x).X →* ℂˣ)
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1)
    (hi : B.Independent x) (ht : B.S.ComponentTests (B.P x).group)
    (d : B.S.DetTwist (B.P x).group)
    (E : Representation.Equiv (packetRep B x a) (twist χ (packetRep B x b))) :
    (B.packet x).label a = d.twist ((B.packet x).label b) := by
  apply LinearIndependent.injective hi
  funext f
  obtain ⟨f₀, f₁, h₀, h₁, hs⟩ := ht.split 0 f
  rw [hs, hs (d.twist _), d.trace _ _ _ h₀, d.trace _ _ _ h₁,
    theta_component B x a b χ hχ E _ _ h₀, theta_component B x a b χ hχ E _ _ h₁]

end PacketLabels

/-- The residual paired operators are natural for all intertwiners of the
restrictions, even when the full occurrences differ. -/
theorem residualNaturality : ResidualNaturalityStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B x hlabel s ε hcomp a b f
  have hpos (E : Representation.Equiv (packetRep B x a) (packetRep B x b)) :
      B.sign x a s = B.sign x b s := by
    unfold PacketTable.sign
    rw [hlabel a b (same_label B x a b E)]
  have hf : ∀ z ∈ residualGroup B x, ∀ v,
      f.toLinearMap (packetRep B x a z v) = packetRep B x b z (f.toLinearMap v) :=
    fun z hz v => LinearMap.congr_fun (f.isIntertwining' ⟨z, hz⟩) v
  rcases hcomp with ⟨hk, rfl⟩ | ⟨_, hi, ht, ⟨d, ⟨A⟩⟩, χ, e, hχ, he, he2, hε⟩
  · let p : Representation.IntertwiningMap (packetRep B x a) (packetRep B x b) :=
      ⟨f.toLinearMap, fun z => LinearMap.ext (hf z (B.Y.connected _ hk z))⟩
    exact paired_full (packet_irreducible B x a) (packet_irreducible B x b) hpos 1 p
  · have parity : (χ ε : ℂ) = parityCharacter ((B.P x).family.det s) := by
      rw [hε]
      by_cases hs : s ∈ (B.P x).family.plus
      · rw [ite_eq_left hs, map_one, Units.val_one]
        change (B.P x).family.det s = 0 at hs
        rw [hs, AddChar.map_zero_eq_one]
      · rw [ite_eq_right hs, hχ, ite_eq_right he]
        change (B.P x).family.det s ≠ 0 at hs
        simp [parityCharacter, hs]
    refine paired_restriction (packet_irreducible B x a) (packet_irreducible B x b)
      (residualGroup B x) χ e hχ he he2 ε hpos ?_ f.toLinearMap hf
    intro E
    have lab := (twisted_label B x a b χ hχ hi ht d E).trans (A.label b).symm
    unfold PacketTable.sign
    rw [hlabel a (A.perm b) lab, A.weight, parity]

end Langlands.Endoscopy.Tempered
