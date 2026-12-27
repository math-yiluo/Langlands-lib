import Langlands.Endoscopy.Classification.WordCosets
import Langlands.Endoscopy.Tempered.GeneratorTrace

/-! # Opposite-component cancellation with repeated packet members -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Tempered.InducedLabels BaseChange
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {χ : (B.group x).X →* ℂˣ} {hz : (B.P x).family.det (z _) = 0}

/-- Pair the induced spaces over the residual determinant permutation. The
same equivalence must have the prescribed sign at every good reflection. -/
def ReflectionPairs (R : D.Operators) (p : B.Presentation x)
    (χ : (B.group x).X →* ℂˣ) (hz : (B.P x).family.det (z _) = 0) : Prop :=
  ∃ (t : B.S.DetTwist (B.P p.residual).group) (a : t.PacketAction (B.packet p.residual)),
    ∀ j, let c := (B.packet p.residual).toSupport
         ∃ E : (twist χ (R.ind p (c j))).Equiv (R.ind p (c (a.perm j))),
           ∀ k, B.C.goodType (B.P x).group (p.gl k) → DetCovariant R p χ hz E (p.reflGen k)

namespace Descent
section Linear
variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

private theorem scalar_sign (E : V ≃ₗ[ℂ] U) {A : Module.End ℂ V} {B : Module.End ℂ U}
    {s t u : ℂ} (hA : ∀ v, A v = s • v) (hB : ∀ v, B v = t • v) (he : t = u * s) :
    ∀ v, B (E v) = u • E (A v) := by
  intro v
  rw [hB, hA, map_smul, smul_smul, he]

private theorem mul_sign (E : V ≃ₗ[ℂ] U) {A A₁ A₂ : Module.End ℂ V} {B B₁ B₂ : Module.End ℂ U}
    {s s₁ s₂ : ℂ} (hA : A = A₁ * A₂) (hB : B = B₁ * B₂) (hs : s = s₁ * s₂)
    (h₁ : ∀ v, B₁ (E v) = s₁ • E (A₁ v)) (h₂ : ∀ v, B₂ (E v) = s₂ • E (A₂ v)) :
    ∀ v, B (E v) = s • E (A v) := by
  intro v
  rw [hA, hB, Module.End.mul_apply, Module.End.mul_apply, h₂, map_smul, h₁, smul_smul,
    mul_comm, hs]

private theorem one_sign (E : V ≃ₗ[ℂ] U) {A : Module.End ℂ V} {B : Module.End ℂ U}
    {s : ℂ} (hA : A = 1) (hB : B = 1) (hs : s = 1) : ∀ v, B (E v) = s • E (A v) := by
  simp [hA, hB, hs]

end Linear

variable (h : R.Descent p) {c d : p.Class} (E : (twist χ (R.ind p c)).Equiv (R.ind p d))
include h

private theorem trivial_sign (n : p.Normalizer) (hn : p.componentHom n = 1) :
    DetCovariant R p χ hz E n := by
  exact one_sign E.toLinearEquiv (h.kernel c n hn) (h.kernel d n hn)
    (s := detCharacter B x hz (p.componentHom n).toAdd) (by rw [hn]; exact AddChar.map_zero_eq_one _)

private theorem multiply {m n : p.Normalizer} (hm : DetCovariant R p χ hz E m)
    (hn : DetCovariant R p χ hz E n) : DetCovariant R p χ hz E (m * n) := by
  obtain ⟨_,hc,tc⟩ := h.translates c
  obtain ⟨_,hd,td⟩ := h.translates d
  let f := fun a => detCharacter B x hz (p.componentHom a).toAdd
  have hf : f (m * n) = f m * f n := by
    unfold f
    rw [map_mul, toAdd_mul, AddChar.map_add_eq_mul]
  exact mul_sign E.toLinearEquiv (pairedOp_mul hc tc (h.extension c) m n)
    (pairedOp_mul hd td (h.extension d) m n) hf hm hn

private theorem residual_sign {t : B.S.DetTwist (B.P p.residual).group}
    (a : t.PacketAction (B.packet p.residual)) (j : (B.packet p.residual).Occ)
    (E : (twist χ (R.ind p ((B.packet p.residual).toSupport j))).Equiv
      (R.ind p ((B.packet p.residual).toSupport (a.perm j))))
    (b : Multiplicative (B.P p.residual).family.Full) :
    DetCovariant R p χ hz E (p.residualGen b) := by
  obtain ⟨s,hs⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective b.toAdd
  have hb : Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ s) = b :=
    congrArg Multiplicative.ofAdd hs
  subst b
  have he : B.sign p.residual (a.perm j) s = detCharacter B x hz
      (p.componentHom (p.residualGen (Multiplicative.ofAdd
        ((B.P p.residual).family.centralRelations.mkQ s)))).toAdd * B.sign p.residual j s := by
    rw [p.componentHom_residual, toAdd_ofAdd, toAdd_ofAdd, p.blockInclusion.inclusion_mkQ]
    change _ = parityCharacter ((B.P x).family.det (BlockProjection.pad p.keep s)) * _
    rw [BlockInclusion.det_pad (G := (B.P p.residual).family)
      (fun k => congrArg B.C.dim (p.keeps k))]
    exact a.weight j s
  exact scalar_sign E.toLinearEquiv (h.residual j s) (h.residual (a.perm j) s) he

/-- Descent handles all permutations and bad reflections. Multiplication
propagates the remaining signs from a single equivalence per occurrence. -/
theorem covariant {t : B.S.DetTwist (B.P p.residual).group}
    (a : t.PacketAction (B.packet p.residual)) (j : (B.packet p.residual).Occ)
    (E : (twist χ (R.ind p ((B.packet p.residual).toSupport j))).Equiv
      (R.ind p ((B.packet p.residual).toSupport (a.perm j))))
    (good : ∀ k, B.C.goodType (B.P x).group (p.gl k) → DetCovariant R p χ hz E (p.reflGen k))
    (n : p.Normalizer) : DetCovariant R p χ hz E n := by
  have hn : n ∈ Submonoid.closure (Set.range p.residualGen ∪ Set.range p.permGen ∪
      Set.range p.reflGen) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, p.closure_generators]
    exact Subgroup.mem_top _
  refine Submonoid.closure_induction (motive := fun n _ => DetCovariant R p χ hz E n)
    ?_ (h.trivial_sign E _ (map_one _)) (fun _ _ _ _ => h.multiply E) hn
  rintro _ ((⟨b,rfl⟩ | ⟨σ,rfl⟩) | ⟨k,rfl⟩)
  · exact h.residual_sign a j E b
  · exact h.trivial_sign E _ (p.componentHom_perm σ)
  · by_cases hk : B.C.goodType (B.P x).group (p.gl k)
    · exact good k hk
    · exact h.trivial_sign E _ (p.componentHom_refl_bad k hk)

end Descent

open private term_flip cancel from Langlands.Endoscopy.Tempered.GeneratorTrace

/-- Cancellation takes place before identifying any irreducible summands at the target. -/
theorem ReflectionPairs.vanish (pairs : R.ReflectionPairs p χ hz) (h : R.Descent p)
    (hχ : ∀ y, (χ y : ℂ) = if y ∈ (B.group x).identity then 1 else -1)
    (w : p.Word) (f : B.S.Test (B.P x).group)
    (hf : B.S.OnComponent ((B.P x).family.det (p.component w) + 1) f) : R.value p w f = 0 := by
  obtain ⟨t,a,eq⟩ := pairs
  let c := (B.packet p.residual).toSupport
  let Z (j : (B.packet p.residual).Occ) := twistedDistribution (B.group x).haar
    (R.ind p (c j)) (R.adm p (c j)) (R.selfMap p w (c j)).toLinearMap f
  unfold value
  apply mul_eq_zero_of_right
  refine cancel Z a.perm ?_ (fun _ _ e _ => a.perm.injective e)
  intro j
  obtain ⟨E,good⟩ := eq j
  have hw := h.covariant a j E good (p.word w)
  unfold DetCovariant at hw
  rw [p.componentHom_word] at hw
  exact term_flip hχ E hw hf

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
