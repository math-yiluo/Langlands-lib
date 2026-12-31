import Langlands.Stabilization.Geometric.Descent.PairTranslation
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof

/-! # Rational component stabilizers under changes of lift -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)}
    {K : ∀ i, Levels (G.component i).G} {i : G.Index}
    {s s' g : (G.component i).points} {z : rationalPoints q.kernel.Z.toGrp}

namespace RationalPair

open RationalComponentRatio

private theorem projection_eq_iff
    (a b : rationalPoints (fullCentralizer (G.component i).reductive s).group) :
    rationalComponentProjection _ a = rationalComponentProjection _ b ↔
    rationalPoints.map (fullCentralizer (G.component i).reductive s).hom (a⁻¹ * b) ∈
      (rationalPoints.map (neutralι (G.component i).reductive s)).range := by
  let := (fullCentralizer (G.component i).reductive s).closed.mono_overHom
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
    ker_rationalComponentProjection, mem_rationalIdentitySubgroup, MonoidHom.mem_range]
  apply exists_congr
  intro y
  rw [rationalPoints.map_apply, neutralι, Grp.comp_hom_hom, ← Category.assoc,
    rationalPoints.map_apply]
  exact (cancel_mono (fullCentralizer (G.component i).reductive s).hom.hom.hom).symm

private theorem projection_injective_conj
    (hg : g⁻¹ * s' * g = rationalPoints.map (q.kernel.embed i) z * s)
    {a b : rationalPoints (fullCentralizer (G.component i).reductive s).group}
    {a' b' : rationalPoints (fullCentralizer (G.component i).reductive s').group}
    (ha : rationalPoints.map (fullCentralizer (G.component i).reductive s').hom a' =
      MulAut.conj g (rationalPoints.map (fullCentralizer (G.component i).reductive s).hom a))
    (hb : rationalPoints.map (fullCentralizer (G.component i).reductive s').hom b' =
      MulAut.conj g (rationalPoints.map (fullCentralizer (G.component i).reductive s).hom b))
    (he : rationalComponentProjection _ a' = rationalComponentProjection _ b') :
    rationalComponentProjection _ a = rationalComponentProjection _ b := by
  have h := q.toCentralExtension.componentQuotient i
  have hz : rationalPoints.map (q.map i) (rationalPoints.map (q.kernel.embed i) z) = 1 := by
    rw [← MonoidHom.mem_ker, h.kernel]
    exact ⟨z, rfl⟩
  have he' : rationalPoints.map (q.map i) (g⁻¹ * s' * (g⁻¹)⁻¹) =
      rationalPoints.map (q.map i) s := by rw [inv_inv, hg, map_mul, hz, one_mul]
  have ht := h.conj_mem_neutral rationalComponentRatio g⁻¹ he' ((projection_eq_iff a' b').mp he)
  rw [map_mul, map_inv, ha, hb, ← map_inv, ← map_mul, MulAut.conj_apply, inv_inv,
    mul_assoc g _ g⁻¹, inv_mul_cancel_left, inv_mul_cancel_right] at ht
  exact (projection_eq_iff _ _).mpr (by rw [map_mul, map_inv]; exact ht)

variable {p : RationalPair G i s} {p' : RationalPair G i s'}

private theorem transport_stabilizing
    (hg : g⁻¹ * s' * g = rationalPoints.map (q.kernel.embed i) z * s)
    {t : G.ComponentPoints S (G.indices S i)} (ht : InNeutral S G i s' t)
    (hu : MulAut.conj (t * G.rationalAt S i g) (p.unipotentAt S) = p'.unipotentAt S)
    (a : rationalPoints (fullCentralizer (G.component i).reductive s).group)
    (ha : p.ConjugateBy S
      (rationalPoints.map (fullCentralizer (G.component i).reductive s).hom a) p) :
    ∃ b : rationalPoints (fullCentralizer (G.component i).reductive s').group,
      rationalPoints.map (fullCentralizer (G.component i).reductive s').hom b =
        MulAut.conj g (rationalPoints.map (fullCentralizer (G.component i).reductive s).hom a) ∧
      p'.ConjugateBy S
        (rationalPoints.map (fullCentralizer (G.component i).reductive s').hom b) p' := by
  let k := rationalPoints.map (fullCentralizer (G.component i).reductive s).hom a
  let r := MulAut.conj g k
  have hk : Commute k s := (mem_range_fullCentralizer_iff _ _ _).mp
    (SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩)
  have hz : Commute k (rationalPoints.map (q.kernel.embed i) z) :=
    (commute_of_mem_center (q.kernel.central i _ z) k).symm
  have hr : Commute r s' := by
    have hx := (hz.mul_right hk).map (MulAut.conj g)
    rw [← hg, MulAut.conj_apply g (g⁻¹ * s' * g), mul_assoc g⁻¹ s' g,
      mul_inv_cancel_left, mul_inv_cancel_right] at hx
    exact hx
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp
    ((mem_range_fullCentralizer_iff (G.component i).reductive s' r).mpr hr.eq)
  have hb' : rationalPoints.map (fullCentralizer (G.component i).reductive s').hom b = r := hb
  refine ⟨b, hb', ?_⟩
  rw [hb']
  obtain ⟨u, ht₀, hu₀⟩ := ha
  have hr' : r⁻¹ * s' * r = rationalPoints.map (q.kernel.embed i) 1 * s' := by
    rw [mul_assoc, ← hr.eq, inv_mul_cancel_left, map_one, one_mul]
  refine ⟨_, (ht.mul (ht₀.transport rationalComponentRatio hg)).mul
    (ht.inv.transport rationalComponentRatio hr'), ?_⟩
  have he : t * (G.rationalAt S i g * u * (G.rationalAt S i g)⁻¹) *
      (G.rationalAt S i r * t⁻¹ * (G.rationalAt S i r)⁻¹) * G.rationalAt S i r *
      (t * G.rationalAt S i g) = t * G.rationalAt S i g * (u * G.rationalAt S i k) := by
    simp only [r, MulAut.conj_apply, map_mul, map_inv]
    group
  rw [← hu, ← MulAut.mul_apply, ← map_mul, he, map_mul, MulAut.mul_apply]
  exact congrArg (MulAut.conj (t * G.rationalAt S i g)) hu₀

private theorem Translated.card_le (h : p.Translated q S z p') :
    Nat.card (p.stabilizer S) ≤ Nat.card (p'.stabilizer S) := by
  obtain ⟨g, hg, t, ht, hu⟩ := h
  choose a hproj ha using fun c : ↥(p.stabilizer S) => c.property
  choose b hb hfix using fun c => transport_stabilizing hg ht hu (a c) (ha c)
  let f : ↥(p.stabilizer S) → ↥(p'.stabilizer S) := fun c => ⟨_, b c, rfl, hfix c⟩
  apply Nat.card_le_card_of_injective f
  intro c d he
  apply Subtype.ext
  rw [← hproj c, ← hproj d]
  exact projection_injective_conj hg (hb c) (hb d) (congrArg Subtype.val he)

theorem Translated.stabilizer_card (h : p.Translated q S z p') :
    Nat.card (p.stabilizer S) = Nat.card (p'.stabilizer S) :=
  le_antisymm h.card_le (h.symm rationalComponentRatio).card_le

end RationalPair

theorem SameRationalClass.stabilizer_card {a b : RationalPairs G}
    (h : SameRationalClass q S K a b) :
    Nat.card (a.2.2.stabilizer S) = Nat.card (b.2.2.stabilizer S) := by
  cases h with
  | @of_conj j x y p p' z hz g hg t ht hu =>
    exact (show p.Translated q S z p' from ⟨g, hg, t, ht, hu⟩).stabilizer_card

end Langlands.Stabilization.Geometric.Descent
