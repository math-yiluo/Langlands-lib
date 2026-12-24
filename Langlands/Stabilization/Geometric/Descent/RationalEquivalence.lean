import Langlands.Stabilization.Geometric.Descent.InvariantExpansion
import Langlands.Stabilization.Geometric.Descent.WeightConjugation

/-! # Simultaneous rational classes under a change of semisimple lift -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

section Field

variable {F : Type u} [Field F] [CharZero F] {G Q : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}
    (h : CentralQuotient i q)

/-- Conjugate the connected centralizer and then change the lift of its image. -/
theorem CentralQuotient.conj_mem_neutral (hc : RationalComponentRatioStatement.{u})
    {x y t : rationalPoints G} (g : rationalPoints G)
    (he : rationalPoints.map q (g * x * g⁻¹) = rationalPoints.map q y)
    (ht : t ∈ (rationalPoints.map (neutralι h.source x)).range) :
    g * t * g⁻¹ ∈ (rationalPoints.map (neutralι h.source y)).range := by
  let e := G.innerIso g
  have hconj (a : rationalPoints G) : rationalPoints.map e.hom a = g * a * g⁻¹ := by
    rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]
  have hr : SubgroupFunctor.range (neutralι h.source (rationalPoints.map e.hom x)) =
      SubgroupFunctor.range (neutralι h.source y) := by
    rw [(hc _ _ _ _ _ _ h _).1, (hc _ _ _ _ _ _ h y).1, hconj, he]
  obtain ⟨a, rfl⟩ := ht
  change _ ∈ (SubgroupFunctor.range (neutralι h.source y)).carrier (𝟙_ _)
  rw [← hr, ← hconj]
  change _ ∈ (rationalPoints.map (neutralι h.source (rationalPoints.map e.hom x))).range
  refine ⟨rationalPoints.map (neutralIsoOfIso h.source h.source x e).hom a, ?_⟩
  have hh := congrArg (fun f => rationalPoints.map f a) (neutralIsoOfIso_fac h.source h.source x e)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using hh

end Field

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)}
    {K : ∀ i, Levels (G.component i).G} {i : G.Index} {s s' : (G.component i).points}
    {z : rationalPoints q.kernel.Z.toGrp} {g : (G.component i).points}

namespace RationalPair.InNeutral

variable {t u' : G.ComponentPoints S (G.indices S i)}

theorem one : InNeutral S G i s 1 := fun _ => Subgroup.one_mem _

theorem mul (ht : InNeutral S G i s t) (hu : InNeutral S G i s u') :
    InNeutral S G i s (t * u') := fun v => Subgroup.mul_mem _ (ht v) (hu v)

theorem inv (ht : InNeutral S G i s t) : InNeutral S G i s t⁻¹ :=
  fun v => Subgroup.inv_mem _ (ht v)

theorem transport (ht : InNeutral S G i s t) (hc : RationalComponentRatioStatement.{u})
    (hg : g⁻¹ * s' * g = rationalPoints.map (q.kernel.embed i) z * s) :
    InNeutral S G i s' (G.rationalAt S i g * t * (G.rationalAt S i g)⁻¹) := by
  have hz : rationalPoints.map (q.map i) (rationalPoints.map (q.kernel.embed i) z) = 1 := by
    rw [← MonoidHom.mem_ker, (q.toCentralExtension.componentQuotient i).kernel]
    exact ⟨z, rfl⟩
  have he : rationalPoints.map (q.map i) (g * s * g⁻¹) = rationalPoints.map (q.map i) s' := by
    have hh := congrArg (rationalPoints.map (q.map i)) hg
    rw [map_mul _ _ s, hz, one_mul] at hh
    rw [map_mul, map_mul, ← hh, ← map_mul, ← map_mul]
    congr 1
    group
  have hd := q.quotientAt_eq S i (g * s * g⁻¹)
  rw [he, ← q.quotientAt_eq S i s'] at hd
  have hp : q.quotientAt S i (g * s * g⁻¹) = q.quotientAt S i s' :=
    eq_of_heq (Sigma.mk.inj hd).2
  unfold GlobalCentralExtension.quotientAt at hp
  simp only [map_mul (G.rationalAt S i), map_inv (G.rationalAt S i)] at hp
  intro v
  exact ((q.localExtension v.val).componentQuotient (G.indices S i v)).conj_mem_neutral
    hc _ (congrFun hp v) (ht v)

end RationalPair.InNeutral

namespace SameRationalClass

variable {a b c : RationalPairs G}

theorem reverse_conj (hg : g⁻¹ * s' * g = rationalPoints.map (q.kernel.embed i) z * s) :
    (g⁻¹)⁻¹ * s * g⁻¹ = rationalPoints.map (q.kernel.embed i) z⁻¹ * s' := by
  have hc : Commute (rationalPoints.map (q.kernel.embed i) z) g :=
    commute_of_mem_center (q.kernel.central i _ z) g
  have hh : s' = rationalPoints.map (q.kernel.embed i) z * (g * s * g⁻¹) := by
    rw [← mul_assoc, ← mul_assoc, hc.eq, mul_assoc g, ← hg]
    group
  rw [inv_inv, map_inv, hh, inv_mul_cancel_left]

theorem refl (a : RationalPairs G) : SameRationalClass q S K a a := by
  rcases a with ⟨j, x, p⟩
  refine .of_conj 1 (Subgroup.one_mem _) 1 (by simp) 1 RationalPair.InNeutral.one ?_
  simp

theorem symm (h : SameRationalClass q S K a b) (hc : RationalComponentRatioStatement.{u}) :
    SameRationalClass q S K b a := by
  cases h with
  | @of_conj j x y p p' w hw k hk t ht hu =>
    have he := reverse_conj (q := q) hk
    refine .of_conj w⁻¹ (Subgroup.inv_mem _ hw) k⁻¹ he _ (ht.inv.transport hc he) ?_
    rw [← hu, ← MulAut.mul_apply, ← map_mul]
    rw [show G.rationalAt S j k⁻¹ * t⁻¹ * (G.rationalAt S j k⁻¹)⁻¹ *
      G.rationalAt S j k⁻¹ * (t * G.rationalAt S j k) = 1 by rw [map_inv]; group]
    simp

theorem trans (hab : SameRationalClass q S K a b) (hbc : SameRationalClass q S K b c)
    (hc : RationalComponentRatioStatement.{u}) : SameRationalClass q S K a c := by
  cases hab with
  | @of_conj j x y p p' w hw k hk t ht hu =>
    cases hbc with
    | @of_conj _ _ y' _ p'' w' hw' k' hk' t' ht' hu' =>
      refine .of_conj (w' * w) (Subgroup.mul_mem _ hw' hw) (k' * k) ?_
        _ (ht'.mul (ht.transport hc hk')) ?_
      · have hm : Commute (rationalPoints.map (q.kernel.embed j) w') k⁻¹ :=
          commute_of_mem_center (q.kernel.central j _ w') k⁻¹
        rw [mul_inv_rev, mul_assoc k⁻¹, ← mul_assoc _ k', mul_assoc k⁻¹, hk',
          ← mul_assoc k⁻¹, hm.eq.symm, mul_assoc _ k⁻¹, mul_assoc _ (k⁻¹ * y),
          hk, map_mul, mul_assoc]
      · rw [← hu', ← hu, ← MulAut.mul_apply, ← map_mul, map_mul (G.rationalAt S j)]
        congr 2
        group

def setoid (q : GlobalCentralExtension G Q) (S : Finset (Place F))
    (K : ∀ i, Levels (G.component i).G) (hc : RationalComponentRatioStatement.{u}) :
    Setoid (RationalPairs G) where
  r := SameRationalClass q S K
  iseqv := ⟨refl, fun h => h.symm hc, fun h h' => h.trans h' hc⟩

end SameRationalClass

end Langlands.Stabilization.Geometric.Descent
