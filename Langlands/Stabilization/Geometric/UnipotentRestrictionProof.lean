import Langlands.Stabilization.Geometric.UnipotentRestriction
import Langlands.Stabilization.Geometric.UnipotentInterpolationProof
import Langlands.Stabilization.Geometric.UnipotentFactorizationProof
import Langlands.Stabilization.Geometric.UnipotentLabelEquivalenceProof

/-! # Forgetting places and computing the row of an ordinary tensor integral -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t s

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {V S : Finset (Place F)}

namespace GlobalKGroup

variable (G : GlobalKGroup F)

theorem rationalClassAt_mono (h : V ⊆ S) {i j : G.Index}
    {x : (G.component i).points} {y : (G.component j).points}
    (he : G.rationalClassAt S i x = G.rationalClassAt S j y) :
    G.rationalClassAt V i x = G.rationalClassAt V j y := by
  have hij : i = j := (Sigma.mk.inj he).1
  subst j
  have hc : ConjClasses.mk (G.rationalAt S i x) = ConjClasses.mk (G.rationalAt S i y) :=
    eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc)
  apply congrArg (Sigma.mk i)
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  apply isConj_iff.mpr
  refine ⟨fun v => g ⟨v.val, h v.property⟩, ?_⟩
  funext v
  exact congrFun hg ⟨v.val, h v.property⟩

theorem existsUnique_restrictLabels (h : V ⊆ S) :
    ∃! π : ↥(G.rationalUnipotentLabels S) → ↥(G.rationalUnipotentLabels V),
      Function.Surjective π ∧ ∀ y i x, (G.component i).Unipotent x →
        y.val = G.rationalClassAt S i x → (π y).val = G.rationalClassAt V i x := by
  have ex (y : ↥(G.rationalUnipotentLabels S)) : ∃ z : ↥(G.rationalUnipotentLabels V),
      ∀ i x, (G.component i).Unipotent x → y.val = G.rationalClassAt S i x →
        z.val = G.rationalClassAt V i x := by
    obtain ⟨i, x, hx, he⟩ := y.property
    refine ⟨⟨G.rationalClassAt V i x, i, x, hx, rfl⟩, fun j t _ ht => ?_⟩
    exact G.rationalClassAt_mono h (he.symm.trans ht)
  choose π hπ using ex
  refine ⟨π, ⟨?_, hπ⟩, ?_⟩
  · intro z
    obtain ⟨i, x, hx, he⟩ := z.property
    let y : ↥(G.rationalUnipotentLabels S) := ⟨G.rationalClassAt S i x, i, x, hx, rfl⟩
    exact ⟨y, Subtype.ext ((hπ y i x hx rfl).trans he.symm)⟩
  · intro π' hπ'
    funext y
    obtain ⟨i, x, hx, he⟩ := y.property
    exact Subtype.ext ((hπ'.2 y i x hx he).trans (hπ y i x hx he).symm)

end GlobalKGroup

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F}
    (Y : A.Enlargement S) (K : ∀ i, Levels (A.G.component i).G)
    (hK : ∀ i, HyperspecialOutside A.V (K i))
    {B : Type t} {C : Type s} (P : A.D.UnipotentLifts B) (Q : Y.SplitLifts C)

private theorem factor_unipotent (y : C) :
    (A.G.component (Q.rep y).i).Unipotent ((Q.rep y).s⁻¹ * (Q.rep y).x) := by
  obtain ⟨u, hu, _, he⟩ := (Q.rep y).jordan.2
  rwa [he, inv_mul_cancel_left]

include hK in
private theorem original_eq (y : C) (x : B)
    (he : (P.rep x).unipotentFactorClass =
      A.G.rationalClassAt A.V (Q.rep y).i ((Q.rep y).s⁻¹ * (Q.rep y).x)) :
    Q.original y = (P.rep x).orbitalClass := by
  let i := (Q.rep y).i
  let u := (Q.rep y).s⁻¹ * (Q.rep y).x
  have hu := factor_unipotent Y Q y
  let p := RationalOrbit.ofUnipotent A.ζ A.T.arch i u hu
    (fun v => A.G.unipotentAt i u hu v.val) (A.G.boundedOutside_of_unipotent A.T.arch i u hu)
  obtain ⟨c, k, _, _, hm, _, huniq⟩ := (unipotentFactorization.{u,v,w,r,s} Y).1 _ (Q.unip y)
  have ho : Q.original y = c := (huniq _ _ (Q.factors y)).1
  have hp : Q.original y = p.orbitalClass := by
    rw [ho]
    exact Subtype.ext ((c.eq_orbit_of_mem hm).trans
      (p.orbitalClass.eq_orbit_of_mem p.mem_orbitalClass).symm)
  rw [hp]
  symm
  apply A.D.orbital.injective
  apply ((unipotentClass A.D K hK _ (P.unip x)).2.2.2.2.2.2.1 p (p.mem_Γunip_of_one A.D rfl)).mpr
  rw [he]
  unfold RationalOrbit.unipotentFactorClass
  rw [show p.s = 1 from rfl, inv_one, one_mul]
  rfl

private theorem value_tensor (y : C) (x : B) (h : Q.original y = (P.rep x).orbitalClass)
    (g : Y.P.tests) (f : A.T.space) :
    OrbitalLift.value (Q.measure y) (Y.P.tensor f g) =
      ((Q.ratio y : ℂ) * Y.P.orbital (Q.added y) g / (P.ratio x : ℂ)) *
        OrbitalLift.value (P.measure x) f := by
  have ht := Y.P.pair_apply (A.D.orbital (Q.original y)) (Q.added y) f g
  rw [Y.P.pair_orbital, Finsupp.sum_single_index (by simp), one_mul] at ht
  rw [(Q.realizes y).value_eq, Q.factors, ht, h, (P.realizes x).value_eq,
    ← mul_assoc _ (P.ratio x : ℂ), div_mul_cancel₀ _ (P.ratio x).ne_zero]
  ring

/-- Restriction on rational classes determines the only possible nonzero
entry in each row of ordinary orbital integrals on a tensor. -/
theorem unipotentRestriction : UnipotentRestrictionStatement.{u,v,w,r,t,s} := by
  intro F _ _
  refine ⟨fun G _ _ h => G.existsUnique_restrictLabels h, ?_⟩
  intro _ A S Y K hK B _ C P Q E H hE hH
  obtain ⟨π, ⟨hs, hπ⟩, _⟩ := A.G.existsUnique_restrictLabels Y.P.subset
  let ρ := E.symm ∘ π ∘ H
  refine ⟨ρ, E.symm.surjective.comp (hs.comp H.surjective), fun y => ?_⟩
  have he : (P.rep (ρ y)).unipotentFactorClass =
      A.G.rationalClassAt A.V (Q.rep y).i ((Q.rep y).s⁻¹ * (Q.rep y).x) := by
    rw [← hE, show E (ρ y) = π (H y) from E.apply_symm_apply _]
    exact hπ (H y) _ _ (factor_unipotent Y Q y) (hH y)
  have ho := original_eq Y K hK P Q y (ρ y) he
  refine ⟨he, ho, fun g a => ?_⟩
  have hv := value_tensor Y P Q y (ρ y) ho g
  constructor
  · intro ha x
    obtain ⟨f, hf⟩ := ((unipotentInterpolation.{u,t,s} (D := A.D) K hK P).1
      (fun z => if x = z then 1 else 0)).mpr (by
        intro z z' h
        have hh := E.injective (Subtype.ext ((hE z).trans (h.trans (hE z').symm)))
        rw [hh])
    have h := (ha f).symm.trans (hv f)
    by_cases hx : x = ρ y <;> simpa [hf, hx] using h
  · intro ha f
    rw [hv, Finset.sum_eq_single_of_mem (ρ y) (Finset.mem_univ _)]
    · rw [ha, ite_eq_left rfl]
    · intro z _ hz
      rw [ha, ite_eq_right hz, zero_mul]

end Langlands.Stabilization.Geometric
