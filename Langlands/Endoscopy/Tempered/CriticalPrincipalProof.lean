import Langlands.Endoscopy.Tempered.CriticalPrincipalStatement

/-! # Specializing the principal contribution by uniqueness at one level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum HeckeDiagram

universe r u

private theorem self_transfer (levels : HeckeLevelsStatement) (descent : HeckeDescentStatement)
    (term : HeckeTermStatement) (sum : HeckeSumStatement.{0,0})
    {F : Type} [Field F] [NumberField F] (X : HeckeStage F) (M : HeckeMatching X X)
    (orbital : M.orbital = X.stable) (lifts : M.Lifts) (atLevel : ∀ U, X.V ⊆ U → M.AtLevel U)
    (L : X.D.space →ₗ[ℂ] ℂ) (P P₀ : X.U.LevelParts X.D) (A A₀ : X.U.ClassParts X.D)
    (stable : X.StableExpansion L P A) (aux : X.StableExpansion L P₀ A₀)
    (U : Finset (FinitePlace F)) (hU : X.V ⊆ U) (f : X.Level U) (g : X.D.space)
    (matchG : M.Matches (includeLevel f) g) {Q : Type} (q : ↥(X.U.CA X.D) → Q) :
    M.classTerm q (A g) = Finsupp.mapDomain q (A₀ (includeLevel f)) := by
  let B : HeckeSystem X Unit :=
    ⟨fun _ => X, fun _ => M, fun _ => 1, fun _ => {()}⟩
  have good : B.Admissible := by
    refine ⟨fun _ => lifts, fun S hS _ _ => atLevel S hS, ?_⟩
    intro S _ _ j hj
    exact (hj (Finset.mem_singleton_self j)).elim
  have total : B.Total L (fun _ => L) := by
    intro S hS a b hb
    have eq : X.stable (includeLevel a) = X.stable (b ()) :=
      (congrArg (fun z : X.D.space →ₗ[ℂ] (X.Regular → ℂ) => z (includeLevel a)) orbital.symm).trans
        (hb () (Finset.mem_singleton_self ()))
    change L (includeLevel a) = ∑ j ∈ ({()} : Finset Unit), (1 : ℂ) * L (b j)
    rw [Finset.sum_singleton, one_mul, ← stable.global.total, ← stable.global.total (b ()),
      stable.stable _ _ eq]
  obtain ⟨P', A', expAt, exp, _, _, group⟩ := (sum levels descent term B good
    (fun S hS h a => (stable.level.eigen S hS a h).imp fun _ h => h.1) L
    (fun _ => L) (fun _ => P) (fun _ => A) total (fun _ => stable)).2
  have eq := (descent levels X.U X.D X.levels X.V L P₀ aux.level).2.1 X.V P' expAt U hU hU
  have grouped := group q U hU f (fun _ => g) (fun _ _ => matchG)
  change Finsupp.mapDomain q (A' (includeLevel f)) =
    ∑ _j ∈ ({()} : Finset Unit), (1 : ℂ) • M.classTerm q (A g) at grouped
  rw [Finset.sum_singleton, one_smul, ← exp.group U hU, ← eq, aux.global.group U hU] at grouped
  exact grouped.symm

theorem criticalPrincipal : CriticalPrincipalStatement.{r,u} := by
  intro connected proper levels descent term sum F _ _ ι A D inputs i P qs X O e
  have stab := (connected proper D inputs i P (fun hn => (hn qs).elim)).2
  have active : ∀ U, e ∈ O.active U := by
    intro U
    apply Finset.inl_mem_disjSum.mpr
    simp [Principal.self, qs]
  refine ⟨stab, ?_, active, ?_⟩
  · change ((A.site i).S.iota (Setting.ClassesWith.mk (A.site i).S.principal (P.relevant qs)) : ℂ) = 1
    exact_mod_cast P.unit _ (show IsSelf (A.site i).S
      (Setting.ClassesWith.mk (A.site i).S.principal (P.relevant qs)) from ⟨qs, P.relevant qs, rfl⟩)
  intro t ht R C stable R₀ C₀ aux U hU f
  refine ⟨(sum levels descent term O stab.admissible
    (fun S hS h a => ((stab.trace t ht).eigen S hS a h).imp fun _ h => h.1)
    _ _ R C (stab.total t ht) stable).1 U hU f, ?_⟩
  intro g hg Q q
  exact self_transfer levels descent term sum X (O.M e) (P.orbital _) (P.lifts _)
    (fun S hS => P.level S hS _) (D.residual i t) (R e) R₀ (C e) C₀ (stable e) aux U hU f (g e)
    (hg e (active U)) q

end Langlands.Endoscopy.Tempered
