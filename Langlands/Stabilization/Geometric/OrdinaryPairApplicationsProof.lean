import Langlands.Stabilization.Geometric.OrdinaryPairApplications
import Langlands.Stabilization.Geometric.OrdinaryPairClassesProof
import Langlands.Stabilization.Geometric.OrdinaryRecursionProof

/-! # Pair classes at the actual auxiliary settings -/

noncomputable section

open Langlands.Global Function
open scoped Classical

namespace Langlands.Stabilization.Geometric

open LeviExtensionSum

variable {F : Type} [Field F] [NumberField F] {A B : OrdinaryFamily F}
    {U : A.Solution} {V : B.Solution}

private theorem realize_pair_classes (ha : A.Inputs) (hb : B.Inputs)
    {E : Type} {P : LeviExtensionSum.{0,0,0,0} E} {ι : E → ℂ}
    {O : P.OrdinaryOrbits F ι} {k : GeometricRange} {J : P.Left → StableTest F}
    (h : O.Realizes U V k J) (hf : ∀ x, (support ((J x).term k)).Finite)
    (s : ∀ e, P.Prime e → ℂ) (he : ∀ e j, s e j = ∑ᶠ d, (J ⟨e,j⟩).term k d) :
    P.Supported ∧ Nonempty (P.PairClasses.{0,0,0,0,0} ι s) := by
  obtain ⟨R, hc, H, hcoeff, hJ⟩ := h
  have a := (ordinaryRecursion A ha).2 U.a U.extracts
  have b := (ordinaryRecursion B hb).2 V.a V.extracts
  have hs : s = fun e j => ∑ᶠ d, H.term k U.b ⟨e,j⟩ d := by
    funext e j
    rw [he, hJ]
    rfl
  rw [hs]
  apply (ordinaryPairClasses (F := F)).2.2 P ι O (A.system U.a) (B.system V.a)
    a.1 b.1 ha.normalized a.2.1 b.2.1 R hc H k U.b V.b U.solves V.solves hcoeff
  intro x
  have hx := hf x
  rw [hJ] at hx
  exact hx

private theorem inner_restrictions [DecidableEq (Place F)]
    {D : U.Levels} {i : ↥A.settings} {X : GeometricLeviExpansion.{0,0,0,0,0} (D.L i)}
    (h : D.InnerLevis i X) (j : (D.L i).Index) :
    ∀ t, ((X.inner j).levi t).RestrictionLaws := by
  obtain ⟨m, hm⟩ := (h j).1
  let law (p : Σ C : CoefficientCase.{0,0,0,0} F, OrbitalLevis C) :=
    ∀ t, (p.2.levi t).RestrictionLaws
  exact (congrArg law hm).mp (D.restriction m)

theorem ordinaryPairApplications : OrdinaryPairApplicationsStatement := by
  intro F _ _ _ A B ha hb U V D
  constructor
  · intro Q R i g P prime O hinner hlocal J h hf
    refine realize_pair_classes ha hb h hf _ ?_
    intro e j
    exact ((ordinaryPairClasses (F := F)).1 (R.X (R.next i e))
      ((A.transfers i.val).aux e).quasiSplit (g e) (prime e j) (hlocal e)
      (inner_restrictions (hinner e) (prime e j))).2
  · intro Y i S h P O n prime t hs J hr hf
    refine realize_pair_classes ha hb hr hf _ ?_
    intro e j
    exact (ordinaryPairClasses (F := F)).2.1 (D.X (n e) S h) (t e)
      (Y.quasi _ ((A.transfers i).aux e).quasiSplit) (Y.sM (n e) S h)
      (hs e) (prime e j) (hf ⟨e,j⟩)

end Langlands.Stabilization.Geometric
