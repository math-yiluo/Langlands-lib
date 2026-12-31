import Langlands.Stabilization.Global.DihedralComparison
import Langlands.Stabilization.Global.DihedralClassProof
import Langlands.Stabilization.Global.DihedralWeights
import Langlands.Stabilization.Global.JointTensorProof
import Langlands.Stabilization.Global.HeckeFamilyProductProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Coefficient.SL2CoefficientProof

/-! # Isolating a tuple in the dihedral comparison -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global
open Coefficient HeckeSpectrum HeckeDiagram
universe w u k z

namespace Dihedral
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {E : Type} {B : HeckeSystem X E} {e : E} {c : Class X}
  {S : Finset (FinitePlace F)} {f : X.Level S}

private theorem PacketTest.isolate (R : PacketTest.{k,z} X S f) (sep : R.Separates) (a : R.Labels) :
    ∃ h : R.Tests, ∀ b, R.productTrace b h = if b = a then 1 else 0 := by
  choose h hh using fun v => sep v (a v)
  refine ⟨h, fun b => ?_⟩
  unfold productTrace
  split_ifs with he
  · subst b
    exact Finset.prod_eq_one (fun v _ => (hh v (a v)).trans (ite_eq_left rfl))
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ v) ((hh v (b v)).trans (ite_eq_right hv))

private theorem Pair.SoleFibre.only {P : Pair B e c} {T : B.Classes}
    (ho : P.SoleFibre T S) (g : B.Tests) : P.Only T S g := by
  refine ⟨ho.1, fun a ha h => ho.2.1 a h ⟨_, Finsupp.mem_support_iff.mp ha⟩, ?_⟩
  intro d hd hn a ha h
  exact (Finsupp.mem_support_iff.mp ha) (ho.2.2 d hd hn a h _)

private theorem Pair.checkProduct (P : Pair B e c) (I W : X.U.ClassParts X.D) (T : B.Classes)
    (hadm : B.Admissible) (hc : B.ClassIdentity id (I - W) T) (hS : X.V ⊆ S)
    (ho : P.SoleFibre T S) (R : PacketTest.{k,z} X S f) (sep : R.Separates) (a : R.Labels) :
    P.Check I W T R a := by
  obtain ⟨h, hh⟩ := R.isolate sep a
  have ht : R.product.TwistPreserves := by
    intro x hx
    rw [P.ordinary]
    exact hx
  have hl := ((jointTensor heckeFamilyProduct placeTests R.infinity).2 R.product h).2 ht
  rw [R.level, R.finite] at hl
  let u : X.Level S := ⟨R.product.tensor h, hl⟩
  obtain ⟨g₀, hm⟩ := B.exists_levelMatching hadm hS u
  let g : B.Tests := fun d => includeLevel (g₀ d)
  obtain ⟨_, diff, weight, _⟩ := dihedralClass sl2Coefficient P I W T hc hS u g
    (fun d _ => hm d) (ho.only g) (R.atProduct h u rfl)
  have hw : (R.multiplicity a : ℂ) = (1 + R.globalSign a) / 2 := weight a
  refine ⟨h, u, g, rfl, hh, hm, diff, ?_, ?_⟩
  · linear_combination diff - hw
  · intro m hp
    have hx : I (includeLevel u) c = (m a : ℂ) := by
      rw [hp h u rfl]
      simp [hh]
    refine ⟨hx, fun he => ?_⟩
    rw [he] at diff
    constructor
    · intro ha
      rw [ha, hw] at hx
      linear_combination hx - diff
    · intro hy
      apply Nat.cast_injective (R := ℂ)
      linear_combination diff + hy - hx - hw

end Dihedral

set_option maxHeartbeats 1200000 in
theorem dihedralComparison : DihedralComparisonStatement.{w,u,k,z} := by
  intro F _ _ Idx A D H i hq t ht X B I
  have hI := invariant_expands H i t ht
  have hP := heckeProper D H i t ht
  obtain ⟨V, W, hW⟩ := HeckeStage.stableExpansion_of_reduction heckeLevels heckeDescent
    heckeTerm heckeSum.{0,0} (hP.quasi hq)
  obtain ⟨U, T, hT⟩ := lower_expands H i t ht
  have hsub := (H.trace i t ht).sub hW.level
  have hclasses := HeckeSpectrum.Expands.sub (Y := D.X i) hI hW.global
  obtain ⟨C, hC, _, hc⟩ := (heckeComparison.{0,0} heckeLevels heckeDescent heckeTerm
    heckeSum (D.X i)).2.2 (D.proper i) _ _ _ hsub (H.admissible i) hP.subtract hP.children
  have heq := (heckeDescent heckeLevels _ _ (D.X i).levels _ _ _ hsub).2.2.1.unique hC hclasses
  subst C
  have hclass := (hc U T hT).2.1
  refine ⟨V, W, U, T, hI, hW, hT, hclass, ?_⟩
  intro e c P S hS ho f R sep
  refine ⟨?_, fun a => P.checkProduct I W T (H.admissible i) hclass hS ho R sep a⟩
  obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := (sl2Coefficient P.E P.quadratic).2 P.datum P.coordinates
  rw [P.coefficient, he]
  norm_num

end Langlands.Stabilization.Global
