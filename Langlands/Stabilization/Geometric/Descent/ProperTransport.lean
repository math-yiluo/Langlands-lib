import Langlands.Stabilization.Geometric.Descent.ExtensionWeight
import Langlands.Stabilization.Geometric.OrdinaryRecursion
import Langlands.Stabilization.Geometric.CoefficientInductionProof
import Langlands.Stabilization.Geometric.ProperExpansionProof

/-! # Proper endoscopic terms with common auxiliary settings -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange Coefficient

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] EllipticRepresentatives.group EllipticRepresentatives.topology
  EllipticRepresentatives.localGroup EllipticRepresentatives.localTopology

/-- Global coefficient data on the actual representatives of a proper list. -/
structure WeightCoordinates {A : GeometricSetting F} (P : ProperTransfers.{0,0,0,0} A.D) where
  data : ∀ e, GlobalData F (P.reps.datum e).datum
  weight : ∀ e, (P.aux e).weight = arthurCoefficient (data e)

theorem WeightCoordinates.of_realized {A : GeometricSetting F}
    (P : ProperTransfers.{0,0,0,0} A.D) (h : A.Realized P) :
    Nonempty (WeightCoordinates (A := A) P) := by
  obtain ⟨S, Z, ζ, V, T, D, R, _, _, he⟩ := h
  let W := fun x : Σ B : GeometricSetting F, ProperTransfers.{0,0,0,0} B.D =>
    Nonempty (WeightCoordinates (A := x.1) x.2)
  change W ⟨A, P⟩
  rw [he]
  exact ⟨⟨fun c => ExtensionWeight.data (R.entry c).rep, fun _ => rfl⟩⟩

variable {M : CoefficientSystem.{0,0,0,0} F} {i j : ↥M.settings}

/-- Regard a test as a test on the same geometric setting after identifying indices. -/
def sameTest (h : i = j) (g : i.val.T.space) : j.val.T.space := h ▸ g

/-- The proper classes correspond, their weights are computed using
compatible dual diagrams, and their transfers agree in the stable quotient
on a common smaller setting. No solution of the coefficient system occurs here. -/
structure ProperTransport (M : CoefficientSystem.{0,0,0,0} F) (i j : ↥M.settings)
    (lift : i.val.T.space → j.val.T.space) where
  index : (M.transfers i).reps.Index ≃ (M.transfers j).reps.Index
  old : WeightCoordinates (A := i.val) (M.transfers i)
  new : WeightCoordinates (A := j.val) (M.transfers j)
  diagram : ∀ e, ExtensionWeight (old.data e) (new.data (index e))
  common : ∀ e, M.next i e = M.next j (index e)
  transfer : ∀ f ∈ i.val.T.adm, ∀ e g (g' : (M.next j (index e)).val.T.space),
    ((M.transfers i).aux e).Match f g →
    ((M.transfers j).aux (index e)).Match (lift f) g' →
    sameTest (M := M) (common e) g - g' ∈ (M.next j (index e)).val.D.stablyNull

namespace ProperTransport

variable {lift : i.val.T.space → j.val.T.space} (P : ProperTransport M i j lift)
  {b : ∀ t, M.Lower t}

theorem weight (e : (M.transfers i).reps.Index) :
    ((M.transfers i).aux e).weight = ((M.transfers j).aux (P.index e)).weight :=
  (P.old.weight e).trans ((P.diagram e).coefficient.trans (P.new.weight _).symm)

/-- The smaller stable expansion, extended by zero outside admissibility.
It only uses the smaller setting and its own solution. -/
def auxiliaryForm (b : ∀ t, M.Lower t) (t : ↥M.settings) (g : t.val.T.space) : ℂ :=
  ∑ᶠ d : ↥t.val.D.Δ, (if t.val.D.admissibleΔE d.val then
      (M.families t (b t)).residualCoordinates elliptic d.val.1 d.val.2 else 0) *
    t.val.D.endoscopic d.val g

theorem lower_eq (hb : M.IsSolution b) (e : (M.transfers i).reps.Index)
    (g : ((M.transfers i).aux e).tests.space) :
    (M.families i (b i)).lowerForm elliptic e g = auxiliaryForm (M := M) b (M.next i e) g := by
  apply finsum_congr
  intro d
  exact congrArg (· * ((M.transfers i).aux e).basis.endoscopic d.val g) (hb i e d).2.2

theorem auxiliary_congr (b : ∀ t, M.Lower t) (h : i = j)
    (g : i.val.T.space) (g' : j.val.T.space)
    (hg : sameTest (M := M) h g - g' ∈ j.val.D.stablyNull) :
    auxiliaryForm (M := M) b i g = auxiliaryForm (M := M) b j g' := by
  subst j
  unfold auxiliaryForm
  apply finsum_congr
  intro d
  have hd : i.val.D.endoscopic d.val (g - g') = 0 := d.property hg
  rw [map_sub, sub_eq_zero] at hd
  rw [hd]

theorem lower (hb : M.IsSolution b) {f : i.val.T.space} (hf : f ∈ i.val.T.adm)
    (e : (M.transfers i).reps.Index) {g g'}
    (hg : ((M.transfers i).aux e).Match f g)
    (hg' : ((M.transfers j).aux (P.index e)).Match (lift f) g') :
    (M.families i (b i)).lowerForm elliptic e g =
      (M.families j (b j)).lowerForm elliptic (P.index e) g' := by
  rw [lower_eq hb, lower_eq hb]
  exact auxiliary_congr (M := M) b (P.common e) g g' (P.transfer f hf e g g' hg hg')

include P in
/-- Equality of the two proper contributions on admissible tests. -/
theorem proper (hM : M.Inputs) (hb : M.IsSolution b)
    (hi : (M.transfers i).Matches) (hj : (M.transfers j).Matches)
    (f : i.val.T.space) (hf : f ∈ i.val.T.adm) :
    i.val.D.blockSum ((M.families i (b i)).properSum elliptic) f =
      j.val.D.blockSum ((M.families j (b j)).properSum elliptic) (lift f) := by
  have hs := ((coefficientInduction M).2 hM).2 b hb |>.1
  have si := ((hs i).2 elliptic).1
  have sj := ((hs j).2 elliptic).1
  choose g hg using fun e => (hi e).1.1 f
  choose g' hg' using fun e => (hj e).1.1 (lift f)
  rw [(properExpansion _ elliptic si.2.1 si.2.2).2.2.2 hi f g hg,
    (properExpansion _ elliptic sj.2.1 sj.2.2).2.2.2 hj (lift f) g' hg']
  apply finsum_eq_of_bijective P.index P.index.bijective
  intro e
  exact congrArg₂ (· * ·) (congrArg (fun a : ℚ => (a : ℂ)) (P.weight e))
    (P.lower hb hf e (hg e) (hg' (P.index e)))

end ProperTransport
end Langlands.Stabilization.Geometric.Descent
