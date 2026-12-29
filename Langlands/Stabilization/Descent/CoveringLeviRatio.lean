import Langlands.Stabilization.Descent.CoveringLeviIndex
import Langlands.Stabilization.Descent.CentreLocalization
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # Relative modified Tamagawa numbers under a covering -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.LocalDuality MeasureTheory

namespace CoveringLeviRatio

/-- The character square for the dual centres of `G`, `M`, `G♭`, `M♭`.
The common kernel is presented by the omitted simple roots. -/
structure Square (F : Type) [Field F] where
  PG : Type
  PM : Type
  QG : Type
  QM : Type
  [ag : AddCommGroup PG]
  [am : AddCommGroup PM]
  [bg : AddCommGroup QG]
  [bm : AddCommGroup QM]
  [fg : Module.Finite ℤ PG]
  [fm : Module.Finite ℤ PM]
  [fgb : Module.Finite ℤ QG]
  [fmb : Module.Finite ℤ QM]
  ρG : Representation ℤ Gal(AlgebraicClosure F/F) PG
  ρM : Representation ℤ Gal(AlgebraicClosure F/F) PM
  σG : Representation ℤ Gal(AlgebraicClosure F/F) QG
  σM : Representation ℤ Gal(AlgebraicClosure F/F) QM
  og : IsOpen (ρG.ker : Set Gal(AlgebraicClosure F/F))
  om : IsOpen (ρM.ker : Set Gal(AlgebraicClosure F/F))
  ogb : IsOpen (σG.ker : Set Gal(AlgebraicClosure F/F))
  omb : IsOpen (σM.ker : Set Gal(AlgebraicClosure F/F))
  r : PM →ₗ[ℤ] PG
  s : QM →ₗ[ℤ] QG
  cG : QG →ₗ[ℤ] PG
  cM : QM →ₗ[ℤ] PM
  hr : ∀ g x, r (ρM g x) = ρG g (r x)
  hs : ∀ g x, s (σM g x) = σG g (s x)
  hg : ∀ g x, cG (σG g x) = ρG g (cG x)
  hm : ∀ g x, cM (σM g x) = ρM g (cM x)
  ontoR : Function.Surjective r
  ontoS : Function.Surjective s
  inj : Function.Injective cM
  comm : r ∘ₗ cM = cG ∘ₗ s
  ker : (LinearMap.ker s).map cM = LinearMap.ker r
  ι : Type
  [fin : Fintype ι]
  act : Gal(AlgebraicClosure F/F) →* Equiv.Perm ι
  k : (ι → ℤ) →ₗ[ℤ] PM
  injK : Function.Injective k
  rangeK : LinearMap.range k = LinearMap.ker r
  perm : ∀ g f, k (fun i => f ((act g).symm i)) = ρM g (k f)

attribute [instance] Square.ag Square.am Square.bg Square.bm Square.fg Square.fm
  Square.fgb Square.fmb Square.fin

namespace Square

variable {F : Type} [Field F] (X : Square F)

abbrev Λ := relativeLattice X.ρM X.ρG X.r X.hr
abbrev Λb := relativeLattice X.σM X.σG X.s X.hs
abbrev inclusion := (characterPullback X.σM X.ρM X.cM X.hm).dualMap

/-- Common real coordinates on the two relative split spaces. -/
def Realizes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L Lb : Submodule ℤ E) : Prop :=
  ∃ (j : X.Λ ≃ₗ[ℤ] L) (l : X.Λb ≃ₗ[ℤ] Lb),
    ∀ x : X.Λb, ∃ y : X.Λ, y.val = X.inclusion x.val ∧ (j y : E) = (l x : E)

end Square

/-- Absolute covolumes factor through a common relative measure. The
flat groups are products with the same auxiliary central torus. -/
def Measures (F : Type) [Field F] [NumberField F] (G M Gs Ms : ℝ) : Prop :=
  ∃ (X : Square F) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
    (L Lb : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
    (_ : DiscreteTopology Lb) (_ : IsZLattice ℝ Lb) (vG vM vGb vMb scale z : ℝ),
    X.Realizes L Lb ∧ vG ≠ 0 ∧ vGb ≠ 0 ∧ scale ≠ 0 ∧ z ≠ 0 ∧
    vM = vG * scale * ZLattice.covolume L ∧ vMb = vGb * scale * ZLattice.covolume Lb ∧
    G = (tauOne X.ρG X.og : ℝ) * vG⁻¹ ∧ M = (tauOne X.ρM X.om : ℝ) * vM⁻¹ ∧
    z * Gs = (tauOne X.σG X.ogb : ℝ) * vGb⁻¹ ∧ z * Ms = (tauOne X.σM X.omb : ℝ) * vMb⁻¹

end CoveringLeviRatio

open CoveringLeviRatio

/-- MW VII.4.4(7)–(11), with the two localization kernel comparisons
and the relative covolume identity in the same character square. -/
def CoveringLeviRatioStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ X : Square F,
      Nonempty (kerOne X.ρG X.og ≃+ kerOne X.ρM X.om) ∧
      Nonempty (kerOne X.σG X.ogb ≃+ kerOne X.σM X.omb) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (L Lb : Submodule ℤ E)
        [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology Lb] [IsZLattice ℝ Lb],
        X.Realizes L Lb → Lb ≤ L ∧
          ZLattice.covolume Lb / ZLattice.covolume L =
            (Nat.card (Components X.ρG) : ℝ) * Nat.card (Components X.σM) /
            (Nat.card (Components X.ρM) * (Nat.card (Components X.σG) : ℝ))) ∧
    ∀ G M Gs Ms, Measures F G M Gs Ms →
      G ≠ 0 ∧ M ≠ 0 ∧ Gs ≠ 0 ∧ Ms ≠ 0 ∧ G⁻¹ * M = Gs⁻¹ * Ms

end Langlands.Stabilization.Descent
