import Langlands.Endoscopy.Real.RealEllipticRealCone
import Langlands.Endoscopy.Real.RealEllipticWhittakerSum
import Langlands.Endoscopy.Real.RealEllipticFrameProof
import Langlands.Endoscopy.Real.RealEllipticAlignmentProof
import Langlands.Endoscopy.Real.RealEllipticCornerProof
import Langlands.Endoscopy.Real.RealEllipticKillingProof
import Langlands.Endoscopy.Real.RealEllipticSingularProof
import Langlands.Endoscopy.Real.RealEllipticTripleProof
import Langlands.Endoscopy.Real.RealEllipticConeProof
import Langlands.Endoscopy.Real.RealEllipticComplexificationProof
import Langlands.Endoscopy.Real.RealEllipticPairingProof
import Langlands.Endoscopy.Real.RealEllipticCompoundProof
import Langlands.Endoscopy.Real.RealEllipticKostantProof
import Langlands.Endoscopy.Real.RealEllipticWordProof
import Langlands.Endoscopy.Real.RealEllipticAxesProof
import Langlands.Endoscopy.Real.RealEllipticPositionProof
import Langlands.Endoscopy.Real.RealEllipticToralProof
import Langlands.Endoscopy.Real.RealEllipticFiltrationProof
import Langlands.Endoscopy.Real.RealEllipticPinningProof
import Langlands.Endoscopy.Real.RealEllipticKernelProof
import Langlands.Endoscopy.Real.RealEllipticDescentProof
import Langlands.Endoscopy.Real.RealEllipticVectorProof
import Langlands.Endoscopy.Real.RealEllipticWeylProof
import Langlands.Endoscopy.Real.RealEllipticSlicedProof
import Langlands.Endoscopy.Real.RealEllipticWeylSumProof
import Langlands.Endoscopy.Real.RealEllipticConnectedProof
import Langlands.Endoscopy.Real.RealEllipticDiscriminantProof
import Langlands.Endoscopy.Real.RealEllipticDenominatorProof
import Langlands.Endoscopy.Real.RealEllipticCrossProof

/-! # A common spin frame for all regular elliptic targets -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticFiltration EllipticKilling EllipticTriple EllipticPosition
  EllipticVector EllipticSpin EllipticWord EllipticSplitting EllipticToral EllipticCone
  EllipticDescent EllipticSingular EllipticExponential EllipticAxes EllipticCorner EllipticFrame
  EllipticKernel EllipticKostant EllipticBigCell EllipticAlignment
  EllipticSum EllipticExpansion EllipticWhittakerSum
open EllipticCohomology (includeCircle)

theorem vectorLemmas : EllipticVector.Lemmas.{0,0} :=
  ⟨realEllipticKostant, realEllipticSpin, realEllipticWord, realEllipticAxes,
    realEllipticPosition, realEllipticToral, realEllipticFiltration, realEllipticPinning,
    realEllipticKernel, realEllipticDescent, realEllipticVector⟩

theorem expansionLemmas : EllipticExpansion.Hypotheses :=
  ⟨realEllipticToral, realEllipticWeyl, realEllipticSliced, realEllipticWeylSum,
    realEllipticConnected, realEllipticDiscriminant, realEllipticDenominator, realEllipticCross⟩

variable {m : ℕ} [NeZero m] {s : PairSigns m} {d : ℝˣ} {R : ℂ} {e : Chart d s}
  {E : ComplexChart e} {w : Fin m → ℕ}

/-- A diagram-fixed source with trivial splitting class that serves simultaneously
for all regular target elements, all signs and all choices of Weyl sections. -/
def CommonFrame (R : ℂ) (E : ComplexChart e) (w : Fin m → ℕ)
    (D : Module.Dual ℂ (algebra m)) (g : Spin m) (q : cycles (diagram m)) : Prop :=
  let k : Fin m → ℝ := fun i => w i
  let b := stableWeight w - torusRho m
  Based (vector m) (embed m) simple (realSymmetry m).onSpin (diagramSymmetry m).onSpin R E k D g q ∧
  ∀ (t : PairSigns m) (f : Chart d t) (F : ComplexChart f) (δ : full m d) (u : CompactElliptic m),
    F.Realizes δ u → Function.Injective (eigenvalues (includeCircle m u)) →
    ∃ (f' : Chart d t) (F' : ComplexChart f'),
      F'.Realizes δ u ∧ E.transition F' ∈ EvenOrthogonal.special m (complexUnit d) ∧
      Nonempty (EllipticSum.Section t) ∧
      ∀ r : PairSigns m, Nonempty (EllipticSum.Section r) ∧
        b + EllipticCross.shift r = stableWeight w - EllipticCross.rho r ∧
        ∀ (c : EllipticSum.Section t) (c' : EllipticSum.Section r),
          Expansion E F' (scaled k) δ u c c' b

theorem commonFrame (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hr : R ^ 2 = d.val)
    (hreal : star R = if Even m then -R else R)
    (hl : RealCone (differential R E (fun i => (w i : ℝ)))) :
    s = alternating m ∧ ∃ (e' : Chart d s) (E' : ComplexChart e') (g : Spin m)
      (q : cycles (diagram m)), CommonFrame R E' w (differential R E (fun i => (w i : ℝ))) g q := by
  let k : Fin m → ℝ := fun i => w i
  have ha' : StrictAnti k := fun _ _ h => Nat.cast_lt.mpr (ha h)
  have hp' : ∀ i, 0 < k i := fun i => Nat.cast_pos.mpr (hp i)
  obtain ⟨hsgn,hal⟩ := EllipticAlignment.from_cone realEllipticFrame realEllipticAlignment
    realEllipticCorner realEllipticKilling realEllipticSingular realEllipticTriple realEllipticCone
    realEllipticExponential vectorLemmas (vectorData m) (actions m) (covers m) le_rfl
    (oppositeCover m) ha' hp' hr hreal hl.inCone
  obtain ⟨e',E',g,q,hg⟩ := based realEllipticKilling vectorLemmas (vectorData m) (actions m) ha' hp' hal
  refine ⟨hsgn,e',E',g,q,hg,?_⟩
  intro t f F δ u hδ hu
  obtain ⟨f',F',ht,hδ'⟩ := EllipticTransport.special_target E' F realEllipticComplexification hδ
  obtain ⟨ha'',hp''⟩ := scaled_order ha' hp'
  refine ⟨f',F',hδ',ht,exists_section realEllipticWeylSum t,fun r =>
    ⟨exists_section realEllipticWeylSum r,EllipticCross.restored ha hp r,?_⟩⟩
  intro c c'
  exact expansion E' F' expansionLemmas realEllipticPairing realEllipticCompound c c'
    (stableWeight w - torusRho m) rfl ha'' hp'' ht hδ' hu

end Langlands.Endoscopy.Real.EllipticClifford
