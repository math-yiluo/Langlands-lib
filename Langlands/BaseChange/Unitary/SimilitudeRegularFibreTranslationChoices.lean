import Langlands.BaseChange.Unitary.SimilitudeOrdinaryFibreTransport
import Langlands.BaseChange.Unitary.SimilitudeTwistedFibreTransport
import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.Unitary.SimilitudeTranslatedOrbitalIntegrals

/-!
# Choice of frames for translated regular similitude fibres

Translate the finite fibres along the original regular centralizer and keep the
norm frames on their translated representatives. The reference Haar measure is
transported along the equality of the base centralizers.
-/

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open Langlands.TraceFormula MeasureTheory Set

namespace Langlands.BaseChange.Unitary

noncomputable section

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2

namespace SimilitudeRegularFibreChoices

private def extendRepFrames {X : Type*} {m : ℕ} (rep : Fin m → X)
    {P : X → Type*} (a : ∀ i, P (rep i)) (fallback : ∀ x, P x) (x : X) : P x := by
  classical
  exact if h : ∃ i, rep i = x then h.choose_spec ▸ a h.choose else fallback x

private theorem extendRepFrames_rep {X : Type*} {m : ℕ} {rep : Fin m → X}
    (hr : Function.Injective rep) {P : X → Type*} (a : ∀ i, P (rep i))
    (fallback : ∀ x, P x) (i : Fin m) : extendRepFrames rep a fallback (rep i) = a i := by
  have h : ∃ j, rep j = rep i := ⟨i, rfl⟩
  rw [extendRepFrames, dite_eq_left h]
  have aux (j : Fin m) (hj : rep j = rep i) : (hj ▸ a j) = a i := by
    have hji := hr hj
    subst j
    rfl
  exact aux h.choose h.choose_spec

private theorem rep_injective {G : Type*} [Group G] {θ : G →* G} {X : Set G}
    (r : ConjugacyRepresentatives θ X) : Function.Injective r.rep := by
  intro i j h
  apply r.distinct i j
  refine ⟨1, Subgroup.mem_top _, ?_⟩
  rw [h, inv_one, one_mul, map_one, mul_one]

variable {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) (a : SimilitudeRegularFibreChoices D γ)

/-- The parameter translated by the degree power of a base centralizer point,
viewed as an element of that centralizer. -/
def translatedParameter (u : D.base.centralizer γ) : D.base.centralizer γ :=
  u ^ D.degree * ⟨γ, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl γ)⟩

omit [NeZero n] in
@[simp] theorem translatedParameter_val (u : D.base.centralizer γ) :
    (translatedParameter u).val = u.val ^ D.degree * γ := rfl

theorem translatedParameter_centralizer (hγ : D.base.IsRegularSemisimple γ) (u : D.base.centralizer γ)
    (hη : D.base.IsRegularSemisimple (translatedParameter u).val) :
    D.base.centralizer γ = D.base.centralizer (translatedParameter u).val :=
  D.base.centralizer_eq_of_commute_regular hγ hη
    (Subgroup.mem_centralizer_singleton_iff.mp (translatedParameter u).property).symm

private def translatedOrdinary (u : D.base.centralizer γ)
    (hη : D.base.IsRegularSemisimple (translatedParameter u).val) :=
  D.base.transportOrdinaryRepresentatives hγ (translatedParameter u) hη a.ordinary
    (fun i => a.ordinaryFrame (a.ordinary.rep i))

private def translatedTwisted (u : D.base.centralizer γ)
    (hη : D.base.IsRegularSemisimple (translatedParameter u).val) :=
  D.transportTwistedRepresentatives hγ u hη a.twisted (fun i => a.twistedFrame (a.twisted.rep i))

set_option maxHeartbeats 800000 in
/-- Carry the fixed frames and the reference Haar measure to the translated
regular parameter. -/
def translate (u : D.base.centralizer γ) (hη : D.base.IsRegularSemisimple (translatedParameter u).val) :
    SimilitudeRegularFibreChoices D (translatedParameter u).val where
  ordinary := translatedOrdinary hγ a u hη
  twisted := translatedTwisted hγ a u hη
  reference := a.reference.map (subgroupContinuousMulEquivOfEq (translatedParameter_centralizer hγ u hη))
  referenceHaar :=
    let := a.referenceHaar
    (subgroupContinuousMulEquivOfEq (translatedParameter_centralizer hγ u hη)).isHaarMeasure_map a.reference
  ordinaryFrame := extendRepFrames (translatedOrdinary hγ a u hη).rep
    (fun i => ⟨(a.ordinaryFrame (a.ordinary.rep i)).val,
      (D.base.stableConjugateInCentralizer_matrixUnit hγ (a.ordinary.rep i)
        (a.ordinaryFrame (a.ordinary.rep i)) (translatedParameter u)).symm⟩)
    (fun y => ⟨y.property.2.choose, y.property.2.choose_spec⟩)
  twistedFrame := extendRepFrames (translatedTwisted hγ a u hη).rep
    (fun i => ⟨(a.twistedFrame (a.twisted.rep i)).val,
      D.translateNormRepresentative_frame hγ (a.twisted.rep i) (a.twistedFrame (a.twisted.rep i)) u⟩)
    (fun z => ⟨z.property.2.choose, z.property.2.choose_spec⟩)

@[simp] theorem translate_ordinaryFrame (u : D.base.centralizer γ)
    (hη : D.base.IsRegularSemisimple (translatedParameter u).val) (i : Fin a.ordinary.count) :
    let b := a.translate hγ u hη
    (b.ordinaryFrame (b.ordinary.rep i)).val = (a.ordinaryFrame (a.ordinary.rep i)).val := by
  dsimp only [translate]
  exact congrArg Subtype.val
    (extendRepFrames_rep (rep_injective (translatedOrdinary hγ a u hη))
      (P := fun y => {h : D.base.H // MulAut.conj h
        (D.base.matrixUnit (translatedParameter u).val) = D.base.matrixUnit y.val}) _ _ i)

@[simp] theorem translate_twistedFrame (u : D.base.centralizer γ)
    (hη : D.base.IsRegularSemisimple (translatedParameter u).val) (i : Fin a.twisted.count) :
    let b := a.translate hγ u hη
    (b.twistedFrame (b.twisted.rep i)).val = (a.twistedFrame (a.twisted.rep i)).val := by
  dsimp only [translate]
  exact congrArg Subtype.val
    (extendRepFrames_rep (rep_injective (translatedTwisted hγ a u hη))
      (P := fun z => {h : D.upper.H // MulAut.conj h
        (D.upper.matrixUnit (D.baseChange (translatedParameter u).val)) =
          D.upper.matrixUnit (D.norm z.val)}) _ _ i)

end SimilitudeRegularFibreChoices

end

end Langlands.BaseChange.Unitary
