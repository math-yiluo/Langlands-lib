import Langlands.Automorphic.SupercuspidalComponentRepresentation
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport

/-!
# Supercuspidal local components at a degree-one place

Let `L/K` be number fields, `p` a finite place of `K` and `w` a place of `L` above `p` such that
the completed embedding `K_p → L_w` is bijective (for instance, `p` splits completely in `L`).
A local realization `A` of `GL_{r+1}` over `L` at `w` is supercuspidal exactly when it is
irreducible and its representation, pulled back to `GL_{r+1}(K_p)` entrywise along `K_p → L_w`,
satisfies the Jacquet-vanishing supercuspidality condition. Pullback along this map also
preserves and reflects irreducibility.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality IsDedekindDomain Automorphic
open scoped NumberField FiniteExtension

local instance splitPlaceSupercuspidalRationalAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance splitPlaceSupercuspidalContinuousAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance splitPlaceSupercuspidalSmoothAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance splitPlaceSupercuspidalFormsAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance splitPlaceSupercuspidalLocalSpaceAddCommGroup {F : Type*} [Field F]
    [NumberField F] {n : ℕ} {v : FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : FinitePlace K) (w : FinitePlacesAbove L p)

/-- At a degree-one place, the completed embedding as a homeomorphic field isomorphism. -/
def degreeOneCompletionRingEquiv
    (hw : Function.Bijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    p.adicCompletion K ≃+* w.1.adicCompletion L :=
  (degreeOneCompletionEquiv p w (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hw)).toRingEquiv

/-- Entrywise transport along the completed embedding at a degree-one place. -/
def degreeOneGeneralLinearEquiv (n : ℕ)
    (hw : Function.Bijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    GeneralLinear n (p.adicCompletion K) ≃ₜ* GeneralLinear n (w.1.adicCompletion L) :=
  GeneralLinear.fieldEquiv n (degreeOneCompletionRingEquiv p w hw)
    (degreeOneCompletionEquiv_bicontinuous p w
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hw)).1
    (degreeOneCompletionEquiv_bicontinuous p w
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hw)).2

theorem degreeOneGeneralLinearEquiv_toMonoidHom (n : ℕ)
    (hw : Function.Bijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    (degreeOneGeneralLinearEquiv p w n hw).toMonoidHom =
      Matrix.GeneralLinearGroup.map (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) := by
  ext g i j
  rfl

/-- **Supercuspidal local components at a degree-one place.** For number fields `L/K`, a finite
place `p` of `K` and a place `w` of `L` above `p` whose completed embedding
`K_p → L_w` is bijective, and every local realization `A` of `GL_{r+1}` over `L` at `w`:

* the pullback of `A` to `GL_{r+1}(K_p)` along `GL_{r+1}(K_p → L_w)` is irreducible exactly when
  `A` is irreducible;
* `A` is supercuspidal exactly when it is irreducible and this pullback satisfies
  `GeneralLinear.IsSupercuspidal` (admissibility and vanishing of all proper Jacquet modules). -/
def SplitPlaceSupercuspidalComponentStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : FinitePlace K) (w : FinitePlacesAbove L p),
    Function.Bijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) →
    ∀ (r : ℕ) (A : LocalRealization L (r + 1) w.1),
      (Representation.IsIrreducible (A.representation.comp (Matrix.GeneralLinearGroup.map
          (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))) ↔
        A.IsIrreducible) ∧
      (A.IsSupercuspidal ↔ A.IsIrreducible ∧
        GeneralLinear.IsSupercuspidal (A.representation.comp (Matrix.GeneralLinearGroup.map
          (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))))

section Pullback

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Pullback along `GL_n(K_p → L_w)` at a degree-one place preserves and reflects
irreducibility. -/
theorem isIrreducible_comp_degreeOne_iff (n : ℕ)
    (hw : Function.Bijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))
    (ρ : Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) V) :
    Representation.IsIrreducible (ρ.comp (Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))) ↔ ρ.IsIrreducible := by
  have h := isIrreducible_comp_continuousMulEquiv_iff ρ (degreeOneGeneralLinearEquiv p w n hw)
  rw [degreeOneGeneralLinearEquiv_toMonoidHom] at h
  exact h

/-- Pullback along `GL_n(K_p → L_w)` at a degree-one place preserves and reflects
Jacquet-vanishing supercuspidality. -/
theorem isSupercuspidal_comp_degreeOne_iff (n : ℕ)
    (hw : Function.Bijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))
    (ρ : Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) V) :
    GeneralLinear.IsSupercuspidal (ρ.comp (Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))) ↔
      GeneralLinear.IsSupercuspidal ρ := by
  have h := GeneralLinear.isSupercuspidal_comp_fieldEquiv_iff n
    (degreeOneCompletionRingEquiv p w hw)
    (degreeOneCompletionEquiv_bicontinuous p w
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hw)).1
    (degreeOneCompletionEquiv_bicontinuous p w
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hw)).2 ρ
  have hmap := degreeOneGeneralLinearEquiv_toMonoidHom p w n hw
  unfold degreeOneGeneralLinearEquiv at hmap
  rw [hmap] at h
  exact h

end Pullback

theorem splitPlaceSupercuspidalComponent :
    SplitPlaceSupercuspidalComponentStatement.{u, v} := by
  intro K L _ _ _ _ _ p w hw r A
  refine ⟨isIrreducible_comp_degreeOne_iff p w (r + 1) hw A.representation, ?_⟩
  rw [isSupercuspidal_comp_degreeOne_iff p w (r + 1) hw A.representation]
  exact LocalRealization.isSupercuspidal_iff_representation A

/-- At a place `w` above a place `p` at which `K_p ⊗_K L` is split with the cyclic shift, an
irreducible local realization whose pullback to `GL_{r+1}(K_p)` is supercuspidal is
supercuspidal. -/
theorem isSupercuspidal_of_cyclicShiftSplit (σ : L ≃ₐ[K] L) (l : ℕ)
    (hsplit : TraceFormula.IsCyclicShiftSplit K L (p.adicCompletion K) σ l) (r : ℕ)
    (A : LocalRealization L (r + 1) w.1) (hI : A.IsIrreducible)
    (hsc : GeneralLinear.IsSupercuspidal (A.representation.comp (Matrix.GeneralLinearGroup.map
      (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))))) :
    A.IsSupercuspidal :=
  ((splitPlaceSupercuspidalComponent K L p w
    (completionMap_bijective_of_cyclicShiftSplit p σ l hsplit w) r A).2).mpr ⟨hI, hsc⟩

end Langlands.BaseChange
