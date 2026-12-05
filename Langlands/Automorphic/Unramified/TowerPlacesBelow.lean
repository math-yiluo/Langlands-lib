import Langlands.Automorphic.Unramified.UniquePlaceLocalStep
import Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower
import Langlands.Global.AdelicFunctoriality.Inclusion

/-!
# Places of the levels of a prime cyclic tower below a place of the top

For a prime cyclic tower `T` of `K/F` and a finite place `w` of `K`, the place of the level `i`
below `w` is `w ∩ T.level i`. If `w` is the only place of `K` above `v = w ∩ F`, then at every
step of the tower the place of the upper level is the only place above the place of the lower
level. Each step then gives a cyclic prime-degree step of `p`-adic fields whose base and top
are the completions of the two levels at these places (`UniquePlaceLocalStep`).
-/

noncomputable section

universe uF uK

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped NumberField

namespace Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower

open IsDedekindDomain Langlands.Global Langlands.Global.AdelicFunctoriality
  Langlands.Global.CompletionPadic

variable {F : Type uF} {K : Type uK} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] (T : PrimeCyclicBaseChangeTower F K)

/-- The adjacent levels with their inclusion algebra form a scalar tower under `K`. -/
theorem stepAlgebra_isScalarTower (i : Fin T.length) :
    letI := T.stepAlgebra i
    IsScalarTower (T.level i.castSucc) (T.level i.succ) K := by
  letI := T.stepAlgebra i
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The place of the level `i` below a finite place `w` of `K`. -/
def placeBelow (w : FinitePlace K) (i : Fin (T.length + 1)) : FinitePlace (T.level i) :=
  w.under (𝓞 (T.level i))

/-- The place below `w` at the upper level of a step lies over the place below `w` at the
lower level. -/
theorem placeBelow_liesOver (w : FinitePlace K) (i : Fin T.length) :
    letI := T.stepAlgebra i
    (T.placeBelow w i.succ).asIdeal.LiesOver (T.placeBelow w i.castSucc).asIdeal := by
  letI := T.stepAlgebra i
  haveI := T.stepAlgebra_isScalarTower i
  refine ⟨?_⟩
  change w.asIdeal.under (𝓞 (T.level i.castSucc)) =
    (w.asIdeal.under (𝓞 (T.level i.succ))).under (𝓞 (T.level i.castSucc))
  rw [Ideal.under_under]

/-- The levels `F → T.level i → T.level (i + 1)` form a scalar tower for the inclusion
algebra of the step. -/
theorem stepAlgebra_isScalarTower_base (i : Fin T.length) :
    letI := T.stepAlgebra i
    IsScalarTower F (T.level i.castSucc) (T.level i.succ) := by
  letI := T.stepAlgebra i
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The place of `F` below the place below `w` at any level is the place of `F` below `w`. -/
theorem placeBelow_under (w : FinitePlace K) (i : Fin (T.length + 1)) :
    (T.placeBelow w i).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 (T.level i)) w.asIdeal)

/-- The residue characteristic of the place below `w` at any level is that of `w`. -/
theorem residuePrime_placeBelow (w : FinitePlace K) (i : Fin (T.length + 1)) :
    residuePrime (T.placeBelow w i) = residuePrime w :=
  haveI : w.asIdeal.LiesOver (T.placeBelow w i).asIdeal := Ideal.over_under w.asIdeal
  (residuePrime_eq (T.placeBelow w i) w).symm

/-- If `w` is the only place of `K` above `v`, then at every step of the tower the place
below `w` at the upper level is the only place above the place below `w` at the lower
level. -/
theorem placeBelow_unique (v : FinitePlace F) (w : FinitePlacesAbove K v)
    (hw : ∀ w' : FinitePlacesAbove K v, w' = w) (i : Fin T.length) :
    letI := T.stepAlgebra i
    ∀ w' : FinitePlacesAbove (T.level i.succ) (T.placeBelow w.1 i.castSucc),
      w' = ⟨T.placeBelow w.1 i.succ, T.placeBelow_liesOver w.1 i⟩ := by
  letI := T.stepAlgebra i
  haveI := T.stepAlgebra_isScalarTower i
  haveI := T.stepAlgebra_isScalarTower_base i
  intro w'
  obtain ⟨W, hW⟩ := exists_place_above (L := K) w'.1
  have hw'W : w'.1 = W.under (𝓞 (T.level i.succ)) :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (P := W.asIdeal) (p := w'.1.asIdeal))
  have hWv : W.asIdeal.LiesOver v.asIdeal := by
    refine ⟨?_⟩
    have h1 : v = w.1.under (𝓞 F) := (finitePlacesAbove_under v w).symm
    have h2 : (T.placeBelow w.1 i.castSucc) = w'.1.under (𝓞 (T.level i.castSucc)) :=
      HeightOneSpectrum.ext (Ideal.LiesOver.over (P := w'.1.asIdeal)
        (p := (T.placeBelow w.1 i.castSucc).asIdeal))
    have h3 : (w'.1.under (𝓞 (T.level i.castSucc))).under (𝓞 F) = w'.1.under (𝓞 F) :=
      HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 (T.level i.castSucc))
        w'.1.asIdeal)
    have h4 : (W.under (𝓞 (T.level i.succ))).under (𝓞 F) = W.under (𝓞 F) :=
      HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 (T.level i.succ))
        W.asIdeal)
    have key : v = W.under (𝓞 F) := by
      rw [h1, ← T.placeBelow_under w.1 i.castSucc, h2, h3, hw'W, h4]
    exact congrArg HeightOneSpectrum.asIdeal key
  have hWw : W = w.1 := congrArg Subtype.val (hw ⟨W, hWv⟩)
  apply Subtype.ext
  change w'.1 = w.1.under (𝓞 (T.level i.succ))
  rw [hw'W, hWw]

/-- At the bottom, the place below `w` is the pullback of `v` along `T.bottomEquiv`. -/
theorem placeBelow_zero (v : FinitePlace F) (w : FinitePlacesAbove K v) :
    T.placeBelow w.1 0 = finitePlaceEquiv T.bottomEquiv.toRingEquiv v := by
  have hv : v = w.1.under (𝓞 F) := (finitePlacesAbove_under v w).symm
  conv_rhs => rw [hv]
  apply HeightOneSpectrum.ext
  ext x
  change algebraMap (𝓞 (T.level 0)) (𝓞 K) x ∈ w.1.asIdeal ↔
    algebraMap (𝓞 F) (𝓞 K) (NumberField.RingOfIntegers.mapRingEquiv T.bottomEquiv.toRingEquiv x) ∈
      w.1.asIdeal
  have hx : algebraMap (𝓞 (T.level 0)) (𝓞 K) x =
      algebraMap (𝓞 F) (𝓞 K) (NumberField.RingOfIntegers.mapRingEquiv T.bottomEquiv.toRingEquiv x) := by
    apply NumberField.RingOfIntegers.ext
    change ((x : T.level 0) : K) = algebraMap F K (T.bottomEquiv (x : T.level 0))
    have h := T.bottomEquiv.symm.commutes (T.bottomEquiv (x : T.level 0))
    rw [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.symm_apply_apply] at h
    conv_lhs => rw [h]
    rfl
  rw [hx]

/-- At the top, the place below `w` is the pullback of `w` along `T.topEquiv`. -/
theorem placeBelow_last (w : FinitePlace K) :
    T.placeBelow w (Fin.last T.length) = finitePlaceEquiv T.topEquiv.toRingEquiv w := by
  apply HeightOneSpectrum.ext
  ext x
  change algebraMap (𝓞 (T.level (Fin.last T.length))) (𝓞 K) x ∈ w.asIdeal ↔
    NumberField.RingOfIntegers.mapRingEquiv T.topEquiv.toRingEquiv x ∈ w.asIdeal
  have hx : algebraMap (𝓞 (T.level (Fin.last T.length))) (𝓞 K) x =
      NumberField.RingOfIntegers.mapRingEquiv T.topEquiv.toRingEquiv x := by
    apply NumberField.RingOfIntegers.ext
    rfl
  rw [hx]

/-- The completion of the level `i` at the place below `w`, packaged over a prime `p` equal
to the residue characteristic of `w`. -/
abbrev levelField (w : FinitePlace K) {p : ℕ} [Fact p.Prime] (hp : residuePrime w = p)
    (i : Fin (T.length + 1)) : PadicField.{uK} p :=
  padicFieldAt (T.placeBelow w i) ((T.residuePrime_placeBelow w i).trans hp)

/-- The local cyclic prime-degree step of the `i`-th step of the tower at the places below the
only place `w` of `K` above `v`: base `T.levelField w hp i.castSucc`, top
`T.levelField w hp i.succ`, embedding the completion map. -/
def localStep (v : FinitePlace F) (w : FinitePlacesAbove K v)
    (hw : ∀ w' : FinitePlacesAbove K v, w' = w) {p : ℕ} [Fact p.Prime]
    (hp : residuePrime w.1 = p) (i : Fin T.length) :
    Henniart.Numerical.CyclicPrimeStep.{uK} p :=
  letI := T.stepAlgebra i
  haveI := (T.primeCyclic_step i).1
  uniquePlaceStep (T.primeCyclic_step i).2.2 (T.placeBelow w.1 i.castSucc)
    ⟨T.placeBelow w.1 i.succ, T.placeBelow_liesOver w.1 i⟩ (T.placeBelow_unique v w hw i)
    ((T.residuePrime_placeBelow w.1 _).trans hp) ((T.residuePrime_placeBelow w.1 _).trans hp)

theorem localStep_base (v : FinitePlace F) (w : FinitePlacesAbove K v)
    (hw : ∀ w' : FinitePlacesAbove K v, w' = w) {p : ℕ} [Fact p.Prime]
    (hp : residuePrime w.1 = p) (i : Fin T.length) :
    (T.localStep v w hw hp i).base = T.levelField w.1 hp i.castSucc :=
  rfl

theorem localStep_top (v : FinitePlace F) (w : FinitePlacesAbove K v)
    (hw : ∀ w' : FinitePlacesAbove K v, w' = w) {p : ℕ} [Fact p.Prime]
    (hp : residuePrime w.1 = p) (i : Fin T.length) :
    (T.localStep v w hw hp i).top = T.levelField w.1 hp i.succ :=
  rfl

/-- The degree of the local step is the degree of the step of the tower. -/
theorem localStep_degree (v : FinitePlace F) (w : FinitePlacesAbove K v)
    (hw : ∀ w' : FinitePlacesAbove K v, w' = w) {p : ℕ} [Fact p.Prime]
    (hp : residuePrime w.1 = p) (i : Fin T.length) :
    letI := T.stepAlgebra i
    Module.finrank (T.level i.castSucc) (T.level i.succ) = (T.localStep v w hw hp i).degree := by
  letI := T.stepAlgebra i
  haveI := (T.primeCyclic_step i).1
  exact (uniquePlaceStep_degree (T.primeCyclic_step i).2.2 (T.placeBelow w.1 i.castSucc)
    ⟨T.placeBelow w.1 i.succ, T.placeBelow_liesOver w.1 i⟩ (T.placeBelow_unique v w hw i)
    ((T.residuePrime_placeBelow w.1 _).trans hp)
    ((T.residuePrime_placeBelow w.1 _).trans hp)).symm

end Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower
