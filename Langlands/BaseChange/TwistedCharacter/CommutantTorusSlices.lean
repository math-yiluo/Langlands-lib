import Langlands.BaseChange.TwistedCharacter.CyclicFixedAlgebraTori
import Langlands.BaseChange.TwistedCharacter.TwistedSliceCentralizer
import Langlands.BaseChange.TwistedCharacter.OrdinarySliceIntegralDescent
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftGermTransfer
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleOrbitalConvergence

/-! # Power-shifted slice points in a common torus of a commutant

Let `y ∈ GL_n(F)` be semisimple over a nonarchimedean local field `F` of characteristic zero,
with commutant `O[y] ≅ ∏ᵢ M_{dᵢ}(Kᵢ)`, and let fields `Tᵢ` of degree `dᵢ` over `Kᵢ` embed in the
factors, with `κ ∈ ∏ᵢ Tᵢ` mapping to `y`. For `a ∈ ∏ᵢ Tᵢ` let `u ∈ O[y]ˣ` be the unit with
`u - 1` the image of the power shift `(1 + a)^l - 1`.

* `orbitalIntegralConverges_of_powerShift`: the orbital integrals of `u - 1` in `O[y]` converge
  for every quotient measure that is finite on compact sets, since `u - 1` lies in the image of
  the reduced algebra `∏ᵢ Tᵢ`.
* `eventually_isRegularSemisimple_powerShift`: for `a` near zero whose coordinates generate the
  `Tᵢ`, the matrix `u y` is regular semisimple. Near the identity every matrix commuting with
  `u y` lies in `O[y]` and commutes with `u`; if the power shift does not change the units
  commuting with the image of `a`, it commutes with the image of `a` and so lies in the image of
  `∏ᵢ Tᵢ`. -/

noncomputable section

open scoped TensorProduct
open Module Langlands.Algebra Topology Filter MeasureTheory
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.QuotientIntegration
  Langlands.TraceFormula

namespace Langlands.BaseChange

universe v

section Equiv

variable {F : Type*} [Field F] {n : ℕ}

/-- The fixed algebra of conjugation by `y` is the commutant of `y`. -/
def commutantFixedCentralizerEquiv (y : GeneralLinear n F) :
    adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y) ≃ₐ[F]
      Subalgebra.centralizer F {y.val} :=
  Subalgebra.equivOfEq _ _ (ordinaryFixedAlgebra_eq_centralizer y)

@[simp] theorem commutantFixedCentralizerEquiv_val (y : GeneralLinear n F)
    (X : adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y)) :
    ((commutantFixedCentralizerEquiv y X : Subalgebra.centralizer F {y.val}) :
      Matrix (Fin n) (Fin n) F) = X :=
  rfl

@[simp] theorem commutantFixedCentralizerEquiv_symm_val (y : GeneralLinear n F)
    (X : Subalgebra.centralizer F {y.val}) :
    (((commutantFixedCentralizerEquiv y).symm X :
      adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y)) :
        Matrix (Fin n) (Fin n) F) = X :=
  rfl

end Equiv

section Slices

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type v} [∀ i, Field (K i)]
  [∀ i, Algebra F (K i)] [∀ i, FiniteDimensional F (K i)] [∀ i, TopologicalSpace (K i)]
  [∀ i, IsModuleTopology F (K i)] {d : ι → ℕ}
  {T : ι → Type v} [∀ i, Field (T i)] [∀ i, Algebra (K i) (T i)] [∀ i, Algebra F (T i)]
  [∀ i, IsScalarTower F (K i) (T i)] [∀ i, FiniteDimensional (K i) (T i)]
  [∀ i, TopologicalSpace (T i)] [∀ i, IsModuleTopology (K i) (T i)]

local notation "O[" y "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [Fintype ι] [DecidableEq ι] [∀ i, FiniteDimensional F (K i)] [∀ i, TopologicalSpace (K i)]
  [∀ i, IsModuleTopology F (K i)] [∀ i, FiniteDimensional (K i) (T i)]
  [∀ i, TopologicalSpace (T i)] [∀ i, IsModuleTopology (K i) (T i)] in
/-- The power shift of the image of `a` is the image of the power shift of `a`. -/
theorem powerShift_commonSubfieldToMatrix
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) (l : ℕ) (a : ∀ i, T i) :
    powerShift (fun _ : ι => l) (piTorusEmbedding ιM a) =
      commonSubfieldToMatrix (F := F) ιM ((1 + a) ^ l - 1) := by
  funext i
  change (1 + ιM i (a i)) ^ l - 1 = ιM i (((1 + a) ^ l - 1) i)
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, map_sub, map_pow, map_add,
    map_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [Fintype ι] [DecidableEq ι] [∀ i, FiniteDimensional F (K i)] [∀ i, TopologicalSpace (K i)]
  [∀ i, IsModuleTopology F (K i)] [∀ i, FiniteDimensional (K i) (T i)]
  [∀ i, TopologicalSpace (T i)] [∀ i, IsModuleTopology (K i) (T i)] in
/-- A unit whose difference from `1` is the image of a power shift is the image of the power
`(1 + a)^l`. -/
theorem val_eq_of_powerShift (y : GeneralLinear n F)
    (eA : Subalgebra.centralizer F {y.val} ≃ₐ[F] MatrixProduct K d)
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) (l : ℕ) (a : ∀ i, T i)
    (uA : (O[y])ˣ)
    (hu : ((commutantFixedCentralizerEquiv y).trans eA) ((uA : O[y]) - 1) =
      powerShift (fun _ : ι => l) (piTorusEmbedding ιM a)) :
    (uA : O[y]) = ((commutantFixedCentralizerEquiv y).trans eA).symm
      (commonSubfieldToMatrix (F := F) ιM ((1 + a) ^ l)) := by
  set e := (commutantFixedCentralizerEquiv y).trans eA
  have h1 : (uA : O[y]) - 1 = e.symm (commonSubfieldToMatrix (F := F) ιM ((1 + a) ^ l - 1)) := by
    rw [← powerShift_commonSubfieldToMatrix, ← hu, AlgEquiv.symm_apply_apply]
  rw [map_sub, map_one, map_sub, map_one] at h1
  exact sub_left_injective h1

omit [Fintype ι] [DecidableEq ι] [∀ i, FiniteDimensional F (K i)] [∀ i, TopologicalSpace (K i)]
  [∀ i, IsModuleTopology F (K i)] [∀ i, FiniteDimensional (K i) (T i)] [∀ i, TopologicalSpace (T i)]
  [∀ i, IsModuleTopology (K i) (T i)] in
/-- **Convergence at power-shifted slice points.** If `u - 1` is the image of the power shift of
some `a ∈ ∏ᵢ Tᵢ`, the orbital integrals of `u - 1` in the commutant `O[y]` converge for every
quotient measure that is finite on compact sets. -/
theorem orbitalIntegralConverges_of_powerShift [∀ i, NeZero (d i)] (y : GeneralLinear n F)
    (eA : Subalgebra.centralizer F {y.val} ≃ₐ[F] MatrixProduct K d)
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) (l : ℕ) (a : ∀ i, T i)
    (uA : (O[y])ˣ)
    (hu : ((commutantFixedCentralizerEquiv y).trans eA) ((uA : O[y]) - 1) =
      powerShift (fun _ : ι => l) (piTorusEmbedding ιM a))
    [MeasurableSpace (LeftQuotient (conjugationCentralizer ((uA : O[y]) - 1)))]
    [BorelSpace (LeftQuotient (conjugationCentralizer ((uA : O[y]) - 1)))]
    (ν : Measure (LeftQuotient (conjugationCentralizer ((uA : O[y]) - 1))))
    [IsFiniteMeasureOnCompacts ν] :
    OrbitalIntegralConverges ((uA : O[y]) - 1) ν := by
  classical
  set e := (commutantFixedCentralizerEquiv y).trans eA
  let f : (∀ i, T i) →ₐ[F] O[y] := e.symm.toAlgHom.comp (commonSubfieldToMatrix (F := F) ιM)
  have hinj : Function.Injective f :=
    e.symm.injective.comp fun s t hst => funext fun i => (ιM i).toRingHom.injective (congrFun hst i)
  let C : Subalgebra F (O[y]) := f.range
  have : IsReduced C :=
    isReduced_of_injective ((AlgEquiv.ofInjective f hinj).symm : C →+* ∀ i, T i)
      (AlgEquiv.ofInjective f hinj).symm.injective
  have hmem : (uA : O[y]) - 1 ∈ C := by
    refine ⟨(1 + a) ^ l - 1, ?_⟩
    change e.symm (commonSubfieldToMatrix (F := F) ιM ((1 + a) ^ l - 1)) = _
    rw [← powerShift_commonSubfieldToMatrix, ← hu, AlgEquiv.symm_apply_apply]
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have : IsModuleTopology F (O[y]) :=
    HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (O[y]))
  have : FiniteDimensional F (O[y]) :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (O[y]))
  have : IsTopologicalRing (O[y]) := inferInstanceAs (IsTopologicalRing (O[y]).toSubring)
  exact semisimpleOrbitalConvergence F (O[y]) C ⟨(uA : O[y]) - 1, hmem⟩ ν

omit [DecidableEq ι] in
/-- **Regularity at power-shifted slice points.** Let `y` be semisimple, let `κ ∈ ∏ᵢ Tᵢ` map to
`y`, `[Tᵢ : Kᵢ] = dᵢ`, and let `N` be a neighborhood of zero in `∏ᵢ M_{dᵢ}(Kᵢ)` on which the power
shift `Y ↦ (1 + Y)^l - 1` does not change the commuting units. For `a` near zero whose
coordinates generate the `Tᵢ` over the `Kᵢ`, every unit `u ∈ O[y]ˣ` with `u - 1` the image of the
power shift of `a` gives a regular semisimple `u y`. -/
theorem eventually_isRegularSemisimple_powerShift [∀ i, NeZero (d i)] (y : GeneralLinear n F)
    (hy : Module.End.IsSemisimple y.val.toLin')
    (eA : Subalgebra.centralizer F {y.val} ≃ₐ[F] MatrixProduct K d)
    (hT : ∀ i, finrank (K i) (T i) = d i)
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) (κ : ∀ i, T i)
    (hκ : eA.symm (commonSubfieldToMatrix (F := F) ιM κ) = centralizerElement y.val)
    (l : ℕ) {N : Set (MatrixProduct K d)} (hN : N ∈ 𝓝 0)
    (hNc : ∀ Y ∈ N, ∀ γ : (MatrixProduct K d)ˣ, Commute (γ : MatrixProduct K d) Y ↔
      Commute (γ : MatrixProduct K d) (powerShift (fun _ : ι => l) Y)) :
    ∀ᶠ a in 𝓝 (0 : ∀ i, T i), (∀ i, Algebra.adjoin (K i) {a i} = ⊤) →
      ∀ uA : (O[y])ˣ,
        ((commutantFixedCentralizerEquiv y).trans eA) ((uA : O[y]) - 1) =
          powerShift (fun _ : ι => l) (piTorusEmbedding ιM a) →
        JacquetLanglands.IsRegularSemisimple (Units.map (O[y]).val.toMonoidHom uA * y) := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : ∀ i, CharZero (K i) := fun i =>
    charZero_of_injective_algebraMap (algebraMap F (K i)).injective
  have : ∀ i, IsTopologicalRing (K i) := fun i => IsModuleTopology.isTopologicalRing F (K i)
  have : ∀ i, Algebra.IsSeparable (K i) (T i) := fun i => inferInstance
  have : ∀ i, IsModuleTopology (K i) (Matrix (Fin (d i)) (Fin (d i)) (K i)) := fun i =>
    inferInstanceAs (IsModuleTopology (K i) (Fin (d i) → Fin (d i) → K i))
  have : ∀ i, IsModuleTopology F (Matrix (Fin (d i)) (Fin (d i)) (K i)) := fun i =>
    inferInstanceAs (IsModuleTopology F (Fin (d i) → Fin (d i) → K i))
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have : IsModuleTopology F (O[y]) :=
    HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (O[y]))
  set e := (commutantFixedCentralizerEquiv y).trans eA
  -- the slice neighborhood of the commutant
  have hN1 : HasSemisimpleCyclicNorm (1 : F ≃ₐ[F] F) 1 y := by
    unfold HasSemisimpleCyclicNorm
    rwa [cyclicNorm_one_one]
  have hδ := isSemisimple_twistedAdjoint_of_cyclicNorm isCyclicAlgebra_one y hN1
  obtain ⟨V, hV, hV0, hVc⟩ := exists_twistedSliceCommutant (K := F) (E := F)
    (1 : F ≃ₐ[F] F) y hδ
  -- continuity of the power-shifted slice points
  have hjA : Continuous (piTorusEmbedding ιM) := continuous_piTorusEmbedding ιM
  have hes : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hps : Continuous fun a : ∀ i, T i =>
      powerShift (fun _ : ι => l) (piTorusEmbedding ιM a) :=
    continuous_pi fun i =>
      ((continuous_const.add ((continuous_apply i).comp hjA)).pow _).sub continuous_const
  have h0 : powerShift (fun _ : ι => l) (piTorusEmbedding ιM (0 : ∀ i, T i)) = 0 := by
    funext i
    simp [powerShift]
  have hev1 : ∀ᶠ a in 𝓝 (0 : ∀ i, T i),
      e.symm (powerShift (fun _ : ι => l) (piTorusEmbedding ιM a)) ∈ V := by
    have h := (hes.comp hps).continuousAt (x := 0)
    rw [ContinuousAt, Function.comp_apply, h0, map_zero] at h
    exact h (hV.mem_nhds hV0)
  have hev2 : ∀ᶠ a in 𝓝 (0 : ∀ i, T i), piTorusEmbedding ιM a ∈ N := by
    have h := hjA.continuousAt (x := 0)
    rw [ContinuousAt, map_zero] at h
    exact h hN
  filter_upwards [hev1, hev2] with a ha1 ha2 hgen uA hu
  have huV : (uA : O[y]) - 1 ∈ V := by
    rw [← hu, AlgEquiv.symm_apply_apply] at ha1
    exact ha1
  have huval := val_eq_of_powerShift y eA ιM l a uA hu
  have hγ : (Units.map (O[y]).val.toMonoidHom uA * y).val =
      ((eA.symm (commonSubfieldToMatrix (F := F) ιM ((1 + a) ^ l * κ)) :
        Subalgebra.centralizer F {y.val}) : Matrix (Fin n) (Fin n) F) := by
    rw [map_mul, map_mul, Subalgebra.coe_mul, hκ]
    change ((uA : O[y]) : Matrix (Fin n) (Fin n) F) * y.val = _
    rw [huval]
    rfl
  refine isRegularSemisimple_of_commute_mem_range (x := y) eA ιM _ _ hγ fun M hM => ?_
  have hM' : M * (((uA : O[y]) : Matrix (Fin n) (Fin n) F) * y.val) =
      ((uA : O[y]) : Matrix (Fin n) (Fin n) F) * y.val * M.map (1 : F ≃ₐ[F] F) := by
    have h1 : M.map (1 : F ≃ₐ[F] F) = M := by
      ext i j
      rfl
    rw [h1]
    exact hM
  obtain ⟨hMO, hMu⟩ := hVc uA huV M hM'
  let M' : O[y] := ⟨M, hMO⟩
  have hc1 : Commute (e M') (powerShift (fun _ : ι => l) (piTorusEmbedding ιM a)) := by
    rw [← hu]
    have h : Commute M' ((uA : O[y]) - 1) :=
      Commute.sub_right (Subtype.ext hMu) (Commute.one_right _)
    exact h.map e
  have hc2 : Commute (e M') (commonSubfieldToMatrix (F := F) ιM a) :=
    commute_of_commute_powerShift (K := K) (fun γ => hNc _ ha2 γ) (e M') hc1
  obtain ⟨s, hs⟩ := mem_range_commonSubfieldToMatrix hT ιM hgen (e M') hc2
  refine ⟨s, ?_⟩
  have h : M' = e.symm (commonSubfieldToMatrix (F := F) ιM s) := by
    have hs' : commonSubfieldToMatrix (F := F) ιM s = e M' := hs
    rw [hs', AlgEquiv.symm_apply_apply]
  exact congrArg Subtype.val h

end Slices

end Langlands.BaseChange
