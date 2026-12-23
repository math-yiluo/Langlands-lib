import Langlands.Endoscopy.LieGlobal.NonstandardReversal
import Langlands.Endoscopy.Nonstandard.TripleClassesProof
import Langlands.Endoscopy.Weighted.UnipotentLieCoordinates

/-! # Inverting a nonstandard triple with its regular classes and kernel data -/

noncomputable section
namespace Langlands.Endoscopy.LieGlobal

open Weighted Nonstandard LieKernel HarmonicAnalysis MeasureTheory
open Langlands.Ngo.Nonstandard
open scoped LieKernel.Instances

namespace Reversal

private theorem lines {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {e : V ≃ₗ[ℚ] W} {s : Set V} {t : Set W} (h : CarriesLines e s t) :
    CarriesLines e.symm t s := by
  unfold CarriesLines at *
  have he := congrArg (Set.image (Submodule.map e.symm.toLinearMap)) h.symm
  simpa only [Set.image_image, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using he

/-- Invert the two rational maps and transpose the pairing identity. -/
def inverseIsogeny {A B : BasedDatum} (j : Isogeny A B) : Isogeny B A where
  pull := j.pull.symm
  push := j.push.symm
  transpose x y := by
    simpa only [LinearEquiv.apply_symm_apply] using
      (j.transpose (j.pull.symm x) (j.push.symm y)).symm
  roots := lines j.roots
  simpleRoots := lines j.simpleRoots
  coroots := lines j.coroots
  simpleCoroots := lines j.simpleCoroots

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A B : DiagramPinned F K}

/-- Exchange the two rational chambers and use reciprocal root and coroot scales. -/
def inverse (T : LeviTriple A B) : LeviTriple B A where
  first := T.second
  second := T.first
  chamber₁ := T.chamber₂
  chamber₂ := T.chamber₁
  j := inverseIsogeny T.j
  galois σ := by
    obtain ⟨ha, hb, hx, hy⟩ := T.galois σ
    refine ⟨hb, ha, fun x => ?_, fun y => ?_⟩
    · simpa only [inverseIsogeny, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using
        congrArg T.j.pull.symm (hx (T.j.pull.symm x)).symm
    · simpa only [inverseIsogeny, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using
        congrArg T.j.push.symm (hy (T.j.push.symm y)).symm
  τ := T.τ.symm
  b i := (T.b (T.τ.symm i))⁻¹
  positive i := by simpa only [Equiv.apply_symm_apply] using (T.positive (T.τ.symm i)).symm
  simple i := by simpa only [Equiv.apply_symm_apply] using (T.simple (T.τ.symm i)).symm
  roots i := by
    obtain ⟨hpos, hr⟩ := T.roots (T.τ.symm i)
    rw [Equiv.apply_symm_apply] at hr
    refine ⟨inv_pos.mpr hpos, ?_⟩
    simp only [inverseIsogeny, LinearEquiv.symm_apply_eq, map_smul, hr, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]
  coroots i := by
    have hc := T.coroots (T.τ.symm i)
    rw [Equiv.apply_symm_apply] at hc
    simp only [inverseIsogeny, LinearEquiv.symm_apply_eq, map_smul, hc, smul_smul,
      inv_mul_cancel₀ (T.roots (T.τ.symm i)).1.ne', one_smul]

variable [CharZero K]

/-- The inverse toral map agrees on all characters, including central directions. -/
theorem inverse_lieMap (T : LeviTriple A B) : (inverse T).lieMap = T.lieMap.symm := by
  obtain ⟨_, g, _, hg⟩ := clearedCharacterMaps T.j
  let n := firstIndex T.j * secondIndex T.j
  have h := DiagramCartanProof.toralUnits T.j K
  have hn : IsUnit (n : K) := by
    unfold n
    rw [Nat.cast_mul]
    exact h.1.mul h.2.1
  ext X x
  have h₁ : (inverse T).j.pull (ratMap A.datum.X (n • x)) = ratMap B.datum.X (g x) := by
    change T.j.pull.symm (ratMap A.datum.X (n • x)) = _
    rw [hg, map_nsmul, map_nsmul]
  have h₂ : T.j.pull (ratMap B.datum.X (g x)) = ratMap A.datum.X (n • x) := by
    rw [hg, map_nsmul, LinearEquiv.apply_symm_apply, map_nsmul]
  have eq₁ : (inverse T).lieMap X (n • x) = X (g x) :=
    toralTransport_eval (DiagramCartanProof.toralUnits _ K) X h₁
  have eq₂ : T.lieMap (T.lieMap.symm X) (g x) = T.lieMap.symm X (n • x) :=
    toralTransport_eval h (T.lieMap.symm X) h₂
  rw [LinearEquiv.apply_symm_apply] at eq₂
  have eq := eq₁.trans eq₂
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at eq
  exact mul_left_cancel₀ hn.ne_zero eq

variable {T : LeviTriple A B} {U : LeviTriple B A}

theorem corresponds (he : U.lieMap = T.lieMap.symm) {x : A.lie} {y : B.lie}
    (h : T.Corresponds x y) : U.Corresponds y x := by
  obtain ⟨X, hr, hx, hy⟩ := h
  refine ⟨T.lieMap X, (TripleClassesProof.regular_iff T X).mp hr, hy, ?_⟩
  simpa only [he, LinearEquiv.symm_apply_apply]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ : UnitaryAdditiveCharacter F}

omit [CharZero K] in
private theorem cartan_continuous {x : A.lie} {y : B.lie}
    (e : Cartan A.group x ≃ₗ[F] Cartan B.group y) : Continuous e := by
  have : IsModuleTopology F A.lie := ⟨rfl⟩
  have : IsModuleTopology F B.lie := ⟨rfl⟩
  exact (UnipotentPushforward.continuous_linearMap_submodule (Cartan A.group x)
    ((Cartan B.group y).subtype.comp e.toLinearMap)).subtype_mk (fun v => (e v).property)

variable {P : Kernel A.group ψ} {Q : Kernel B.group ψ}

omit [CharZero K] in
private theorem compatibleAt_symm {x : A.lie} {y : B.lie}
    {e : Cartan A.group x ≃ₗ[F] Cartan B.group y}
    (h : CompatibleAt P Q x y e) : CompatibleAt Q P y x e.symm := by
  obtain ⟨hf, hx, hy, dV, hd, h₁, h₂⟩ := h
  have hc := cartan_continuous (A := A) (B := B) e
  have hc' := cartan_continuous (A := B) (B := A) e.symm
  refine ⟨fun v w => ?_, hy, hx, dV.map e, ?_, h₂, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using (hf (e.symm v) (e.symm w)).symm
  · have : IsModuleTopology F A.lie := ⟨rfl⟩
    have : IsModuleTopology F B.lie := ⟨rfl⟩
    have : IsTopologicalAddGroup A.lie := IsModuleTopology.isTopologicalAddGroup F A.lie
    have : IsTopologicalAddGroup B.lie := IsModuleTopology.isTopologicalAddGroup F B.lie
    have : IsTopologicalAddGroup (Cartan A.group x) := Submodule.isTopologicalAddGroup _
    have : IsTopologicalAddGroup (Cartan B.group y) := Submodule.isTopologicalAddGroup _
    exact AddEquiv.isAddHaarMeasure_map dV e.toAddEquiv hc hc'
  · rw [Measure.map_map hc'.measurable hc.measurable, show e.symm ∘ e = id from
      funext e.symm_apply_apply, Measure.map_id]
    exact h₁

theorem compatible (he : U.lieMap = T.lieMap.symm)
    (h : NonstandardCompatible T P Q) : NonstandardCompatible U Q P := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro Y
  obtain ⟨X, rfl⟩ := T.lieMap.surjective Y
  simp only [he, LinearEquiv.symm_apply_apply]
  intro hr y hy x hx
  obtain ⟨e, ⟨g, k, hg, hk, hdir⟩, hc⟩ :=
    h.2.2 X ((TripleClassesProof.regular_iff T X).mpr hr) x hx y hy
  refine ⟨e.symm, ⟨k, g, hk, ?_, ?_⟩, compatibleAt_symm (A := A) (B := B) hc⟩
  · simpa only [he, LinearEquiv.symm_apply_apply]
  · intro v
    obtain ⟨Z, hZ, hZ'⟩ := hdir (e.symm v)
    refine ⟨T.lieMap Z, ?_, ?_⟩
    · simpa only [LinearEquiv.apply_symm_apply] using hZ'
    · simpa only [he, LinearEquiv.symm_apply_apply]

variable [CharZero F] [IsAlgClosure F K]

theorem comparison (he : U.lieMap = T.lieMap.symm)
    (h : NonstandardComparison T P Q) : NonstandardComparison U Q P := by
  intro Y
  obtain ⟨X, rfl⟩ := T.lieMap.surjective Y
  unfold NonstandardAt
  rw [he, LinearEquiv.symm_apply_apply]
  intro hr hy hx
  obtain ⟨hD, hE, hsum⟩ := h X ((TripleClassesProof.regular_iff T X).mpr hr) hx hy
  refine ⟨hE, hD, fun E D w z hwz => ?_⟩
  have he' : T.lieMap = U.lieMap.symm := by rw [he, LinearEquiv.symm_symm]
  exact (hsum D E z w (corresponds he' hwz)).symm

theorem reverses (T : LeviTriple A B) : Reverses T (inverse T) := by
  have he := inverse_lieMap T
  have he' : T.lieMap = (inverse T).lieMap.symm := by rw [he, LinearEquiv.symm_symm]
  exact ⟨rfl, rfl, rfl, fun _ => rfl, he, fun _ _ => ⟨corresponds he, corresponds he'⟩,
    fun _ _ => ⟨⟨compatible he, compatible he'⟩, ⟨comparison he, comparison he'⟩⟩⟩

end Reversal

theorem nonstandardReversal : NonstandardReversalStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A B
  exact ⟨fun T => ⟨Reversal.inverse T, Reversal.reverses T⟩,
    fun T => ⟨⟨Reversal.inverse T.toLeviTriple, T.sc₂, T.sc₁⟩, Reversal.reverses T.toLeviTriple⟩⟩

end Langlands.Endoscopy.LieGlobal
