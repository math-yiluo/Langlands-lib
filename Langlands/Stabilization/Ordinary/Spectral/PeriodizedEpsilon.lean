import Langlands.Stabilization.Ordinary.Spectral.CentralOrbitalProjection
import Langlands.Stabilization.Ordinary.Spectral.PeriodizedCorrection
import Langlands.Stabilization.Local.EpsilonSchwartz

/-! # Central averaging of a realized ordinary epsilon map -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Local.Schwartz Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Spectral

universe m n z u v

variable {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : AddSubgroup E}
  {D : HeightChart G L} {ι : Type n} (O : OrbitalChart D ι) {Z : Subgroup G}
  (ω : SmoothUnitaryCharacter Z) (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))

theorem compact_mem_periodizableClasses (c : O.compact.Q) :
    O.ofCompact c ∈ periodizableClasses O ω temp := by
  refine ⟨?_, compact_mem_heightClasses O (AddEquiv.refl L) _ c⟩
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ c
  exact ⟨⟨D.includeTest f, fun _ => ⟨f, fun _ _ => rfl⟩⟩, rfl⟩

variable {B : Tests.{m,n}} {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A]
  {p : ι → Y} {q : B.Index → A} {X : Set A} {V : Set ι}
  {I IE : Dist O.compact →ₗ[ℂ] Dist B} {R : Parameters (leviChart O) p}
  {θ : B.Q →ₗ[ℂ] O.almost.Q} {ε : tests00 B q X →ₗ[ℂ] O.almost.Q}
  (hε : Realizes (leviChart O) B p q X V I IE R θ ε)
  (hθ : ∀ f : tests00 B q X, θ f.val ∈ periodizableClasses O ω temp)

include hε hθ in
theorem epsilon_mem_periodizableClasses (f : tests00 B q X) :
    ε f ∈ periodizableClasses O ω temp := by
  obtain ⟨c, he⟩ := hε.2.2.2.1
  rw [he]
  exact Submodule.add_mem _ (hθ f) (compact_mem_periodizableClasses O ω temp _)

variable [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] [SMul Z ι] (H : OrbitalTranslation O Z)
  (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set G))
  (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : L, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))

/-- Apply epsilon on ordinary compact inputs, then average its almost compact
values along central translates. -/
def periodizedEpsilon (hε : Realizes (leviChart O) B p q X V I IE R θ ε)
    (hθ : ∀ f : tests00 B q X, θ f.val ∈ periodizableClasses O ω temp) :
    tests00 B q X →ₗ[ℂ] (centralTests O Z ω.toMonoidHom).Q :=
  (orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H).comp
    (ε.codRestrict _ fun f => (epsilon_mem_periodizableClasses O ω temp hε hθ f).1)

theorem eval_periodizedEpsilon (f : tests00 B q X) (i : ι) (hi : ∀ z : Z, z • i ∈ V) :
    Integrable (fun z : Z => (ω z : ℂ) * (IE - I) (O.compact.eval (z • i)) f.val) dz ∧
    (centralTests O Z ω.toMonoidHom).eval i (periodizedEpsilon O ω temp H dz hZ hc hD hε hθ f) =
      ∫ z : Z, (ω z : ℂ) * (IE - I) (O.compact.eval (z • i)) f.val ∂dz := by
  have he : (fun z : Z => (ω z : ℂ) * (IE - I) (O.compact.eval (z • i)) f.val) =
      fun z : Z => (ω z : ℂ) * O.almost.eval (z • i) (ε f) := by
    funext z
    rw [hε.1 f _ (hi z), LinearMap.sub_apply, LinearMap.sub_apply]
  rw [he]
  exact eval_orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H
    ⟨ε f, (epsilon_mem_periodizableClasses O ω temp hε hθ f).1⟩ i

theorem eq_periodizedEpsilon (hV : ∀ i ∈ V, ∀ z : Z, z • i ∈ V)
    (f : tests00 B q X) {x : (centralTests O Z ω.toMonoidHom).Q}
    (hx : ∀ i ∈ V, (centralTests O Z ω.toMonoidHom).eval i x =
      ∫ z : Z, (ω z : ℂ) * (IE - I) (O.compact.eval (z • i)) f.val ∂dz) :
    x = periodizedEpsilon O ω temp H dz hZ hc hD hε hθ f := by
  apply centralToAlmost_injective O
  apply sub_eq_zero.mp
  rw [← map_zero ε]
  apply hε.2.1
  intro i hi
  rw [map_sub, eval_centralToAlmost, eval_centralToAlmost, hx i hi,
    (eval_periodizedEpsilon O ω temp hε hθ H dz hZ hc hD f i (hV i hi)).2, sub_self,
    Submodule.coe_zero, map_zero]

variable {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)

theorem orbitalPeriodization_ofCompact (c : O.compact.Q) :
    orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H
      ⟨O.ofCompact c, (compact_mem_periodizableClasses O ω temp c).1⟩ =
    centralCompactToCentral O (H.central ω.toMonoidHom) hS
      (centralOrbitalProjection H S ω dz hZ hc hD c) := by
  apply (orbitalQuotient _).2
  intro i
  obtain ⟨z, j, hj, rfl⟩ := hS i
  rw [eval_smul (H.central ω.toMonoidHom), eval_smul (H.central ω.toMonoidHom),
    (eval_orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H _ j).2,
    eval_centralCompactToCentral O (H.central ω.toMonoidHom) hS _ ⟨j, hj⟩,
    eval_centralOrbitalProjection]
  simp only [O.eval_ofCompact]

theorem periodizedEpsilon_compact :
    ∃ c : tests00 B q X →ₗ[ℂ] O.compact.Q, ∀ f,
      periodizedEpsilon O ω temp H dz hZ hc hD hε hθ f =
        orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H
          ⟨θ f.val, (hθ f).1⟩ +
        centralCompactToCentral O (H.central ω.toMonoidHom) hS
          (centralOrbitalProjection H S ω dz hZ hc hD (c f)) := by
  obtain ⟨c, he⟩ := hε.2.2.2.1
  refine ⟨c, fun f => ?_⟩
  rw [← orbitalPeriodization_ofCompact O ω temp H dz hZ hc hD hS, ← map_add]
  exact congrArg (orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H)
    (Subtype.ext (he f))

variable [FiniteDimensional ℝ E] [DiscreteTopology L]
  {s : (L ⧸ centralPeriods D Z) → L}
  (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods D Z)))

include hs in
theorem rapid_periodizedEpsilon (f : tests00 B q X) {T : O.compact.Q →ₗ[ℂ] ℂ}
    (ht : T ∈ matchingForms O Z ω.toMonoidHom temp) :
    centralClassCoefficient O s T (periodizedEpsilon O ω temp H dz hZ hc hD hε hθ f) ∈
      rapidSequences (L ⧸ centralPeriods D Z) := by
  have ha := epsilon_mem_periodizableClasses O ω temp hε hθ f
  exact rapid_orbitalPeriodization ω dz hZ hc H hD hs
    (a := ⟨ε f, ha.1⟩) ha.2 ⟨ht, ht.2⟩

variable [MeasurableSpace G] [BorelSpace G]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (dg : Measure G) [dg.IsHaarMeasure] (π : Representation ℂ G W) (hπ : IsAdmissible π)
  {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}

include H hZ hc hD hS hs hε hθ in
theorem rapid_of_averaged_defect
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hω : ∀ (z : Z) (w : W), π z.val w = (ω z : ℂ) • w)
    (hpow : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
      D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))
    (hexp : Character.distribution dg π hπ ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp))
    {h : Y → L} (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    (φ : centralAc D Z ω.toMonoidHom) (hx : IsCuspidalOn O h Ind (O.almost.classOf φ.val))
    (hV : ∀ i ∈ V, ∀ z : Z, z • i ∈ V) (f : tests00 B q X)
    (he : ∀ i ∈ V, (centralTests O Z ω.toMonoidHom).orbital i φ =
      ∫ z : Z, (ω z : ℂ) * (IE - I) (O.compact.eval (z • i)) f.val ∂dz) :
    quotientCoefficient s (Character.distribution dg π hπ) φ ∈
      rapidSequences (L ⧸ centralPeriods D Z) := by
  have heq := eq_periodizedEpsilon O ω temp hε hθ H dz hZ hc hD hV f
    (x := (centralTests O Z ω.toMonoidHom).classOf φ) he
  obtain ⟨c, hcomp⟩ := periodizedEpsilon_compact O ω temp hε hθ H dz hZ hc hD hS
  let a : cosetClasses O (QuotientAddGroup.mk' (centralPeriods D Z)) := ⟨θ f.val, (hθ f).1⟩
  let κ := orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H a
  refine rapid_central_unitary O dg π hπ (H.central ω.toMonoidHom) hS hc
    (isHeightProjection_mk D Z) hs hi hu hω hpow hexp hl hh φ (κ := -κ) hx ?_ ?_
  · refine ⟨centralOrbitalProjection H S ω dz hZ hc hD (c f), ?_⟩
    rw [heq, hcomp]
    change _ = κ + _ + -κ
    rw [add_comm κ, add_assoc, add_neg_cancel, add_zero]
  · intro T ht
    rw [map_neg]
    exact Submodule.neg_mem _ (rapid_orbitalPeriodization ω dz hZ hc H hD hs
      (a := a) (hθ f).2 ⟨ht, ht.2⟩)

end Langlands.Stabilization.Ordinary.Spectral
