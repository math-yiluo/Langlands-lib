import Langlands.Covering.KazhdanPatterson.KPCentralCoordinates

/-! # A normalized power comparison on the slice of a semisimple root -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Filter _root_.Topology HarmonicAnalysis UnitConjugation Module _root_.Polynomial

variable {F A B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [IsSemisimpleRing A]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B] [IsModuleTopology F B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- Matches from the same orbit with the same stabilizer embedding give a
match via the identity between the two ambient orbits. -/
theorem KPOrbitalMatchVia.cancel {i : B →ₐ[F] A}
    {μ : Measure Aˣ} [μ.IsHaarMeasure] {ν : Measure Bˣ}
    {g f : SchwartzBruhat A} {b : SchwartzBruhat B} {x : B} {y z : A}
    (h : KPOrbitalMatchVia i μ ν g b x y) (h' : KPOrbitalMatchVia i μ ν f b x z)
    (hz : z ∈ regularSet F A) : KPOrbitalMatchVia (AlgHom.id F A) μ μ g f z y := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let : LocallyCompactSpace Bˣ := hVal.locallyCompactSpace
  obtain ⟨E, he, hE⟩ := h
  obtain ⟨D, hd, hD⟩ := h'
  refine ⟨D.symm.trans E, fun γ => ?_, hE.trans (hD.symm hz)⟩
  change (E (D.symm γ)).val = γ.val
  rw [he, ← hd, D.apply_symm_apply]

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}

/-- A match of regular orbital germs, parameterized by small elements of the
root centralizer. The ambient group and its Haar measure are common to both tests. -/
def KPPowerSliceGerm (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F A] [FiniteDimensional F A]
    (n : ℕ) (s : Aˣ) (μ : Measure Aˣ) (g f : SchwartzBruhat A) : Prop :=
  ∀ᶠ X : C(F, s.val) in 𝓝 0, let z := kpUnitChart s X.val
    z ^ n ∈ regularSet F A → z ∈ regularSet F A ∧
      KPOrbitalMatchVia (AlgHom.id F A) μ μ g f z (z ^ n)

set_option maxHeartbeats 1000000 in
/-- Pass from the power slice through the smaller centralizer to the root slice. -/
theorem kpPowerSliceGerm_of_descent [Nontrivial A] {n : ℕ} (hn : n ≠ 0) (s : Aˣ)
    (hs : (_root_.Algebra.lmul F A s.val).IsSemisimple)
    (h : KPEmbeddedDescent (C(F, (s ^ n).val)) (C(F, s.val)))
    (μ : Measure Aˣ) [μ.IsHaarMeasure] (g : SchwartzBruhat A) :
    ∃ f, KPPowerSliceGerm F n s μ g f := by
  let t := s ^ n
  let R := C(F, s.val)
  let T := C(F, t.val)
  let : T2Space F := LocalFieldTopology.t2Space F
  let : IsModuleTopology F R := UnitConjugation.isModuleTopology_submodule R.toSubmodule
  let : IsModuleTopology F T := UnitConjugation.isModuleTopology_submodule T.toSubmodule
  let : IsTopologicalRing R := IsModuleTopology.isTopologicalRing F R
  let : IsTopologicalRing T := IsModuleTopology.isTopologicalRing F T
  let : MeasurableSpace Rˣ := borel _
  let : BorelSpace Rˣ := ⟨rfl⟩
  let : MeasurableSpace Tˣ := borel _
  let : BorelSpace Tˣ := ⟨rfl⟩
  have ht : (_root_.Algebra.lmul F A t.val).IsSemisimple := by
    change (_root_.Algebra.lmul F A (s.val ^ n)).IsSemisimple
    rw [map_pow]
    exact hs.pow n
  obtain ⟨hr, hRT, hd⟩ := h
  let i : R →ₐ[F] T := Subalgebra.inclusion hRT
  let : LocallyCompactSpace T := locallyCompactSpace_of_finiteDimensional F T
  let : LocallyCompactSpace Tˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := T)).locallyCompactSpace
  let ν : Measure Tˣ := Measure.haar
  obtain ⟨b, hb⟩ := (kpUnitSliceMatch t ht μ ν).1 g
  obtain ⟨ρ, hρ, H⟩ := hd.powerShift hn ν
  obtain ⟨a, ha⟩ := H b
  obtain ⟨f, hf⟩ := (kpUnitSliceMatch s hs μ ρ).2 a
  let P (X : R) := i ((1 + X) ^ n - 1)
  have hi : Continuous i := IsModuleTopology.continuous_of_linearMap i.toLinearMap
  have hc : Continuous P := hi.comp (((continuous_const.add continuous_id).pow n).sub continuous_const)
  have hp : Tendsto P (𝓝 0) (𝓝 0) := by simpa [P] using hc.tendsto 0
  refine ⟨f, ?_⟩
  unfold KPPowerSliceGerm
  filter_upwards [hp.eventually hb, ha, hf] with X hX hP hY
  dsimp only
  intro hreg
  have he : kpUnitChart t (P X).val = (kpUnitChart s X.val) ^ n := by
    have hz : Commute s.val X.val :=
      (Subalgebra.mem_centralizer_iff F).mp X.property s.val (Set.mem_singleton _)
    change s.val ^ n * (1 + ((1 + X.val) ^ n - 1)) = (s.val * (1 + X.val)) ^ n
    rw [add_comm 1 (_ - 1), sub_add_cancel, ((Commute.one_right _).add_right hz).mul_pow]
  rw [← he] at hreg ⊢
  obtain ⟨hx, hmatch⟩ := hP (hX.1.mp hreg)
  have hz := hY.1.mpr hx
  have hP' : KPOrbitalMatchVia i ν ρ b a X (P X) := hmatch
  have htotal : KPOrbitalMatchVia R.val μ ρ g a X (kpUnitChart t (P X).val) :=
    (hX.2 hreg).trans hP'
  exact ⟨hz, htotal.cancel (hY.2 hz) hz⟩

variable {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M] [Nontrivial M]
  [TopologicalSpace (End F M)] [IsModuleTopology F (End F M)] [IsTopologicalRing (End F M)]
  [MeasurableSpace (End F M)ˣ] [BorelSpace (End F M)ˣ] {n r : ℕ} {c : ℤ} {ζ : F}

/-- A single test matches the power on the regular part of the semisimple slice,
including when the base power itself is singular. -/
theorem kpPowerSliceGerm (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (s : (End F M)ˣ)
    (hs : s.val.IsSemisimple) (μ : Measure (End F M)ˣ) [μ.IsHaarMeasure]
    (g : SchwartzBruhat (End F M)) : ∃ f, KPPowerSliceGerm F n s μ g f := by
  have : IsSemisimpleRing (End F M) := IsSemisimpleRing.moduleEnd F M
  have hS : (_root_.Algebra.lmul F (End F M) s.val).IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  exact kpPowerSliceGerm_of_descent (by exact_mod_cast hn) s hS
    (kpPowerOrbitalDescent h hr hζ hn s (hs.pow n)) μ g

end Langlands.KazhdanPatterson
