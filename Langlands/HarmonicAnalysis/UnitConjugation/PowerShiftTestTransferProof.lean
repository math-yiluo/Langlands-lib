import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftTestTransferStatement
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftRootBound
import Langlands.HarmonicAnalysis.UnitConjugation.LeftRegularAlgebraNorm
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Transfer of test functions along the power shift: proof -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set Filter _root_.Topology

universe u

/-- On a finite-dimensional algebra over a nonarchimedean local field of characteristic zero,
with a positive exponent `r` and a compact set `S`, there are a neighborhood `N` of zero and a
compact clopen set `U` such that, for `Y ∈ N`, every conjugate of `Y` whose power shift lies in
`S` lies in `U`, and every element commuting with the power shift of `Y` commutes with `Y`. The
power shift is continuous. -/
theorem powerShift_factor_local (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (C : Type*) [Ring C] [Algebra K C]
    [FiniteDimensional K C] [TopologicalSpace C] [IsModuleTopology K C] {r : ℕ} (hr : r ≠ 0)
    {S : Set C} (hS : IsCompact S) :
    (Continuous fun Y : C => (1 + Y) ^ r - 1) ∧
    ∃ N ∈ 𝓝 (0 : C), ∃ U : Set C, IsCompact U ∧ IsClopen U ∧ ∀ Y ∈ N,
      (∀ γ : Cˣ, (1 + ((γ⁻¹ : Cˣ) : C) * Y * γ) ^ r - 1 ∈ S → ((γ⁻¹ : Cˣ) : C) * Y * γ ∈ U) ∧
      ∀ w : C, Commute w ((1 + Y) ^ r - 1) → Commute w Y := by
  let : NontriviallyNormedField K := LocalGalois.localNormedField K
  let : CompleteSpace K := LocalGalois.localNormedField_complete K
  let : IsUltrametricDist K := LocalGalois.localNormedField_ultrametric K
  let b := Module.finBasis K C
  let : NormedRing C := leftRegularNormedRing b
  let : NormedAlgebra K C := leftRegularNormedAlgebra b
  let : ProperSpace K := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  let : ProperSpace C := FiniteDimensional.proper K C
  let : IsUltrametricDist C := leftRegularNormedRing_ultrametric b
  refine ⟨((continuous_const.add continuous_id).pow r).sub continuous_const, ?_⟩
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨N, hN, R', hN'⟩ := powerShift_factor_normed (K := K) (A := C) hr R
  have hpos : max R' 1 ≠ 0 := (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  refine ⟨N, hN, Metric.closedBall 0 (max R' 1), isCompact_closedBall 0 _,
    IsUltrametricDist.isClopen_closedBall 0 hpos, fun Y hY => ⟨fun γ hγ => ?_, (hN' Y hY).2⟩⟩
  rw [mem_closedBall_zero_iff]
  exact ((hN' Y hY).1 γ (hR _ hγ)).trans (le_max_left _ _)

/-- Transfer of Schwartz–Bruhat functions along the power shift on a finite product of
finite-dimensional algebras over nonarchimedean local fields of characteristic zero. -/
theorem powerShiftTestTransfer : PowerShiftTestTransferStatement.{u} := by
  classical
  intro ι _ K _ _ _ _ _ C _ _ _ _ _ r hr g
  have hS : ∀ i, IsCompact ((fun Y : ∀ j, C j => Y i) '' tsupport g) := fun i =>
    (SchwartzBruhat.hasCompactSupport g).isCompact.image (continuous_apply i)
  choose hcontC N hN U hUc hUo hNU using fun i =>
    powerShift_factor_local (K i) (C i) (hr i).ne' (hS i)
  have hUp : IsClopen (Set.pi univ U) :=
    ⟨isClosed_set_pi fun i _ => (hUo i).isClosed,
      isOpen_set_pi finite_univ fun i _ => (hUo i).isOpen⟩
  have hUpc : IsCompact (Set.pi univ U) := isCompact_univ_pi hUc
  have hcont : Continuous (powerShift r : (∀ i, C i) → ∀ i, C i) :=
    continuous_pi fun i => (hcontC i).comp (continuous_apply i)
  let φ : LocallyConstant (∀ i, C i) ℂ :=
    ⟨fun x => g (powerShift r x), (SchwartzBruhat.locallyConstant g).comp_continuous hcont⟩
  let F : (∀ i, C i) → ℂ := LocallyConstant.indicator φ hUp
  have hF : F ∈ schwartzBruhatSubmodule (∀ i, C i) :=
    ⟨(LocallyConstant.indicator φ hUp).isLocallyConstant,
      HasCompactSupport.intro' hUpc hUp.isClosed fun x hx =>
        LocallyConstant.indicator_of_notMem φ hUp hx⟩
  -- the components of a unit of the product
  let γc : (∀ i, C i)ˣ → ∀ i, (C i)ˣ := fun γ i => Units.map (Pi.evalMonoidHom C i) γ
  have hcomp : ∀ (γ : (∀ i, C i)ˣ) (x : ∀ i, C i) (i : ι),
      (((γ⁻¹ : (∀ i, C i)ˣ) : ∀ i, C i) * x * (γ : ∀ i, C i)) i =
        (((γc γ i)⁻¹ : (C i)ˣ) : C i) * x i * ((γc γ i : (C i)ˣ) : C i) := fun _ _ _ => rfl
  have hps : ∀ (γ : (∀ i, C i)ˣ) (x : ∀ i, C i),
      powerShift r (((γ⁻¹ : (∀ i, C i)ˣ) : ∀ i, C i) * x * (γ : ∀ i, C i)) =
        ((γ⁻¹ : (∀ i, C i)ˣ) : ∀ i, C i) * powerShift r x * (γ : ∀ i, C i) := by
    intro γ x
    funext i
    simp only [powerShift, hcomp]
    exact units_conj_powerShift _ _ _
  have hpi : ∀ a b : ∀ i, C i, Commute a b ↔ ∀ i, Commute (a i) (b i) := fun a b =>
    ⟨fun h i => show a i * b i = b i * a i from congrFun h.eq i,
      fun h => funext fun i => (h i).eq⟩
  refine ⟨Set.pi univ N, set_pi_mem_nhds finite_univ fun i _ => hN i, ⟨F, hF⟩,
    fun Y hY => ⟨fun γ => ?_, fun γ => ?_⟩⟩
  · show F (((γ⁻¹ : (∀ i, C i)ˣ) : ∀ i, C i) * Y * (γ : ∀ i, C i)) = _
    rw [← hps]
    by_cases hY' : ((γ⁻¹ : (∀ i, C i)ˣ) : ∀ i, C i) * Y * (γ : ∀ i, C i) ∈ Set.pi univ U
    · exact LocallyConstant.indicator_of_mem φ hUp hY'
    · rw [show F _ = 0 from LocallyConstant.indicator_of_notMem φ hUp hY']
      by_contra hne
      apply hY'
      intro i _
      have hmem : powerShift r (((γ⁻¹ : (∀ i, C i)ˣ) : ∀ i, C i) * Y * (γ : ∀ i, C i)) ∈ tsupport g :=
        subset_tsupport _ (Ne.symm hne)
      rw [hcomp]
      refine (hNU i (Y i) (hY i (mem_univ i))).1 (γc γ i) ⟨_, hmem, ?_⟩
      simp only [powerShift, hcomp]
  · rw [hpi, hpi]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h => (hNU i (Y i) (hY i (mem_univ i))).2 _ h⟩
    exact (((Commute.one_right _).add_right h).pow_right _).sub_right (Commute.one_right _)

end Langlands.HarmonicAnalysis.UnitConjugation
