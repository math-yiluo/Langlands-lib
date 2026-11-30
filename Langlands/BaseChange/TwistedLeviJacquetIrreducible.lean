import Langlands.AllField.Representation.Parabolic.NormalizedJacquetAdmissibilityProof
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.TwistedCharacter.LeviExactSupportTwistFiniteness
import Langlands.BaseChange.TwistedJacquetTraceRealizationStatement
import Langlands.BaseChange.TwistedLeviJacquetTensor
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.CompactCoefficient.CompactFormalDegreeHaarScalingProof

/-! # Relative twisted Jacquet tests on irreducible pairs -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric MeasureTheory HarmonicAnalysis
open scoped NNReal

universe u v z

section Haar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G] in
private theorem haarScalar_ne_zero (μ μ₀ : Measure G) [μ.IsHaarMeasure] [μ₀.IsHaarMeasure] :
    ((μ.haarScalarFactor μ₀ : ℝ) : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr
    (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne')

omit [SecondCountableTopology G] in
/-- Scaling the integrating measure scales the twisted distribution by the same factor. -/
theorem twistedDistribution_eq_smul_of_measure
    (μ₀ μ : Measure G) [IsFiniteMeasureOnCompacts μ₀] [μ₀.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {r : ℝ≥0} (hr : μ = r • μ₀)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (A : Module.End ℂ V) :
    twistedDistribution μ ρ hρ A = ((r : ℝ) : ℂ) • twistedDistribution μ₀ ρ hρ A := by
  subst μ
  apply LinearMap.ext
  intro f
  rw [← twistedDistribution_smul, twistedDistribution_apply, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  change Hecke.integratedAction (r • μ₀) ρ hρ.1 f (A w) =
    Hecke.integratedAction μ₀ ρ hρ.1 f (((r : ℝ) : ℂ) • A w)
  rw [map_smul]
  exact Renard.CompactRepresentation.integratedAction_nnreal_smul_measure μ₀ r ρ hρ.1 f (A w)

end Haar

section ProductHaar

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : ι → Type v} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [m : MeasurableSpace (∀ i, G i)] [BorelSpace (∀ i, G i)]
  (μ : Measure (∀ i, G i)) [μ.IsHaarMeasure]
  (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure]

private theorem exists_product_trace_scalar (hPi : m = MeasurableSpace.pi) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (V : ι → Type z) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ (G i) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
      (A : ∀ i, Module.End ℂ (V i)) (f : ∀ i, SchwartzBruhat (G i)),
      twistedDistribution μ (FiniteTensor.external ρ) (FiniteTensor.isAdmissible_external ρ hρ)
        (PiTensorProduct.map A) (SchwartzBruhat.piTensor f) =
          c * ∏ i, twistedDistribution (ν i) (ρ i) (hρ i) (A i) (f i) := by
  cases hPi
  let μ₀ := Measure.pi ν
  let : μ₀.IsHaarMeasure := inferInstanceAs (Measure.pi ν).IsHaarMeasure
  refine ⟨((μ.haarScalarFactor μ₀ : ℝ) : ℂ), haarScalar_ne_zero μ μ₀, ?_⟩
  intro V _ _ ρ hρ A f
  rw [twistedDistribution_eq_smul_of_measure μ₀ μ (Measure.isMulLeftInvariant_eq_smul μ μ₀),
    LinearMap.smul_apply, smul_eq_mul]
  change _ * twistedDistribution (Measure.pi ν) (FiniteTensor.external ρ)
    (FiniteTensor.isAdmissible_external ρ hρ) (PiTensorProduct.map A) (SchwartzBruhat.piTensor f) = _
  rw [twistedDistribution_external_piTensor ν ρ hρ A f]

end ProductHaar

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharZero E] [IsModuleTopology F E]
  (σ : E ≃ₐ[F] E) {n : ℕ}

private local instance (m : ℕ) : T2Space (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_t2Space E m
private local instance (m : ℕ) : LocallyCompactSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace E m
private local instance (m : ℕ) : TotallyDisconnectedSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
private local instance (m : ℕ) : SecondCountableTopology (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_secondCountableTopology E m
private local instance (m : ℕ) : MeasurableSpace (GeneralLinear m E) := borel _
private local instance (m : ℕ) : BorelSpace (GeneralLinear m E) := ⟨rfl⟩

section Refined

private local instance (m : ℕ) (D : BlockShape m) : MeasurableSpace (D.Levi E) := borel _
private local instance (m : ℕ) (D : BlockShape m) : BorelSpace (D.Levi E) := ⟨rfl⟩

variable (B : BlockShape n) (S : BlockRefinement B)
  (hCB : (B.flatten S).parabolic E ≤ B.parabolic E)
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
  (ν : Measure ((B.flatten S).Levi E)) [ν.IsHaarMeasure]

/-- The common-test equality restricted to irreducible admissible ambient pairs. -/
def RealizesIrreducibleLeviJacquetTrace (f : SchwartzBruhat ((B.flatten S).Levi E))
    (φ : SchwartzBruhat (B.Levi E)) : Prop :=
  ∀ (W : Type z) [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (B.Levi E) W) (hρ : IsAdmissible ρ), ρ.IsIrreducible →
    ∀ (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) (hJ : IsAdmissible (relJacquet hCB ρ)),
      twistedDistribution μ ρ hρ A.toLinearMap φ =
        twistedDistribution ν _ hJ (relJacquetSigmaIntertwiner σ hCB A).toLinearMap f

set_option maxHeartbeats 1600000 in
private theorem exists_lift_piTensor (hSingle : TwistedJacquetTraceRealizationStatement.{u,v,z})
    (l : ℕ) (hE : IsCyclicAlgebra σ l) (hn : 0 < n)
    (f : ∀ i : Fin B.length, SchwartzBruhat ((S i).Levi E)) :
    ∃ φ, RealizesIrreducibleLeviJacquetTrace.{u,v,z} σ B S hCB μ ν
      (Hecke.TestFunction.pullback (flattenedLeviProductEquivContinuous E B S).toHomeomorph
        (SchwartzBruhat.piTensor f)) φ := by
  classical
  let : Module.Finite F E := hE.1
  let eL := flattenedLeviProductEquivContinuous E B S
  let μi (i : Fin B.length) : Measure (GeneralLinear (B.size i) E) := MeasureTheory.Measure.haar
  let νi (i : Fin B.length) : Measure ((S i).Levi E) := MeasureTheory.Measure.haar
  let (i : Fin B.length) : (μi i).IsHaarMeasure := inferInstanceAs (MeasureTheory.Measure.haar).IsHaarMeasure
  let (i : Fin B.length) : (νi i).IsHaarMeasure := inferInstanceAs (MeasureTheory.Measure.haar).IsHaarMeasure
  have hPi : borel (B.Levi E) = MeasurableSpace.pi :=
    (@BorelSpace.measurable_eq _ _ _ Pi.borelSpace).symm
  let : (ν.map eL).IsHaarMeasure := eL.isHaarMeasure_map ν
  obtain ⟨cμ, hcμ, hμtrace⟩ := exists_product_trace_scalar.{v,z} μ μi hPi
  obtain ⟨cν, _, hνtrace⟩ := exists_product_trace_scalar.{v,z} (ν.map eL) νi rfl
  have hLift (i : Fin B.length) := hSingle F E σ l (B.size i) hE (S i) (μi i) (νi i) (f i)
  choose φ hφ using hLift
  refine ⟨(cν / cμ) • SchwartzBruhat.piTensor φ, ?_⟩
  intro W _ _ ρ hρ hirr A hJ
  let T := CharZeroLocalField.topologicalData E
  let : Algebra F (CharZeroLocalField.padicField E).Carrier := ‹Algebra F E›
  let : TopologicalSpace (CharZeroLocalField.padicField E).Carrier := T.topology
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_sigmaStable_leviBlockFactors T σ B hn
    (SmoothRep.of ρ hρ.1) hρ hirr ⟨A⟩
  let π (i : Fin B.length) := (D i).representation
  let A₀ (i : Fin B.length) : SigmaIntertwiner σ (B.size i) (π i) := (hD i).2.2.some
  let L := leviTensorIntertwiner σ B A₀
  let C := B.flatten S
  let θ := (leviAut σ B).toMonoidHom
  let A' := (e.trans L).trans (FiniteTensorFiltration.compCongr e.symm θ)
  let M : ρ.IntertwiningMap ρ := A'.symm.toIntertwiningMap.comp A.toIntertwiningMap
  obtain ⟨a, ha, _⟩ := admissibleSchur_scalarEndomorphism ρ hρ hirr M
  have he (w : W) : e (A w) = a • L (e w) := by
    have hw := congrArg (fun m : ρ.IntertwiningMap ρ => m w) ha
    change A'.symm (A w) = a • w at hw
    have hA := (A'.apply_symm_apply (A w)).symm.trans
      ((congrArg A' hw).trans (map_smul A'.toLinearEquiv a w))
    have he' (x : W) : e (A' x) = L (e x) := e.apply_symm_apply _
    calc
      e (A w) = e (a • A' w) := congrArg e hA
      _ = a • L (e w) := (map_smul e.toLinearEquiv a (A' w)).trans (congrArg (a • ·) (he' w))
  have hπ : ∀ i, IsAdmissible (π i) := fun i => (hD i).1
  let J := jacquetFactors B S π
  have hJi (i : Fin B.length) : IsAdmissible (J i) :=
    AllField.Parabolic.isAdmissible_leviCoinvariants E (LocalFieldData.ofInstances E)
      (S i) (D i) (π i) (hπ i)
  have hJExt := FiniteTensor.isAdmissible_external J hJi
  have hJFlat := isAdmissible_comp_continuousMulEquiv _ eL hJExt
  let eJ := (relJacquetCongr hCB e).trans (relJacquetTensorEquiv B S hCB π)
  let AJ (i : Fin B.length) := jacquetSigmaIntertwiner σ (S i) (A₀ i)
  let LJ := flattenedLeviTensorIntertwiner σ B S J AJ
  have heJ (w : RelJacquetModule C ρ) :
      eJ (relJacquetSigmaIntertwiner σ hCB A w) = a • LJ (eJ w) := by
    have h₁ := relJacquetMap_twist_apply hCB σ e.toIntertwiningMap A L a he w
    have h₂ := LinearMap.congr_fun (relJacquetTensorEquiv_comm B S hCB π σ A₀)
      (relJacquetCongr hCB e w)
    change relJacquetCongr hCB e (relJacquetSigmaIntertwiner σ hCB A w) =
      a • relJacquetSigmaIntertwiner σ hCB L (relJacquetCongr hCB e w) at h₁
    change relJacquetTensorEquiv B S hCB π
      (relJacquetSigmaIntertwiner σ hCB L (relJacquetCongr hCB e w)) = LJ (eJ w) at h₂
    exact (congrArg (relJacquetTensorEquiv B S hCB π) h₁).trans
      ((map_smul (relJacquetTensorEquiv B S hCB π).toLinearEquiv a _).trans (congrArg (a • ·) h₂))
  have hAtrace := twistedDistribution_eq_of_equivariant μ _ hρ _
    (FiniteTensor.isAdmissible_external π hπ) A.toLinearMap (a • L.toLinearMap) e.toLinearEquiv
    (fun g w => e.toIntertwiningMap.isIntertwining _ _ g w) he
  have hJtrace := twistedDistribution_eq_of_equivariant ν _ hJ _ hJFlat
    (relJacquetSigmaIntertwiner σ hCB A).toLinearMap (a • LJ.toLinearMap) eJ.toLinearEquiv
    (fun g w => eJ.toIntertwiningMap.isIntertwining _ _ g w) heJ
  rw [hAtrace, hJtrace, twistedDistribution_smul, twistedDistribution_smul]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  congr 1
  rw [map_smul, smul_eq_mul]
  have hAmbient := hμtrace (fun i => D i) π hπ (fun i => (A₀ i).toLinearMap) φ
  have hFine := hνtrace (fun i => (S i).JacquetModule (π i)) J hJi (fun i => (AJ i).toLinearMap) f
  have hpull : Hecke.TestFunction.pullback eL.symm.toHomeomorph
      (Hecke.TestFunction.pullback eL.toHomeomorph (SchwartzBruhat.piTensor f)) =
      SchwartzBruhat.piTensor f := by
    ext x
    change SchwartzBruhat.piTensor f (eL (eL.symm x)) = SchwartzBruhat.piTensor f x
    rw [eL.apply_symm_apply]
  rw [twistedDistribution_comp_equiv eL ν _ hJExt hJFlat, hpull]
  refine (congrArg (fun t : ℂ => (cν / cμ) * t) hAmbient).trans
    (Eq.trans ?_ hFine.symm)
  rw [← mul_assoc, div_mul_cancel₀ _ hcμ]
  exact congrArg (cν * ·) (Finset.prod_congr rfl fun i _ =>
    hφ i (D i) (π i) (hπ i) (hD i).2.1 (A₀ i) (hJi i))

set_option maxHeartbeats 1000000 in
/-- The relative Jacquet trace on every irreducible admissible pair is realized by
one test, obtained from the single-GL realization on each block. -/
theorem exists_lift_of_irreducible (hSingle : TwistedJacquetTraceRealizationStatement.{u,v,z})
    (l : ℕ) (hE : IsCyclicAlgebra σ l) (hn : 0 < n)
    (f : SchwartzBruhat ((B.flatten S).Levi E)) :
    ∃ φ, RealizesIrreducibleLeviJacquetTrace.{u,v,z} σ B S hCB μ ν f φ := by
  classical
  let eL := flattenedLeviProductEquivContinuous E B S
  let L := Hecke.TestFunction.pullback eL.toHomeomorph
  let P : Submodule ℂ (SchwartzBruhat (∀ i, (S i).Levi E)) := {
    carrier := {g | ∃ φ, RealizesIrreducibleLeviJacquetTrace.{u,v,z} σ B S hCB μ ν (L g) φ}
    zero_mem' := by
      refine ⟨0, fun W _ _ ρ hρ hirr A hJ => ?_⟩
      rw [L.map_zero, LinearMap.map_zero, LinearMap.map_zero]
    add_mem' := by
      rintro x y ⟨φ, hφ⟩ ⟨ψ, hψ⟩
      refine ⟨φ + ψ, fun W _ _ ρ hρ hirr A hJ => ?_⟩
      rw [L.map_add, LinearMap.map_add, LinearMap.map_add, hφ W ρ hρ hirr A hJ,
        hψ W ρ hρ hirr A hJ]
    smul_mem' := by
      rintro c x ⟨φ, hφ⟩
      refine ⟨c • φ, fun W _ _ ρ hρ hirr A hJ => ?_⟩
      rw [L.map_smul, LinearMap.map_smul, LinearMap.map_smul, hφ W ρ hρ hirr A hJ] }
  have hP : P = ⊤ := by
    apply top_unique
    rw [← SchwartzBruhat.span_piTensor]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact exists_lift_piTensor σ B S hCB μ ν hSingle l hE hn g
  obtain ⟨φ, hφ⟩ : L.symm f ∈ P := hP.symm ▸ Submodule.mem_top
  rw [L.apply_symm_apply f] at hφ
  exact ⟨φ, hφ⟩

end Refined
end LocalField

end Langlands.BaseChange.TwistedLeviPaleyWiener
