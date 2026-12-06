import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist
import Langlands.BaseChange.CyclicInductionFibreCompensatedTwist
import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Twist.PullbackProof

/-! # The trace sums for determinant twists of cuspidal presentations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Automorphic Global Global.AdelicFunctoriality JacquetLanglands
open MeasureTheory HarmonicAnalysis
open scoped NumberField FiniteExtension TensorProduct

universe u v

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {K : Type} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (Q : LocalRealization K n p) : AddCommGroup Q.Space :=
  Submodule.addCommGroup _

private theorem localUnitNorm_in_fibre_coordinates
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : FinitePlace K) (w : FinitePlacesAbove L p)
    (hw : ∀ q : FinitePlacesAbove L p, q = w)
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]
    (φ : p.adicCompletion K ≃+* F) (ψ : p.adicCompletion K ⊗[K] L ≃+* E)
    (hψ : ∀ x : p.adicCompletion K, ψ (x ⊗ₜ[K] (1 : L)) = algebraMap F E (φ x))
    (z : Eˣ) :
    letI : w.1.asIdeal.LiesOver p.asIdeal := w.2
    let θ := ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv
    FiniteExtension.localUnitNorm p w.1 (Units.map θ.toMonoidHom z) =
      Units.map φ.symm.toMonoidHom (LocalClassField.normUnits F E z) := by
  let e := tensorUniqueCompletion p w hw
  intro θ
  let : w.1.asIdeal.LiesOver p.asIdeal := w.2
  have halg : (algebraMap F E).comp φ.toRingHom =
      θ.symm.toRingHom.comp (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) := by
    ext x
    change algebraMap F E (φ x) = ψ (e.symm (algebraMap _ _ x))
    rw [e.symm.commutes]
    exact (hψ x).symm
  apply Units.ext
  have h := Algebra.norm_eq_of_equiv_equiv φ θ.symm halg (θ (z : E))
  rw [RingEquiv.symm_apply_apply] at h
  exact h

private def finitePresentationTwistCompEquiv
    {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n : ℕ} {S : CuspidalOperatorRealization K n} (D : CuspidalSpectralPresentation.{0, 0} S)
    (p : FinitePlace K) (χ : HeckeCharacter K) {G : Type*} [Group G]
    (f : G →* GeneralLinear (n + 1) (p.adicCompletion K)) :
    (twist ((χ.finiteLocalDeterminant (n + 1) p).toMonoidHom.comp f)
      ((D.localComponent p).representation.comp f)).Equiv
      (((D.heckeDeterminantTwist χ).localComponent p).representation.comp f) := by
  rw [← twist_comp]
  let e := ((D.localComponent p).heckeDeterminantTwistRepresentationEquiv χ).trans
    (D.heckeDeterminantTwistLocalComponentEquiv χ p).symm
  exact Representation.Equiv.mk e.toLinearEquiv (fun g => e.toIntertwiningMap.isIntertwining' (f g))

private theorem kappaIntertwiner_of_equiv
    {F : Type u} [Field F] {n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear n F) V} {π' : Representation ℂ (GeneralLinear n F) W}
    {κ : Fˣ →* Circle} {A : Module.End ℂ V}
    (e : π.Equiv π') (hA : IsKappaIntertwiner κ π A) :
    IsKappaIntertwiner κ π' (e.toLinearEquiv.conj A) := by
  refine ⟨fun h => hA.1 (e.toLinearEquiv.conj.injective (h.trans (map_zero _).symm)),
    fun g => ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  have he (z : V) : e.toLinearEquiv (π g z) = π' g (e.toLinearEquiv z) :=
    DFunLike.congr_fun (e.isIntertwining' g) z
  have hy := congrArg e.toLinearEquiv (LinearMap.congr_fun (hA.2 g) y)
  change π' g (e.toLinearEquiv (A (e.toLinearEquiv.symm (e.toLinearEquiv y)))) =
    (κ (GeneralLinear.determinant g) : ℂ) •
      e.toLinearEquiv (A (e.toLinearEquiv.symm (π' g (e.toLinearEquiv y))))
  rw [← he y, e.toLinearEquiv.symm_apply_apply, e.toLinearEquiv.symm_apply_apply]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, he] using hy

set_option maxHeartbeats 1500000 in
/-- The two sums of traces on the distinguished local groups transport to
the cuspidal presentations twisted by a Hecke character and its norm pullback. -/
def CyclicInductionFibrePresentationTwistStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (p : FinitePlace K) (w : FinitePlacesAbove L p)
    (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (φ : p.adicCompletion K ≃+* F) (ψ : p.adicCompletion K ⊗[K] L ≃+* E),
    Continuous φ.symm →
    (∀ x : p.adicCompletion K, ψ (x ⊗ₜ[K] (1 : L)) = algebraMap F E (φ x)) →
    ∀ (n r d : ℕ) (hn : n + 1 = (r + 1) * d)
      (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E)
      (e₀ : E) (χ : HeckeCharacter K),
    haveI := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
    haveI := LocalFieldTopology.generalLinear_t2Space E (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
    letI : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
    haveI : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
    let θ := ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv
    let ξ := χ.normComp (L := L)
    ∀ (μG : Measure (GeneralLinear ((r + 1) * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear (r + 1) E)) [μH.IsHaarMeasure]
      (I J : Type) (ρ : I → CuspidalOperatorRealization L r)
      (Ξ : J → CuspidalOperatorRealization K n)
      (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (ρ i))
      (D : ∀ j, CuspidalSpectralPresentation.{0, 0} (Ξ j))
      (hQ : ∀ i, IsAdmissible (presentationComponentVia (Q i) w.1 θ))
      (hD : ∀ j, IsAdmissible (presentationComponentReindexed (D j) p φ hn))
      (A : ∀ j, Module.End ℂ ((D j).localComponent p).Space) (a : I → ℂ) (c : J → ℂ),
      (∀ j, IsKappaIntertwiner κ (presentationComponentReindexed (D j) p φ hn) (A j)) →
      (∀ (Φ : SchwartzBruhat (GeneralLinear ((r + 1) * d) F))
        (f : SchwartzBruhat (GeneralLinear (r + 1) E)),
        IsRegularSupported Φ →
        (∀ h : GeneralLinear (r + 1) E, f h ≠ 0 →
          IsRegularSemisimple (restrictionEmbedding b (r + 1) h)) →
        AreKappaMatching b κ σ₀ e₀ μG μH Φ f →
        ∃ s : ℂ, HasSum (fun i => a i *
          Character.distribution μH (presentationComponentVia (Q i) w.1 θ) (hQ i) f) s ∧
          HasSum (fun j => c j * twistedDistribution μG
            (presentationComponentReindexed (D j) p φ hn) (hD j) (A j) Φ) s) →
      let Q' := fun i => (Q i).heckeDeterminantTwist ξ
      let D' := fun j => (D j).heckeDeterminantTwist χ
      ∃ (hQ' : ∀ i, IsAdmissible (presentationComponentVia (Q' i) w.1 θ))
        (hD' : ∀ j, IsAdmissible (presentationComponentReindexed (D' j) p φ hn))
        (B : ∀ j, Module.End ℂ ((D' j).localComponent p).Space),
        (∀ j, IsKappaIntertwiner κ (presentationComponentReindexed (D' j) p φ hn) (B j)) ∧
        ∀ (Φ : SchwartzBruhat (GeneralLinear ((r + 1) * d) F))
          (f : SchwartzBruhat (GeneralLinear (r + 1) E)),
          IsRegularSupported Φ →
          (∀ h : GeneralLinear (r + 1) E, f h ≠ 0 →
            IsRegularSemisimple (restrictionEmbedding b (r + 1) h)) →
          AreKappaMatching b κ σ₀ e₀ μG μH Φ f →
          ∃ s : ℂ, HasSum (fun i => a i *
            Character.distribution μH (presentationComponentVia (Q' i) w.1 θ) (hQ' i) f) s ∧
            HasSum (fun j => c j * twistedDistribution μG
              (presentationComponentReindexed (D' j) p φ hn) (hD' j) (B j) Φ) s

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicInductionFibrePresentationTwist :
    CyclicInductionFibrePresentationTwistStatement.{u, v} := by
  intro K L _ _ _ _ _ _ _ p w hw F _ _ _ _ E _ _ _ _ _ _ _ φ ψ hφ hψ n r d hn b κ σ₀ e₀ χ
    θ ξ μG _ μH _ I J ρ Ξ Q D hQ hD A a c hA hsum Q' D'
  have := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  let : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
  have : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  have : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  let : w.1.asIdeal.LiesOver p.asIdeal := w.2
  let χF : Fˣ →* ℂˣ := (χ.finiteComponent p).toMonoidHom.comp (Units.map φ.symm.toMonoidHom)
  let χG : GeneralLinear ((r + 1) * d) F →* ℂˣ := χF.comp GeneralLinear.determinant
  let χH : GeneralLinear (r + 1) E →* ℂˣ :=
    (χF.comp (LocalClassField.normUnits F E)).comp GeneralLinear.determinant
  let π := fun j => presentationComponentReindexed (D j) p φ hn
  let τ := fun i => presentationComponentVia (Q i) w.1 θ
  have hχF : Continuous (fun z : Fˣ => (χF z : ℂ)) :=
    Units.continuous_val.comp ((χ.finiteComponent p).continuous.comp
      (hφ.units_map φ.symm.toMonoidHom))
  let gH := Matrix.GeneralLinearGroup.map (n := Fin (r + 1)) θ.toRingHom
  let q := GeneralLinear.reindex (R := F) (finCongr hn)
  let gG := (Matrix.GeneralLinearGroup.map (n := Fin (n + 1)) φ.symm.toRingHom).comp
    q.symm.toMonoidHom
  have hχH : (ξ.finiteLocalDeterminant (r + 1) w.1).toMonoidHom.comp gH = χH := by
    ext h : 1
    change ξ.finiteLocalDeterminant (r + 1) w.1 (gH h) = χH h
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det]
    change ξ.finiteComponent w.1
      (GeneralLinear.determinant (Matrix.GeneralLinearGroup.map θ.toRingHom h)) = χH h
    rw [Matrix.GeneralLinearGroup.map_det, HeckeCharacter.normComp_finiteComponent χ p w]
    exact congrArg (fun z => χ.finiteComponent p z)
      (localUnitNorm_in_fibre_coordinates p w hw φ ψ hψ (GeneralLinear.determinant h))
  have hχG : (χ.finiteLocalDeterminant (n + 1) p).toMonoidHom.comp gG = χG := by
    ext g : 1
    change χ.finiteLocalDeterminant (n + 1) p (gG g) = χG g
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det]
    change χ.finiteComponent p
      (GeneralLinear.determinant (Matrix.GeneralLinearGroup.map φ.symm.toRingHom (q.symm g))) =
        χG g
    have hdet : GeneralLinear.determinant (q.symm g) = GeneralLinear.determinant g := by
      apply Units.ext
      exact Matrix.det_submatrix_equiv_self (finCongr hn) g.val
    rw [Matrix.GeneralLinearGroup.map_det, hdet]
    rfl
  let eH (i : I) : (twist χH (τ i)).Equiv (presentationComponentVia (Q' i) w.1 θ) := by
    have e := finitePresentationTwistCompEquiv (Q i) w.1 ξ gH
    rw [hχH] at e
    exact e
  let eG (j : J) : (twist χG (π j)).Equiv (presentationComponentReindexed (D' j) p φ hn) := by
    have e := finitePresentationTwistCompEquiv (D j) p χ gG
    rw [hχG] at e
    exact e
  obtain ⟨hτχ, hπχ, hAχ, hsumχ⟩ :=
    cyclicInductionFibreCompensatedTwist F E (r + 1) d b κ σ₀ e₀ χF hχF μG μH
      I J (fun i => ((Q i).localComponent w.1).Space) (fun j => ((D j).localComponent p).Space)
      τ π hQ hD A a c hA hsum
  have hQ' (i : I) := isAdmissible_of_equiv (eH i) (hτχ i)
  have hD' (j : J) := isAdmissible_of_equiv (eG j) (hπχ j)
  let B (j : J) := (eG j).toLinearEquiv.conj (A j)
  refine ⟨hQ', hD', B, fun j => kappaIntertwiner_of_equiv (eG j) (hAχ j), ?_⟩
  intro Φ f hΦ hf hmatch
  obtain ⟨s, hsτ, hsπ⟩ := hsumχ Φ f hΦ hf hmatch
  refine ⟨s, ?_, ?_⟩
  · have hterms := funext fun i =>
      congrArg (fun T : Distribution _ => a i * T f)
        (Character.distribution_eq_of_equiv μH (hτχ i) (hQ' i) (eH i))
    exact hterms ▸ hsτ
  · have hterms := funext fun j =>
      congrArg (fun T : Distribution _ => c j * T Φ)
        (twistedDistribution_eq_of_equivalent μG (hπχ j) (hD' j) (eG j) (A j))
    exact hterms.symm ▸ hsπ

end Langlands.BaseChange
