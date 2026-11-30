import Langlands.BaseChange.TwistedLeviInducedSpanProof
import Langlands.BaseChange.TwistedPaleyWienerReduction

/-!
# Twisted characters of parabolic inductions lie in the irreducible twisted spectrum span

Let `E/F` be a cyclic extension of nonarchimedean local fields of characteristic zero with
generator `σ`, and `0 < n`. For every standard block shape `B` of `n`, every irreducible
admissible representation `Ξ` of the Levi product of `B` and every σ-intertwiner
`BΞ : Ξ ≅ Ξ ∘ σ`, if the unnormalized smooth induction `Ind_P^G (Ξ ∘ p)` from the standard
block parabolic of `B` is admissible, its twisted character with the induced σ-intertwiner
lies in the span of the twisted characters of the irreducible admissible representations of
`GL_n(E)`. The induction need not be irreducible. Consequently a linear functional on
distributions that kills every irreducible twisted character kills these induced twisted
characters. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear TwistedLeviPaleyWiener

universe u v z

/-- The twisted character of an admissible parabolic induction from an irreducible admissible
σ-stable representation of a standard Levi product of `GL_n(E)`, `0 < n`, with the induced
σ-intertwiner, lies in the span of the twisted characters of the irreducible admissible
representations of `GL_n(E)` with carriers in `Type z`. -/
theorem twistedDistribution_inducedSigma_mem_span_twistedSpectrum
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l n : ℕ}
    (hE : IsCyclicAlgebra σ l) (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
    [TotallyDisconnectedSpace (GeneralLinear n E)]
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure] (B : BlockShape n)
    {X : Type z} [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi E) X)
    (hΞ : IsAdmissible Ξ) (hirr : Ξ.IsIrreducible)
    (BΞ : Ξ.Equiv (Ξ.comp (leviAut σ B).toMonoidHom))
    (hI : IsAdmissible (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E)))) :
    twistedDistribution μ _ hI (TwistedPaleyWiener.inducedSigmaIntertwiner σ B Ξ BΞ).toLinearMap ∈
      Submodule.span ℂ (twistedSpectrum.{z, v} μ (entrywiseAut σ n)) := by
  have : Module.Finite F E := hE.1
  let : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
  have : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
  have : ∀ C : BlockShape n, T2Space (C.Levi E) := fun C => levi_t2Space_of_finite F E C
  have : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) := fun C =>
    levi_locallyCompactSpace_of_finite F E C
  have : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) := fun C =>
    levi_totallyDisconnectedSpace_of_finite F E C
  -- The one-block Levi product is `GL_n(E)` itself.
  let T : BlockShape n := CuspidalSupport.LeviAdmissibility.oneBlock n hn
  let e : T.Levi E ≃ₜ* GeneralLinear n E := T.singleBlockLeviEquivContinuous rfl E
  have he : ∀ m, e m = T.leviEmbedding E m := fun _ => rfl
  have hBT : B.parabolic E ≤ T.parabolic E := by
    rw [T.singleBlock_parabolic_eq_top rfl E]
    exact le_top
  let μ₁ : Measure (T.Levi E) := μ.map e.symm
  have : μ₁.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hμ : μ₁.map e = μ := by
    have hm1 : Measurable (e : T.Levi E → GeneralLinear n E) := e.continuous.measurable
    have hm2 : Measurable (e.symm : GeneralLinear n E → T.Levi E) := e.symm.continuous.measurable
    change (μ.map e.symm).map e = μ
    rw [Measure.map_map hm1 hm2]
    have : (e : T.Levi E → GeneralLinear n E) ∘ e.symm = id := funext e.apply_symm_apply
    rw [this, Measure.map_id]
  -- The relative induction inside the one-block Levi product lies in its spectrum span.
  obtain ⟨hI₁, hspan⟩ := twistedLeviInducedSpan F E σ l n hE T B hBT μ₁ X Ξ hΞ hirr BΞ
  -- Pushing forward along `e` maps the irreducible twisted characters of the Levi product to
  -- irreducible twisted characters of `GL_n(E)`.
  let P := Distribution.pushforward e.toHomeomorph
  have hS : twistedSpectrum.{z, v} μ₁ (leviAut σ T) ⊆
      (Submodule.span ℂ (twistedSpectrum.{z, v} μ (entrywiseAut σ n))).comap P.toLinearMap := by
    rintro d ⟨W, iAdd, iMod, π₁, hπ₁, A₁, hirr₁, rfl⟩
    let π : Representation ℂ (GeneralLinear n E) W := π₁.comp e.symm.toMonoidHom
    have hπ : IsAdmissible π := isAdmissible_comp_continuousMulEquiv π₁ e.symm hπ₁
    have hπirr : Representation.IsIrreducible π :=
      (isIrreducible_comp_continuousMulEquiv_iff π₁ e.symm).2 hirr₁
    let A : Representation.Equiv π (π.comp (entrywiseAut σ n).toMonoidHom) :=
      Representation.Equiv.mk A₁.toLinearEquiv (fun g => by
        change A₁.toLinearMap ∘ₗ π₁ (e.symm g) = π₁ (e.symm (entrywiseAut σ n g)) ∘ₗ
          A₁.toLinearMap
        rw [levi_equiv_symm_entrywiseAut e he σ]
        exact A₁.isIntertwining' (e.symm g))
    change P (twistedDistribution μ₁ π₁ hπ₁ A₁.toLinearMap) ∈
      Submodule.span ℂ (twistedSpectrum.{z, v} μ (entrywiseAut σ n))
    rw [show P (twistedDistribution μ₁ π₁ hπ₁ A₁.toLinearMap) =
        twistedDistribution μ π hπ A₁.toLinearMap from
      pushforward_twistedDistribution e μ₁ μ hμ π₁ hπ₁ hπ A₁.toLinearMap]
    exact Submodule.subset_span (twistedDistribution_mem_twistedSpectrum μ _ hπ hπirr A)
  have hmem := Submodule.span_le.2 hS hspan
  -- The relative induction is the pullback of the induction to `GL_n(E)` along `e`.
  let eQP := relParabolicEquiv e he B
  have heQP : ∀ q : relParabolic E T B, (eQP q : GeneralLinear n E) = e (q : T.Levi E) :=
    fun q => (he q).symm
  let Ψ := Induction.precomposeSmoothInducedGroupEquiv e eQP heQP
    (σ := Ξ.comp (B.leviProjection E)) (τ := Ξ.comp (relProjection E T B)) (fun _ => rfl)
  have hIe := isAdmissible_of_equiv Ψ.symm hI₁
  have hcompat := twistedDistribution_eq_of_equivariant μ₁ _ hIe _ hI₁
    (TwistedPaleyWiener.inducedSigmaIntertwiner σ B Ξ BΞ).toLinearMap
    (relInducedSigmaIntertwiner σ T B Ξ BΞ).toLinearMap Ψ.toLinearEquiv
    (fun g f => Representation.IntertwiningMap.isIntertwining _ _ Ψ.toIntertwiningMap g f)
    (fun f => by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change Induction.eval _ _ (TwistedPaleyWiener.inducedSigmaIntertwiner σ B Ξ BΞ f) (e x) =
        BΞ (Induction.eval _ _ f (e ((leviAut σ T).symm x)))
      rw [TwistedPaleyWiener.eval_inducedSigmaIntertwiner]
      congr 2
      apply (entrywiseAut σ n).injective
      rw [MulEquiv.apply_symm_apply, ← levi_equiv_leviAut e he σ, MulEquiv.apply_symm_apply])
  rw [← pushforward_twistedDistribution_comp e μ₁ μ hμ _ hI hIe, hcompat]
  exact hmem

/-- A linear functional on distributions of `GL_n(E)`, `0 < n`, that vanishes at every
twisted character of an irreducible admissible representation (carrier in `Type z`) vanishes
at the twisted character of every admissible parabolic induction from an irreducible
admissible σ-stable representation of a standard Levi product, with the induced
σ-intertwiner. -/
theorem dual_twistedDistribution_inducedSigma_eq_zero
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l n : ℕ}
    (hE : IsCyclicAlgebra σ l) (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
    [TotallyDisconnectedSpace (GeneralLinear n E)]
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
    (Λ : Module.Dual ℂ (Distribution (GeneralLinear n E)))
    (hΛ : ∀ d ∈ twistedSpectrum.{z, v} μ (entrywiseAut σ n), Λ d = 0) (B : BlockShape n)
    {X : Type z} [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi E) X)
    (hΞ : IsAdmissible Ξ) (hirr : Ξ.IsIrreducible)
    (BΞ : Ξ.Equiv (Ξ.comp (leviAut σ B).toMonoidHom))
    (hI : IsAdmissible (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E)))) :
    Λ (twistedDistribution μ _ hI
      (TwistedPaleyWiener.inducedSigmaIntertwiner σ B Ξ BΞ).toLinearMap) = 0 := by
  have hmem := twistedDistribution_inducedSigma_mem_span_twistedSpectrum hE hn μ B Ξ hΞ hirr BΞ hI
  have hle : Submodule.span ℂ (twistedSpectrum.{z, v} μ (entrywiseAut σ n)) ≤
      LinearMap.ker Λ :=
    Submodule.span_le.2 fun d hd => LinearMap.mem_ker.2 (hΛ d hd)
  exact LinearMap.mem_ker.1 (hle hmem)

end Langlands.BaseChange
