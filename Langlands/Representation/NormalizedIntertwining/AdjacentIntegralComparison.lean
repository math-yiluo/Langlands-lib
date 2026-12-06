import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralTwist

/-! # The compact adjacent intertwining integral depends on the parameter difference -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B}

/-- In the compact picture, restriction to the maximal compact determines the section. -/
theorem compactRestriction_injective (s : Fin B.length → ℂ) :
    Function.Injective (compactRestriction (π := π) (s := s)) := by
  intro f f' h
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T B g
  let Q : B.parabolic F.Carrier := ⟨q, hq⟩
  change inducedEval f (Q.val * k) = inducedEval f' (Q.val * k)
  rw [inducedEval_parabolic_mul, inducedEval_parabolic_mul]
  exact congrArg (inducingAction π s Q) (congrFun h ⟨k, hk⟩)

/-- The linear parameter transport defined by keeping the same restriction to the
maximal compact subgroup. -/
def extendParameterEquiv (π : Blocks.{uF, uV} T B) (s t : Fin B.length → ℂ) :
    induced T B π s ≃ₗ[ℂ] induced T B π t where
  toFun f := extendParameter f t
  invFun f := extendParameter f s
  left_inv f := compactRestriction_injective s (by simp only [compactRestriction_extendParameter])
  right_inv f := compactRestriction_injective t (by simp only [compactRestriction_extendParameter])
  map_add' f g := compactRestriction_injective t
    (by simp only [compactRestriction_extendParameter, map_add])
  map_smul' c f := compactRestriction_injective t
    (by simp only [compactRestriction_extendParameter, map_smul, RingHom.id_apply])

@[simp]
theorem compactRestriction_extendParameterEquiv (s t : Fin B.length → ℂ)
    (f : induced T B π s) :
    compactRestriction (extendParameterEquiv π s t f) = compactRestriction f :=
  compactRestriction_extendParameter f t

private abbrev embeddedParameterAction (a : Fin B.length → ℂ) :
    Representation ℂ (B.leviSubgroup F.Carrier) (BlockTensor T B π) :=
  letI := T.topology
  (embeddedInducing T B π a).representation

private theorem embeddedInducing_eq_on_maximalCompact (s t : Fin B.length → ℂ)
    (m : B.leviSubgroup F.Carrier) (hm : m.val ∈ maximalCompact T N) :
    embeddedParameterAction (π := π) s m = embeddedParameterAction (π := π) t m := by
  let := T.topology
  let q := B.leviAsParabolic F.Carrier m
  let d := B.leviProjection F.Carrier q
  change B.blockTensor (fun i => (twistedBlocks T B π s i).representation) d =
    B.blockTensor (fun i => (twistedBlocks T B π t i).representation) d
  rw [blockTensor_twistedBlocks (T := T) (B := B) (π := π) s d,
    blockTensor_twistedBlocks (T := T) (B := B) (π := π) t d]
  have hχ (a : Fin B.length → ℂ) :
      (∏ i, (T.determinantComplexPower (B.size i) (a i) (d i) : ℂ)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [T.determinantComplexPower_apply,
      determinantNorm_eq_one_of_mem_integralSubgroup _ (leviProjection_mem_integralSubgroup q hm i)]
    simp
  simp only [hχ s, hχ t, one_smul]
  rfl

private def smoothDualOfSameOpenAction {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] {ρ τ : Representation ℂ G V}
    (K : OpenSubgroup G) (h : ∀ m ∈ K, τ m = ρ m)
    (ℓ : SmoothDual ρ) : SmoothDual τ := by
  refine ⟨ℓ.val, ?_⟩
  obtain ⟨H, hH⟩ := ℓ.property
  refine ⟨H ⊓ K, ?_⟩
  rintro ⟨m, hm⟩
  apply LinearMap.ext
  intro v
  change ℓ.val (τ m⁻¹ v) = ℓ.val v
  rw [h m⁻¹ (K.inv_mem hm.2)]
  exact LinearMap.congr_fun (hH ⟨m, hm.1⟩) v

private def embeddedSmoothDualParameter (s t : Fin B.length → ℂ) :
    letI := T.topology
    SmoothDual (embeddedParameterAction (π := π) s) →
      SmoothDual (embeddedParameterAction (π := π) t) := by
  let := T.topology
  let K := OpenSubgroup.comap (B.leviSubgroup F.Carrier).subtype continuous_subtype_val
    (maximalCompactOpen T (N := N))
  exact smoothDualOfSameOpenAction K
    (fun m hm => embeddedInducing_eq_on_maximalCompact (π := π) t s m hm)

private theorem continuous_inversionQuotientPoint (σ : Equiv.Perm (Fin B.length)) :
    letI := T.topology
    Continuous (inversionQuotientPoint (F := F) B σ) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.generalLinearTopologicalGroup N
  let S := permutedShape B σ
  let X (x : InversionCoordinates B σ → F.Carrier) : S.RadicalCoordinates F.Carrier :=
    fun ij a b => if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  have hX : Continuous (fun x => S.sigmaRadicalMatrix F.Carrier (X x)) := by
    apply continuous_matrix
    intro a b
    by_cases hab : a = b
    · simp only [BlockShape.sigmaRadicalMatrix, hab, ite_true]
      exact continuous_const
    by_cases hlt : a.1 < b.1
    · by_cases hinv : σ⁻¹ b.1 < σ⁻¹ a.1
      · simp only [BlockShape.sigmaRadicalMatrix, hab, hlt, X, hinv, ite_false, dite_true]
        exact continuous_apply _
      · simp only [BlockShape.sigmaRadicalMatrix, hab, hlt, X, hinv, ite_false, dite_true,
          dite_false]
        exact continuous_const
    · simp only [BlockShape.sigmaRadicalMatrix, hab, hlt, ite_false, dite_false]
      exact continuous_const
  have hu : Continuous (fun x => S.sigmaRadicalUnit F.Carrier (X x)) :=
    Units.continuous_iff.mpr ⟨hX, hX.matrix_adjugate⟩
  have hn : Continuous (inversionRadical (F := F) B σ) :=
    (reindexContinuous (R := F.Carrier) S.indexEquiv).continuous.comp hu
  apply continuous_quot_mk.comp
  apply Continuous.subtype_mk
  let w := weylRepresentative (F := F) B σ
  change Continuous (fun x => w⁻¹ * inversionRadical B σ x * w)
  exact (continuous_const.mul hn).mul continuous_const

private theorem integrand_inversionQuotientPoint (σ : Equiv.Perm (Fin B.length))
    {s : Fin B.length → ℂ} (f : induced T B π s) (g : GeneralLinear N F.Carrier)
    (x : InversionCoordinates B σ → F.Carrier) :
    letI := T.topology
    letI := isTopologicalRing T
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace N
    letI := T.generalLinearNonarchimedean N
    StandardIntertwining.integrand B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
        (embeddedInducing T B π s) g (toLeviTwisted f) (inversionQuotientPoint B σ x) =
      inducedEval f ((MulAut.conj (weylRepresentative B σ)⁻¹) (inversionRadical B σ x) * g) :=
  rfl

set_option maxHeartbeats 600000 in
/-- Adjacent intertwining integrals have the same compact restriction on corresponding
input sections when the two parameters have the same active difference. -/
theorem compactRestriction_adjacent_integral_eq [MeasurableSpace F.Carrier]
    (μ : Measure F.Carrier) (hBorel : letI := T.topology; BorelSpace F.Carrier)
    {i j : Fin B.length} (hij : j.val = i.val + 1)
    {s t : Fin B.length → ℂ} (hst : t i - t j = s i - s j)
    {Aₛ : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π) (permutedParameter (Equiv.swap i j) s)}
    {Aₜ : InducedMap T B π t (permutedBlocks (Equiv.swap i j) π) (permutedParameter (Equiv.swap i j) t)}
    (hₛ : IsIntertwiningIntegral μ (Equiv.swap i j) π s Aₛ)
    (hₜ : IsIntertwiningIntegral μ (Equiv.swap i j) π t Aₜ)
    (f : induced T B π s) :
    compactRestriction (Aₛ f) = compactRestriction (Aₜ (extendParameter f t)) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let := T.generalLinearTopologicalGroup N
  let := T.secondCountableTopology
  let := hBorel
  let σ := Equiv.swap i j
  let Q := StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let ν : Measure Q := inversionMeasure T B μ σ
  let ρ := embeddedParameterAction (π := π) s
  let E := (PiTensorProduct.reindex ℂ (fun a => (π a : Type uV)) σ).symm
  let w := weylRepresentative (F := F) B σ
  funext k
  change inducedEval (Aₛ f) k.val = inducedEval (Aₜ (extendParameter f t)) k.val
  apply E.injective
  have hcofinal := StandardIntertwining.compactCofinal (B.isClosed_leviSubgroup F.Carrier)
  apply smoothBidual_injective_of_compact_cofinal hcofinal ρ (embeddedInducing T B π s).isSmooth
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  let g := w⁻¹ * k.val
  let ℓ' := embeddedSmoothDualParameter (π := π) s t ℓ
  obtain ⟨hs_int, hs_eq⟩ := hₛ f g ℓ
  obtain ⟨ht_int, ht_eq⟩ := hₜ (extendParameter f t) g ℓ'
  let φs : Q → ℂ := fun z => ℓ.val <|
    StandardIntertwining.integrand B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      (embeddedInducing T B π s) g (toLeviTwisted f) z
  let φt : Q → ℂ := fun z => ℓ'.val <|
    StandardIntertwining.integrand B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      (embeddedInducing T B π t) g (toLeviTwisted (extendParameter f t)) z
  change Integrable φs ν at hs_int
  change Integrable φt ν at ht_int
  change (∫ z, φs z ∂ν) = ℓ.val (E (inducedEval (Aₛ f) (w * g))) at hs_eq
  change (∫ z, φt z ∂ν) = ℓ.val (E (inducedEval (Aₜ (extendParameter f t)) (w * g))) at ht_eq
  have hg : w * g = k.val := by simp [g, ← mul_assoc]
  rw [hg] at hs_eq ht_eq
  change ℓ.val (E (inducedEval (Aₛ f) k.val)) =
    ℓ.val (E (inducedEval (Aₜ (extendParameter f t)) k.val))
  rw [← hs_eq, ← ht_eq]
  let η := Measure.pi fun _ : InversionCoordinates B σ => μ
  let q := inversionQuotientPoint (F := F) B σ
  change (∫ z, φs z ∂Measure.map q η) = ∫ z, φt z ∂Measure.map q η
  have hq : AEMeasurable q η :=
    (continuous_inversionQuotientPoint (T := T) (B := B) σ).measurable.aemeasurable
  rw [integral_map hq hs_int.aestronglyMeasurable, integral_map hq ht_int.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  have hx : (MulAut.conj w⁻¹) (inversionRadical B σ x) * g =
      w⁻¹ * inversionRadical B σ x * k.val := by
    change ((w⁻¹ * inversionRadical B σ x) * w) * (w⁻¹ * k.val) = _
    group
  have heval :
      inducedEval f ((MulAut.conj w⁻¹) (inversionRadical B σ x) * g) =
        inducedEval (extendParameter f t) ((MulAut.conj w⁻¹) (inversionRadical B σ x) * g) :=
    hx ▸ (inducedEval_extendParameter_adjacent_integral hij hst f x k).symm
  change φs (q x) = φt (q x)
  calc
    φs (q x) = ℓ.val (inducedEval f ((MulAut.conj w⁻¹) (inversionRadical B σ x) * g)) :=
      congrArg ℓ.val (integrand_inversionQuotientPoint σ f g x)
    _ = ℓ.val (inducedEval (extendParameter f t)
        ((MulAut.conj w⁻¹) (inversionRadical B σ x) * g)) := congrArg ℓ.val heval
    _ = φt (q x) := congrArg ℓ'.val
      (integrand_inversionQuotientPoint σ (extendParameter f t) g x).symm

end Langlands.NormalizedIntertwining
