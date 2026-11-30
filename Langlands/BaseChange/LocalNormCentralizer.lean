import Langlands.BaseChange.NormCentralizer
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-!
# Twisted and ordinary centralizers at a norm, for finite cyclic coefficient algebras

For a topological field `F` and a nontrivial commutative `F`-algebra `E` carrying the module
topology, coefficient extension `GL_n(F) → GL_n(E)` is a topological embedding.

The centralizer identification has three inputs: the cyclic algebra hypothesis
`IsCyclicAlgebra σ l` (so `E` is a finite reduced `F`-algebra of dimension `l`, `σ` has order
`l`, and the elements of `E` fixed by `σ` are those of `F`), a regular semisimple `γ`, and the
assumption that coefficient extension `GL_n(F) → GL_n(E)` is a topological embedding.  Under
these, at an association witness `x⁻¹ N(δ) x = γ_E`, conjugation by `x` composed with
coefficient extension identifies `G_γ(F)` with the twisted centralizer `G^σ_δ(F)` as
topological groups.  The fixed-subalgebra condition of `IsCyclicAlgebra` is essential: without
it the two centralizers need not even be homeomorphic (for `E = ℂ` over `F = ℝ` with `σ = id`,
`l = n = 1` and `δ = γ = 1` they are `ℝˣ` and `ℂˣ`).

Transporting through topological group isomorphisms `X ≃ GL_n(E)` and `Y ≃ GL_n(F)`
(compatible with the twists), and under the same three inputs, concordance of `φ` and `f`
gives the equality of the transported orbital integrals at `δ` and `γ` for every bi-invariant
Haar measure on the twisted centralizer of `δ` and its image on the centralizer of `γ`.  See
`LocalNormCentralizer.md`.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

set_option linter.unusedSectionVars false

section Embedding

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E]

/-- Coefficient extension `F → E` is a topological embedding when `E` is nontrivial and
carries the module topology: an `F`-linear left inverse is continuous. -/
theorem isEmbedding_algebraMap_of_isModuleTopology [Nontrivial E] :
    IsEmbedding (algebraMap F E) := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E) (by
    rw [LinearMap.ker_eq_bot]
    exact (algebraMap F E).injective)
  have hπc : Continuous π := IsModuleTopology.continuous_of_linearMap π
  have : ContinuousSMul F E := IsModuleTopology.toContinuousSMul F E
  refine IsEmbedding.of_leftInverse (f := π) (g := algebraMap F E) (fun c => ?_) hπc
    (continuous_algebraMap F E)
  simpa using LinearMap.congr_fun hπ c

/-- Coefficient extension `GL_n(F) → GL_n(E)` is a topological embedding when `E` is
nontrivial and carries the module topology. -/
theorem isEmbedding_baseChange_of_isModuleTopology [Nontrivial E] (n : ℕ) :
    IsEmbedding (baseChange F E n) := by
  have h := (isEmbedding_algebraMap_of_isModuleTopology (F := F) (E := E)).matrix_map
    (m := Fin n) (n := Fin n)
  exact (show IsEmbedding ((algebraMap F E).mapMatrix.toMonoidHom :
    Matrix (Fin n) (Fin n) F →* Matrix (Fin n) (Fin n) E) from h).units_map

end Embedding

section Centralizer

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {l n : ℕ}
variable [TopologicalSpace E] [IsTopologicalRing E]

/-- Let `E` be a cyclic `F`-algebra (`IsCyclicAlgebra σ l`) and `γ` regular semisimple.  For
an association witness `x` with `x⁻¹ N(δ) x = γ_E` and coefficient extension a topological
embedding, coefficient extension followed by conjugation by `x` identifies the ordinary and
the twisted centralizers as topological groups.  Surjectivity uses the cyclic hypothesis: the
matrices over `E` fixed by `σ` are those with entries in `F`. -/
def normCentralizerEquivOfEmbedding (hσ : IsCyclicAlgebra σ l)
    {γ : GeneralLinear n F} (hγ : IsRegularSemisimple γ) {δ : GeneralLinear n E}
    (x : GeneralLinear n E) (hx : x⁻¹ * cyclicNorm σ l δ * x = baseChange F E n γ)
    [TopologicalSpace F] (hmap : IsEmbedding (baseChange F E n)) :
    glCentralizer γ ≃ₜ* sigmaCentralizer σ n δ := by
  letI : Module.Finite F E := hσ.1
  letI : IsReduced E := hσ.2.2.1
  let γE := baseChange F E n γ
  let δ' := x⁻¹ * δ * entrywiseAut σ n x
  have hnorm : cyclicNorm σ l δ' = γE := by
    simpa only [δ', cyclicNorm_twistedConj, hσ.pow_eq_one, entrywiseAut_one_apply] using hx
  have hδ' : Commute δ' γE := by
    have h := entrywiseAut_cyclicNorm σ l δ'
    rw [hnorm, hσ.pow_eq_one, entrywiseAut_one_apply] at h
    change entrywiseAut σ n (baseChange F E n γ) = _ at h
    rw [entrywiseAut_baseChange] at h
    exact eq_inv_mul_iff_mul_eq.mp (by simpa only [mul_assoc] using h)
  have commutes (c : GeneralLinear n E) (hc : c ∈ sigmaCentralizer σ n δ') : Commute c γE := by
    have h := cyclicNorm_twistedConj σ l c δ'
    rw [(mem_sigmaCentralizer σ n δ' c).mp hc, hnorm, hσ.pow_eq_one,
      entrywiseAut_one_apply] at h
    exact eq_inv_mul_iff_mul_eq.mp (by simpa only [mul_assoc] using h)
  have fixed (c : GeneralLinear n E) (hc : c ∈ sigmaCentralizer σ n δ') :
      entrywiseAut σ n c = c := by
    have h := (mem_sigmaCentralizer σ n δ' c).mp hc
    have hcomm : Commute c δ' := commute_of_commute_baseChange hγ (commutes c hc) hδ'
    apply mul_left_cancel (a := δ')
    calc
      δ' * entrywiseAut σ n c = c * δ' := by
        simpa only [mul_assoc, mul_inv_cancel_left] using congrArg (c * ·) h
      _ = δ' * c := hcomm.eq
  have forward (t : glCentralizer γ) :
      x * baseChange F E n t.val * x⁻¹ ∈ sigmaCentralizer σ n δ := by
    have ht : Commute t.val γ := by
      change t.val * γ = γ * t.val
      simpa only [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
        using t.property
    have hcomm : Commute (baseChange F E n t.val) δ' :=
      commute_of_commute_baseChange hγ (ht.map (baseChange F E n)) hδ'
    have hmem : baseChange F E n t.val ∈ sigmaCentralizer σ n δ' := by
      rw [mem_sigmaCentralizer, entrywiseAut_baseChange, mul_assoc, ← hcomm.eq,
        inv_mul_cancel_left]
    have htwice : (x⁻¹)⁻¹ * δ' * entrywiseAut σ n x⁻¹ = δ := by
      simp only [δ', map_inv]
      group
    have hconj := conj_mem_sigmaCentralizer σ n hmem x⁻¹
    rw [htwice] at hconj
    simpa only [inv_inv] using hconj
  let f := ((MulAut.conj x).toMonoidHom.comp (baseChange F E n)).comp (glCentralizer γ).subtype
  let φ := f.codRestrict (sigmaCentralizer σ n δ) forward
  let conjugation := (Homeomorph.mulLeft x).trans (Homeomorph.mulRight x⁻¹)
  have hambient : IsEmbedding (Subtype.val ∘ φ : glCentralizer γ → GeneralLinear n E) :=
    conjugation.isEmbedding.comp (hmap.comp IsEmbedding.subtypeVal)
  have hinj : Function.Injective φ := fun _ _ h => hambient.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective φ := by
    intro c
    let c' := x⁻¹ * c.val * x
    have hc' : c' ∈ sigmaCentralizer σ n δ' :=
      conj_mem_sigmaCentralizer σ n c.property x
    obtain ⟨t, ht⟩ := hσ.exists_baseChange_of_fixed (fixed c' hc')
    have htmem : t ∈ glCentralizer γ := by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      apply hmap.injective
      rw [map_mul, map_mul, ht]
      exact (commutes c' hc').eq
    refine ⟨⟨t, htmem⟩, Subtype.ext ?_⟩
    change x * baseChange F E n t * x⁻¹ = c.val
    rw [ht]
    dsimp [c']
    group
  let e := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have he : IsInducing e := IsInducing.subtypeVal.of_comp_iff.mp hambient.isInducing
  exact
    { toMulEquiv := e
      continuous_toFun := he.continuous
      continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing he).continuous_invFun }

@[simp]
theorem normCentralizerEquivOfEmbedding_apply_val (hσ : IsCyclicAlgebra σ l)
    {γ : GeneralLinear n F} (hγ : IsRegularSemisimple γ) {δ : GeneralLinear n E}
    (x : GeneralLinear n E) (hx : x⁻¹ * cyclicNorm σ l δ * x = baseChange F E n γ)
    [TopologicalSpace F] (hmap : IsEmbedding (baseChange F E n)) (t : glCentralizer γ) :
    (normCentralizerEquivOfEmbedding hσ hγ x hx hmap t).val = x * baseChange F E n t.val * x⁻¹ :=
  rfl

theorem baseChange_normCentralizerEquivOfEmbedding_symm (hσ : IsCyclicAlgebra σ l)
    {γ : GeneralLinear n F} (hγ : IsRegularSemisimple γ) {δ : GeneralLinear n E}
    (x : GeneralLinear n E) (hx : x⁻¹ * cyclicNorm σ l δ * x = baseChange F E n γ)
    [TopologicalSpace F] (hmap : IsEmbedding (baseChange F E n))
    (c : sigmaCentralizer σ n δ) :
    baseChange F E n ((normCentralizerEquivOfEmbedding hσ hγ x hx hmap).symm c).val =
      x⁻¹ * c.val * x := by
  have h := normCentralizerEquivOfEmbedding_apply_val hσ hγ x hx hmap
    ((normCentralizerEquivOfEmbedding hσ hγ x hx hmap).symm c)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  rw [h]
  group

end Centralizer

section Transport

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {σ : E ≃ₐ[F] E} {l n : ℕ}
  {X Y : Type w} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  (P : X ≃ₜ* GeneralLinear n E) (θ : X →* X)
  (hP : ∀ x, P (θ x) = entrywiseAut σ n (P x))
  (Q : Y ≃ₜ* GeneralLinear n F) (δ : X) (γ : Y)

include hP in
theorem map_mem_sigmaCentralizer_iff (c : X) :
    P c ∈ sigmaCentralizer σ n (P δ) ↔ c ∈ twistedCentralizer θ δ := by
  rw [mem_sigmaCentralizer, mem_twistedCentralizer, ← hP c, ← map_inv, ← map_mul, ← map_mul,
    P.injective.eq_iff]

theorem map_mem_glCentralizer_iff (c : Y) :
    Q c ∈ glCentralizer (Q γ) ↔ c ∈ twistedCentralizer (MonoidHom.id Y) γ := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer]
  simp only [MonoidHom.id_apply]
  rw [← map_inv, ← map_mul, ← map_mul, Q.injective.eq_iff]

/-- The identification of the twisted centralizer of `δ` in `X` with the centralizer of `γ`
in `Y`, through `G^σ_{P δ}(F) ≅ G_{Q γ}(F)` at the association witness `x`, for a cyclic
algebra, `Q γ` regular semisimple and coefficient extension a topological embedding. -/
def localCentralizerEquiv (hσ : IsCyclicAlgebra σ l) (hγ : IsRegularSemisimple (Q γ))
    (x : GeneralLinear n E) (hx : x⁻¹ * cyclicNorm σ l (P δ) * x = baseChange F E n (Q γ))
    (hmap : IsEmbedding (baseChange F E n)) :
    twistedCentralizer θ δ ≃ₜ* twistedCentralizer (MonoidHom.id Y) γ :=
  (subgroupContinuousMulEquiv P (twistedCentralizer θ δ) (sigmaCentralizer σ n (P δ))
      (map_mem_sigmaCentralizer_iff P θ hP δ)).trans
    ((normCentralizerEquivOfEmbedding hσ hγ x hx hmap).symm.trans
      (subgroupContinuousMulEquiv Q.symm (glCentralizer (Q γ))
        (twistedCentralizer (MonoidHom.id Y) γ) (fun t => by
          rw [← map_mem_glCentralizer_iff Q γ, ContinuousMulEquiv.apply_symm_apply])))

theorem baseChange_localCentralizerEquiv (hσ : IsCyclicAlgebra σ l)
    (hγ : IsRegularSemisimple (Q γ))
    (x : GeneralLinear n E) (hx : x⁻¹ * cyclicNorm σ l (P δ) * x = baseChange F E n (Q γ))
    (hmap : IsEmbedding (baseChange F E n)) (c : twistedCentralizer θ δ) :
    baseChange F E n (Q (localCentralizerEquiv P θ hP Q δ γ hσ hγ x hx hmap c).val) =
      x⁻¹ * P c.val * x := by
  change baseChange F E n (Q (Q.symm ((normCentralizerEquivOfEmbedding hσ hγ x hx hmap).symm
    _).val)) = _
  rw [ContinuousMulEquiv.apply_symm_apply, baseChange_normCentralizerEquivOfEmbedding_symm]
  rfl

section Integrals

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- The coset spaces of the twisted centralizers of `δ` and `P δ`. -/
def sigmaCosetHomeomorph :
    LeftQuotient (twistedCentralizer θ δ) ≃ₜ LeftQuotient (sigmaCentralizer σ n (P δ)) :=
  Homeomorph.Quotient.congr P.toHomeomorph (by
    intro a b
    change QuotientGroup.rightRel _ a b ↔ QuotientGroup.rightRel _ (P a) (P b)
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul,
      map_mem_sigmaCentralizer_iff P θ hP δ])

/-- The coset spaces of the centralizers of `γ` and `Q γ`. -/
def glCosetHomeomorph :
    LeftQuotient (twistedCentralizer (MonoidHom.id Y) γ) ≃ₜ LeftQuotient (glCentralizer (Q γ)) :=
  Homeomorph.Quotient.congr Q.toHomeomorph (by
    intro a b
    change QuotientGroup.rightRel _ a b ↔ QuotientGroup.rightRel _ (Q a) (Q b)
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul,
      map_mem_glCentralizer_iff Q γ])

theorem sigmaOrbitalIntegral_map_sigmaCosetHomeomorph
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) (φ : GeneralLinear n E → ℂ) :
    sigmaOrbitalIntegral σ n (P δ) (ν.map (sigmaCosetHomeomorph P θ hP δ)) φ =
      twistedOrbitalIntegral θ δ ν (φ ∘ P) := by
  unfold sigmaOrbitalIntegral twistedOrbitalIntegral
  rw [show ν.map (sigmaCosetHomeomorph P θ hP δ) =
    ν.map (sigmaCosetHomeomorph P θ hP δ).toMeasurableEquiv from rfl, integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h a =>
    change φ ((P a)⁻¹ * P δ * entrywiseAut σ n (P a)) = φ (P (a⁻¹ * δ * θ a))
    rw [map_mul, map_mul, map_inv, hP]

theorem orbitalIntegral_map_glCosetHomeomorph
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) γ)))
    (f : GeneralLinear n F → ℂ) :
    orbitalIntegral (Q γ) (ν.map (glCosetHomeomorph Q γ)) f =
      twistedOrbitalIntegral (MonoidHom.id Y) γ ν (f ∘ Q) := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [show ν.map (glCosetHomeomorph Q γ) =
    ν.map (glCosetHomeomorph Q γ).toMeasurableEquiv from rfl, integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h a =>
    change f ((Q a)⁻¹ * Q γ * Q a) = f (Q (a⁻¹ * γ * a))
    rw [map_mul, map_mul, map_inv]

attribute [local instance] isMulRightInvariant_map

include hP in
/-- **Local matching from concordance.**  Let `E` be a cyclic `F`-algebra, `Q γ` regular
semisimple with association witness `x`, and coefficient extension a topological embedding.
If `φ` and `f` are concordant for `μF` and `μE`, then for every bi-invariant Haar measure `mC` on the twisted centralizer of `δ` in `X` and its
image on the centralizer of `γ` in `Y`, the transported orbital integrals agree for all
compatible quotient measures. -/
theorem twistedOrbitalIntegral_eq_of_concordant (hσ : IsCyclicAlgebra σ l)
    (hγ : IsRegularSemisimple (Q γ))
    (x : GeneralLinear n E) (hx : x⁻¹ * cyclicNorm σ l (P δ) * x = baseChange F E n (Q γ))
    (hmap : IsEmbedding (baseChange F E n))
    (μF : Measure (GeneralLinear n F)) (μE : Measure (GeneralLinear n E))
    (φ : GeneralLinear n E → ℂ) (f : GeneralLinear n F → ℂ)
    (hconc : AreConcordant σ l μF μE φ f)
    (mC : Measure (twistedCentralizer θ δ)) [mC.IsHaarMeasure] [mC.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (ν₂ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) γ)))
    (h₁ : IsCompatible (twistedCentralizer θ δ) (Measure.map P.symm μE) mC ν₁)
    (h₂ : IsCompatible (twistedCentralizer (MonoidHom.id Y) γ) (Measure.map Q.symm μF)
      (Measure.map (localCentralizerEquiv P θ hP Q δ γ hσ hγ x hx hmap) mC) ν₂) :
    twistedOrbitalIntegral θ δ ν₁ (φ ∘ P) =
      twistedOrbitalIntegral (MonoidHom.id Y) γ ν₂ (f ∘ Q) := by
  let ψ := localCentralizerEquiv P θ hP Q δ γ hσ hγ x hx hmap
  let Pc := subgroupContinuousMulEquiv P (twistedCentralizer θ δ) (sigmaCentralizer σ n (P δ))
    (map_mem_sigmaCentralizer_iff P θ hP δ)
  let Qc := subgroupContinuousMulEquiv Q (twistedCentralizer (MonoidHom.id Y) γ)
    (glCentralizer (Q γ)) (map_mem_glCentralizer_iff Q γ)
  let μδ := Measure.map Pc mC
  let μγ := Measure.map Qc (Measure.map ψ mC)
  have : μδ.IsHaarMeasure := Pc.isHaarMeasure_map mC
  have : μδ.IsMulRightInvariant := isMulRightInvariant_map Pc mC
  have : (Measure.map ψ mC).IsHaarMeasure := ψ.isHaarMeasure_map mC
  have : (Measure.map ψ mC).IsMulRightInvariant := isMulRightInvariant_map ψ mC
  have : μγ.IsHaarMeasure := Qc.isHaarMeasure_map _
  have : μγ.IsMulRightInvariant := isMulRightInvariant_map Qc _
  have hPm : Measurable (P : X → GeneralLinear n E) := P.continuous.measurable
  have hPsm : Measurable (P.symm : GeneralLinear n E → X) := P.symm.continuous.measurable
  have hQm : Measurable (Q : Y → GeneralLinear n F) := Q.continuous.measurable
  have hQsm : Measurable (Q.symm : GeneralLinear n F → Y) := Q.symm.continuous.measurable
  have hE : Measure.map P (Measure.map P.symm μE) = μE := by
    rw [Measure.map_map hPm hPsm]
    have : (P : X → GeneralLinear n E) ∘ P.symm = id := funext fun g => P.apply_symm_apply g
    rw [this, Measure.map_id]
  have hF : Measure.map Q (Measure.map Q.symm μF) = μF := by
    rw [Measure.map_map hQm hQsm]
    have : (Q : Y → GeneralLinear n F) ∘ Q.symm = id := funext fun g => Q.apply_symm_apply g
    rw [this, Measure.map_id]
  have hc₁ := isCompatible_map_equiv P (twistedCentralizer θ δ) (sigmaCentralizer σ n (P δ)) Pc
    (fun _ => rfl) (sigmaCosetHomeomorph P θ hP δ) (fun _ => rfl) (Measure.map P.symm μE) mC ν₁ h₁
  rw [hE] at hc₁
  have hc₂ := isCompatible_map_equiv Q (twistedCentralizer (MonoidHom.id Y) γ)
    (glCentralizer (Q γ)) Qc (fun _ => rfl) (glCosetHomeomorph Q γ) (fun _ => rfl)
    (Measure.map Q.symm μF) (Measure.map ψ mC) ν₂ h₂
  rw [hF] at hc₂
  have hassoc : IsAssociatedMeasure σ l (P δ) (Q γ) μδ μγ := by
    refine ⟨x, hx, ?_⟩
    have hconj : Continuous (fun c : sigmaCentralizer σ n (P δ) =>
        x⁻¹ * (c : GeneralLinear n E) * x) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    have hbc : Continuous (fun t : glCentralizer (Q γ) => baseChange F E n (t : GeneralLinear n F)) :=
      hmap.continuous.comp continuous_subtype_val
    have hPcm : Measurable (Pc : twistedCentralizer θ δ → sigmaCentralizer σ n (P δ)) :=
      Pc.continuous.measurable
    have hQcm : Measurable (Qc : twistedCentralizer (MonoidHom.id Y) γ → glCentralizer (Q γ)) :=
      Qc.continuous.measurable
    have hψm : Measurable (ψ : twistedCentralizer θ δ → twistedCentralizer (MonoidHom.id Y) γ) :=
      ψ.continuous.measurable
    change Measure.map _ (Measure.map Pc mC) = Measure.map _ (Measure.map Qc (Measure.map ψ mC))
    rw [Measure.map_map hconj.measurable hPcm, Measure.map_map hQcm hψm,
      Measure.map_map hbc.measurable (hQcm.comp hψm)]
    congr 1
    funext c
    exact (baseChange_localCentralizerEquiv P θ hP Q δ γ hσ hγ x hx hmap c).symm
  have hmain := hconc.2 (P δ) (Q γ) ⟨x, hx⟩ hγ μδ μγ _ _ hc₁ hc₂ hassoc
  rw [sigmaOrbitalIntegral_map_sigmaCosetHomeomorph, orbitalIntegral_map_glCosetHomeomorph]
    at hmain
  exact hmain

end Integrals

end Transport

end Langlands.BaseChange
