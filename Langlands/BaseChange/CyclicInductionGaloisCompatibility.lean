import Langlands.BaseChange.CyclicInductionGaloisConjugacy
import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.BaseChange.TwistedVanDijk.Measures
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.RegularTransferMeasures

/-!
# Galois-invariant test functions satisfy the transfer condition of cyclic induction

Let `E/F` be a cyclic extension of nonarchimedean local fields of degree `d` with generator `σ`,
`κ` a character of `F^×` with kernel the norm group, and `f` a function on `GL_m(E)` that is
invariant under the entrywise action of `σ` and vanishes at every element whose characteristic
polynomial is reducible over `E`. Then `f` satisfies Henniart–Herb's condition
`IsKappaTransferCompatible` (Theorem 3.8 (ii)) (`isKappaTransferCompatible_of_entrywiseAut`).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

section Transport

variable {K : Type w} [Field K] {n : ℕ}

/-- A group automorphism carries the centralizer of `γ` onto the centralizer of its image. -/
theorem mem_glCentralizer_map_iff (α : GeneralLinear n K ≃* GeneralLinear n K)
    (γ x : GeneralLinear n K) : α x ∈ glCentralizer (α γ) ↔ x ∈ glCentralizer γ := by
  rw [glCentralizer_eq_centralizer, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
    ← map_mul, ← map_mul, α.injective.eq_iff]

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- A topological automorphism `α` of `GL_n(K)` identifies the centralizers of `γ` and `α γ`. -/
def glCentralizerMap (α : GeneralLinear n K ≃ₜ* GeneralLinear n K) (γ : GeneralLinear n K) :
    glCentralizer γ ≃ₜ* glCentralizer (α γ) :=
  subgroupContinuousMulEquiv α (glCentralizer γ) (glCentralizer (α γ))
    (fun x => mem_glCentralizer_map_iff α.toMulEquiv γ x)

omit [IsTopologicalRing K] in
@[simp] theorem glCentralizerMap_apply_coe (α : GeneralLinear n K ≃ₜ* GeneralLinear n K)
    (γ : GeneralLinear n K) (t : glCentralizer γ) :
    ((glCentralizerMap α γ t : glCentralizer (α γ)) : GeneralLinear n K) = α t :=
  rfl

/-- A topological automorphism `α` of `G = GL_n(K)` identifies the orbit quotients
`G_γ \ G` and `G_{α γ} \ G` of `γ` and `α γ`, sending the coset `G_γ a` to `G_{α γ} α(a)`. -/
def glOrbitQuotientMap (α : GeneralLinear n K ≃ₜ* GeneralLinear n K) (γ : GeneralLinear n K) :
    LeftQuotient (glCentralizer γ) ≃ₜ LeftQuotient (glCentralizer (α γ)) :=
  Homeomorph.Quotient.congr α.toHomeomorph (by
    intro a c
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change c * a⁻¹ ∈ glCentralizer γ ↔ α c * (α a)⁻¹ ∈ glCentralizer (α γ)
    rw [← map_inv, ← map_mul]
    exact (mem_glCentralizer_map_iff α.toMulEquiv γ _).symm)

omit [IsTopologicalRing K] in
@[simp] theorem glOrbitQuotientMap_mk (α : GeneralLinear n K ≃ₜ* GeneralLinear n K)
    (γ : GeneralLinear n K) (a : GeneralLinear n K) :
    glOrbitQuotientMap α γ (Quotient.mk _ a) = Quotient.mk _ (α a) :=
  rfl

variable [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]

instance isMulRightInvariant_map_glCentralizerMap (α : GeneralLinear n K ≃ₜ* GeneralLinear n K)
    (γ : GeneralLinear n K) (μT : Measure (glCentralizer γ)) [IsMulRightInvariant μT] :
    IsMulRightInvariant (μT.map (glCentralizerMap α γ)) :=
  isMulRightInvariant_map _ μT

/-- Transport of compatible measures along a measure-preserving topological automorphism. -/
theorem isCompatible_glCentralizerMap (α : GeneralLinear n K ≃ₜ* GeneralLinear n K)
    (γ : GeneralLinear n K) (μ : Measure (GeneralLinear n K)) (hμ : μ.map α = μ)
    (μT : Measure (glCentralizer γ)) [IsMulRightInvariant μT]
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μT ν) :
    IsCompatible (glCentralizer (α γ)) μ (μT.map (glCentralizerMap α γ))
      (ν.map (glOrbitQuotientMap α γ)) := by
  have h := isCompatible_map_equiv α (glCentralizer γ) (glCentralizer (α γ))
    (glCentralizerMap α γ) (fun _ => rfl) (glOrbitQuotientMap α γ) (fun _ => rfl) μ μT ν hν
  rwa [hμ] at h

omit [IsTopologicalRing K] [MeasurableSpace (GeneralLinear n K)]
  [BorelSpace (GeneralLinear n K)] in
/-- Orbital integrals under transport along a topological automorphism. -/
theorem orbitalIntegral_glOrbitQuotientMap (α : GeneralLinear n K ≃ₜ* GeneralLinear n K)
    (γ : GeneralLinear n K) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (f : GeneralLinear n K → ℂ) :
    orbitalIntegral (α γ) (ν.map (glOrbitQuotientMap α γ)) f = orbitalIntegral γ ν (f ∘ α) := by
  let e := (glOrbitQuotientMap α γ).toMeasurableEquiv
  have hfun : twistedOrbitFunction (MonoidHom.id _) (α γ) f ∘ e =
      twistedOrbitFunction (MonoidHom.id _) γ (f ∘ α) := by
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change f ((α a)⁻¹ * α γ * α a) = f (α (a⁻¹ * γ * a))
      rw [map_mul, map_mul, map_inv]
  change (∫ q, twistedOrbitFunction (MonoidHom.id _) (α γ) f q ∂Measure.map e ν) = _
  exact (integral_map_equiv e _).trans (congrArg (fun g => ∫ q, g q ∂ν) hfun)

end Transport

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

/-- Elements of the centralizer of a regular semisimple element commute. -/
theorem commute_of_mem_glCentralizer_of_isRegularSemisimple {K : Type w} [Field K] {n : ℕ}
    {g : GeneralLinear n K} (hg : IsRegularSemisimple g) {a c : GeneralLinear n K}
    (ha : a ∈ glCentralizer g) (hc : c ∈ glCentralizer g) : Commute a c := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at ha hc
  have ha' : Commute a.val g.val := (Commute.map (show Commute a g from ha) (Units.coeHom _))
  have hc' : Commute c.val g.val := (Commute.map (show Commute c g from hc) (Units.coeHom _))
  obtain ⟨_, _, _, hrange⟩ := regularMatrixCentralizerAlgebra K n g.val hg
  obtain ⟨p, hp⟩ := (hrange a.val).2 ha'
  obtain ⟨q, hq⟩ := (hrange c.val).2 hc'
  apply Units.ext
  change a.val * c.val = c.val * a.val
  rw [← hp, ← hq]
  exact ((Commute.all p q).map (charpolyRootEvaluation g.val)).eq

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [IsNonarchimedeanLocalField E] [IsModuleTopology F E] [TopologicalSpace F] [TopologicalSpace E]
  [FiniteDimensional F E] in
/-- A function invariant under `σ` is invariant under every power of `σ`. -/
theorem apply_entrywiseAut_pow_of_invariant {f : GeneralLinear m E → ℂ}
    (hinv : ∀ h, f (entrywiseAut σ m h) = f h) (e : ℕ) (h : GeneralLinear m E) :
    f (entrywiseAut (σ ^ e) m h) = f h := by
  induction e with
  | zero => rw [pow_zero, entrywiseAut_one_apply]
  | succ e ih => rw [pow_succ', entrywiseAut_mul_apply, hinv, ih]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [IsNonarchimedeanLocalField E] [IsModuleTopology F E] [TopologicalSpace F] [TopologicalSpace E] in
/-- The orbital integral of `f` vanishes at `γ` when `f` vanishes on the conjugacy class. -/
theorem orbitalIntegral_eq_zero_of_charpoly [TopologicalSpace E] [IsTopologicalRing E]
    {f : GeneralLinear m E → ℂ}
    (hsupp : ∀ h, f h ≠ 0 → Irreducible (h : Matrix (Fin m) (Fin m) E).charpoly)
    (γ : GeneralLinear m E) (hγ : ¬ Irreducible (γ : Matrix (Fin m) (Fin m) E).charpoly)
    (ν : Measure (LeftQuotient (glCentralizer γ))) :
    orbitalIntegral γ ν f = 0 := by
  have hzero : twistedOrbitFunction (MonoidHom.id _) γ f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change f (a⁻¹ * γ * a) = 0
      by_contra hne
      apply hγ
      have := hsupp _ hne
      rwa [show ((a⁻¹ * γ * a : GeneralLinear m E) : Matrix (Fin m) (Fin m) E).charpoly =
          (γ : Matrix (Fin m) (Fin m) E).charpoly by
        simpa only [Units.val_mul, Matrix.coe_units_inv] using
          Matrix.charpoly_units_conj' a γ.val] at this
  change (∫ q, twistedOrbitFunction (MonoidHom.id _) γ f q ∂ν) = 0
  rw [hzero]
  exact integral_zero _ _

/-- Henniart–Herb, §8.12 (the transfer condition for the symmetrized test function): a function
`f` on `GL_m(E)` that is invariant under the entrywise action of `σ` and vanishes at every element
whose characteristic polynomial is reducible over `E` satisfies the condition
`IsKappaTransferCompatible` of Theorem 3.8 (ii). -/
theorem isKappaTransferCompatible_of_entrywiseAut [Infinite F] (hσ : IsCyclicAlgebra σ d)
    (hm : 0 < m) (κ : Fˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F E)
    (b : Module.Basis (Fin d) F E) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure] {f : GeneralLinear m E → ℂ}
    (hinv : ∀ h, f (entrywiseAut σ m h) = f h)
    (hsupp : ∀ h, f h ≠ 0 → Irreducible (h : Matrix (Fin m) (Fin m) E).charpoly) :
    IsKappaTransferCompatible b κ σ e₀ μH f := by
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  intro x γ γ' hreg hx μT _ _ μT' _ _ ν ν' hc hc' hmap
  by_cases hirr : Irreducible (γ : Matrix (Fin m) (Fin m) E).charpoly
  swap
  · have hirr' : ¬ Irreducible (γ' : Matrix (Fin m) (Fin m) E).charpoly := by
      intro h'
      have hreg' : IsRegularSemisimple (restrictionEmbedding b m γ') := by
        rw [hx]
        exact (isRegularSemisimple_conj_iff x _).2 hreg
      have hx'' : restrictionEmbedding b m γ =
          x⁻¹⁻¹ * restrictionEmbedding b m γ' * x⁻¹ := by
        rw [hx]
        group
      obtain ⟨e, k, hk⟩ := exists_conj_entrywiseAut_of_restriction_conj (s := γ') (γ' := γ)
        hσ b hm h' hreg' hx''
      apply hirr
      rw [hk, charpoly_glConj, irreducible_charpoly_entrywiseAut_iff]
      exact h'
    rw [orbitalIntegral_eq_zero_of_charpoly hsupp γ hirr ν,
      orbitalIntegral_eq_zero_of_charpoly hsupp γ' hirr' ν', mul_zero]
  obtain ⟨e, k, hk⟩ := exists_conj_entrywiseAut_of_restriction_conj hσ b hm hirr hreg hx
  set α := TwistedVanDijk.entrywiseContinuousAut (σ ^ (e : ℕ)) m with hα
  have hk' : γ' = twistedConj (MonoidHom.id _) k (α γ) := hk
  clear hk
  subst hk'
  -- Transport of the measures from `γ` to `α γ`, then to `k⁻¹ (α γ) k`.
  have hμα : μH.map α = μH := TwistedVanDijk.map_entrywiseAut_eq (σ ^ (e : ℕ)) μH
  have hc₁ := isCompatible_glCentralizerMap α γ μH hμα μT ν hc
  have : IsMulRightInvariant ((μT.map (glCentralizerMap α γ)).map
      (BaseChange.twistedCentralizerConj (MonoidHom.id _) (α γ) k)) :=
    isMulRightInvariant_map _ _
  have hc₂ := isCompatible_map_twistedConj (MonoidHom.id _) (α γ) k
    (μT.map (glCentralizerMap α γ))
    ((μT.map (glCentralizerMap α γ)).map
      (BaseChange.twistedCentralizerConj (MonoidHom.id _) (α γ) k)) μH rfl _ hc₁
  have hO₂ : orbitalIntegral (twistedConj (MonoidHom.id _) k (α γ))
      ((ν.map (glOrbitQuotientMap α γ)).map
        (twistedOrbitQuotientConj (MonoidHom.id _) (α γ) k)) f = orbitalIntegral γ ν f := by
    have h1 := (twistedOrbitalIntegral_map_conj (MonoidHom.id _) (α γ) k
      (ν.map (glOrbitQuotientMap α γ)) f).2
    have h2 := orbitalIntegral_glOrbitQuotientMap α γ ν f
    have h3 : f ∘ α = f := funext fun g => apply_entrywiseAut_pow_of_invariant hinv e g
    rw [h3] at h2
    exact h1.trans h2
  -- The centralizer measures agree after embedding in `GL_{md}(F)`.
  have hclosed : ∀ δ : GeneralLinear m E, IsClosed (glCentralizer δ : Set (GeneralLinear m E)) :=
    fun δ => TraceFormula.isClosed_twistedCentralizer (MonoidHom.id _) continuous_id δ
  have hemb : ∀ δ : GeneralLinear m E, MeasurableEmbedding
      (fun t : glCentralizer δ => restrictionEmbedding b m (t : GeneralLinear m E)) := fun δ =>
    ((isClosedEmbedding_restrictionEmbedding b).comp
      (hclosed δ).isClosedEmbedding_subtypeVal).measurableEmbedding
  set S := restrictionGaloisUnit b (σ ^ (e : ℕ)) m with hS
  set K := restrictionEmbedding b m k with hK
  have hx' : K⁻¹ * (S * restrictionEmbedding b m γ * S⁻¹) * K =
      x⁻¹ * restrictionEmbedding b m γ * x := by
    rw [← hx]
    change _ = restrictionEmbedding b m (k⁻¹ * entrywiseAut (σ ^ (e : ℕ)) m γ * k)
    rw [map_mul, map_mul, map_inv, restrictionEmbedding_entrywiseAut]
  have hcmem : x * K⁻¹ * S ∈ glCentralizer (restrictionEmbedding b m γ) := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    calc x * K⁻¹ * S * restrictionEmbedding b m γ
        = x * (K⁻¹ * (S * restrictionEmbedding b m γ * S⁻¹) * K) * (K⁻¹ * S) := by group
      _ = x * (x⁻¹ * restrictionEmbedding b m γ * x) * (K⁻¹ * S) := by rw [hx']
      _ = restrictionEmbedding b m γ * (x * K⁻¹ * S) := by group
  have hpt : ∀ t : glCentralizer γ,
      restrictionEmbedding b m ((BaseChange.twistedCentralizerConj (MonoidHom.id _) (α γ) k
        (glCentralizerMap α γ t) : GeneralLinear m E)) =
        x⁻¹ * restrictionEmbedding b m (t : GeneralLinear m E) * x := by
    intro t
    have hT : restrictionEmbedding b m (t : GeneralLinear m E) ∈
        glCentralizer (restrictionEmbedding b m γ) := by
      rw [← glCentralizer_map_restrictionEmbedding b γ hreg]
      exact Subgroup.mem_map_of_mem _ t.2
    have hcomm := commute_of_mem_glCentralizer_of_isRegularSemisimple hreg hcmem hT
    rw [BaseChange.twistedCentralizerConj_apply_coe, glCentralizerMap_apply_coe, map_mul, map_mul,
      map_inv, show α (t : GeneralLinear m E) = entrywiseAut (σ ^ (e : ℕ)) m t from rfl,
      restrictionEmbedding_entrywiseAut]
    calc K⁻¹ * (S * restrictionEmbedding b m t * S⁻¹) * K
        = K⁻¹ * S * ((x * K⁻¹ * S)⁻¹ * ((x * K⁻¹ * S) * restrictionEmbedding b m t)) *
            S⁻¹ * K := by group
      _ = K⁻¹ * S * ((x * K⁻¹ * S)⁻¹ * (restrictionEmbedding b m t * (x * K⁻¹ * S))) *
            S⁻¹ * K := by rw [hcomm.eq]
      _ = x⁻¹ * restrictionEmbedding b m t * x := by group
  have hm₁ : Measurable (BaseChange.twistedCentralizerConj (MonoidHom.id _) (α γ) k) :=
    (BaseChange.twistedCentralizerConj _ _ _).continuous.measurable
  have hm₂ : Measurable (glCentralizerMap α γ) := (glCentralizerMap α γ).continuous.measurable
  have hmap₂ : Measure.map
      (fun t : glCentralizer (twistedConj (MonoidHom.id _) k (α γ)) =>
        restrictionEmbedding b m (t : GeneralLinear m E))
      ((μT.map (glCentralizerMap α γ)).map
        (BaseChange.twistedCentralizerConj (MonoidHom.id _) (α γ) k)) =
      Measure.map (fun t : glCentralizer γ =>
        x⁻¹ * restrictionEmbedding b m (t : GeneralLinear m E) * x) μT := by
    rw [Measure.map_map (hemb _).measurable hm₁,
      Measure.map_map ((hemb _).measurable.comp hm₁) hm₂]
    congr 1
    funext t
    exact hpt t
  have hμT : μT' = (μT.map (glCentralizerMap α γ)).map
      (BaseChange.twistedCentralizerConj (MonoidHom.id _) (α γ) k) := by
    rw [← (hemb _).comap_map μT', ← (hemb _).comap_map
      ((μT.map (glCentralizerMap α γ)).map
        (BaseChange.twistedCentralizerConj (MonoidHom.id _) (α γ) k)), hmap, hmap₂]
  have hν : ν' = (ν.map (glOrbitQuotientMap α γ)).map
      (twistedOrbitQuotientConj (MonoidHom.id _) (α γ) k) :=
    IsCompatible.unique (hclosed _) hc' (hμT ▸ hc₂)
  -- The transfer factors and the character.
  have hΔ : inductionTransferFactor b κ σ e₀ (twistedConj (MonoidHom.id _) k (α γ)) =
      ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ (e : ℕ) *
        inductionTransferFactor b κ σ e₀ γ := by
    change inductionTransferFactor b κ σ e₀ (k⁻¹ * entrywiseAut (σ ^ (e : ℕ)) m γ * k) = _
    rw [inductionTransferFactor_conj, inductionTransferFactor_entrywiseAut_pow hσ]
  have hΔ0 : inductionTransferFactor b κ σ e₀ γ ≠ 0 :=
    inductionTransferFactor_ne_zero hσ b κ he hfix ⟨γ, hreg⟩
  have hdet : κ (GeneralLinear.determinant x) = κ (inductionSign (F := F) m d) ^ (e : ℕ) := by
    have h1 : κ (GeneralLinear.determinant (x * K⁻¹ * S)) = 1 :=
      kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ hreg hcmem
    have h2 : κ (GeneralLinear.determinant K) = 1 := by
      rw [← MonoidHom.mem_ker, hK, determinant_restrictionEmbedding, hκ]
      exact ⟨_, rfl⟩
    have h3 : GeneralLinear.determinant S = inductionSign (F := F) m d ^ (e : ℕ) := by
      rw [hS, restrictionGaloisUnit_pow, map_pow]
      congr 1
      apply Units.ext
      rw [determinant_restrictionGaloisUnit hσ b]
      simp [inductionSign]
    have hs : (inductionSign (F := F) m d)⁻¹ = inductionSign (F := F) m d := by
      rw [inductionSign, ← inv_pow, inv_neg_one]
    have hsplit : GeneralLinear.determinant x =
        GeneralLinear.determinant (x * K⁻¹ * S) * (GeneralLinear.determinant S)⁻¹ *
          GeneralLinear.determinant K := by
      rw [← map_inv GeneralLinear.determinant S, ← map_mul GeneralLinear.determinant,
        ← map_mul GeneralLinear.determinant]
      congr 1
      group
    rw [hsplit, map_mul κ, map_mul κ, map_inv κ, h1, h2, h3, one_mul, mul_one, ← map_inv,
      ← inv_pow, hs, map_pow]
  rw [hν, hO₂, hΔ, hdet, Circle.coe_pow]
  have hz : ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  field_simp

end Main

end Langlands.BaseChange
