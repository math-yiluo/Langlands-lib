import Langlands.Cohomology.Tate.RestrictedProductNorms
import Langlands.Cohomology.Tate.CosetBlocks
import Langlands.Stabilization.Elliptic.UnramifiedTensorNorm
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.IdeleDecomposition

/-! # Invariant tensors of idèles modulo norms and corestrictions -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.IdeleTensorSupport

open CategoryTheory NumberField IsDedekindDomain
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic FundamentalClass
open Langlands.GaloisCohomology Langlands.Tate
open scoped MonoidalCategory Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

section Coordinates

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E]

omit [NumberField F] [IsGalois F E] in
/-- A finite coordinate of a translate of an idèle concentrated at an infinite place is `1`. -/
theorem ideleCoordinate_relativeIdeleAut_ofCompletion (g : E ≃ₐ[F] E)
    (q : HeightOneSpectrum (𝓞 E)) (w : InfinitePlace E) (y : (w.Completion)ˣ) :
    ideleCoordinate q (relativeIdeleAut F E g (IdeleGroup.ofCompletion (𝓞 E) E w y)) = 1 := by
  apply Units.ext
  rw [ideleCoordinate_relativeIdeleAut]
  have h : (ideleCoordinate (finitePlaceEquiv g.toRingEquiv q)
      (IdeleGroup.ofCompletion (𝓞 E) E w y) : _) = 1 := rfl
  rw [h, Units.val_one, map_one]
  rfl

omit [IsGalois F E] in
/-- The finite coordinates of the infinite semilocal section vanish additively. -/
theorem ideleCoordinateLinear_infiniteSemilocalSection (v : HeightOneSpectrum (𝓞 F))
    (q : HeightOneSpectrum (𝓞 E)) [q.asIdeal.LiesOver v.asIdeal] (w : InfinitePlace E)
    [Fintype ((E ≃ₐ[F] E) ⧸ (MulAction.stabilizer (E ≃ₐ[F] E) w).subtype.range)]
    (b : Rep.coind (MulAction.stabilizer (E ≃ₐ[F] E) w).subtype
      (infiniteLocalRepresentation F w)) :
    ideleCoordinateLinear v q ((infiniteSemilocalSection F w).hom b) = 0 := by
  rw [infiniteSemilocalSection, Shapiro.coindSum_hom_apply, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  induction c using QuotientGroup.induction_on with | H g => ?_
  exact congrArg Additive.ofMul (ideleCoordinate_relativeIdeleAut_ofCompletion g q w _)

/-- The infinite coordinates of the finite semilocal section vanish additively. -/
theorem infiniteCoordinateLinear_ideleSemilocalSection (v : HeightOneSpectrum (𝓞 F))
    (q : HeightOneSpectrum (𝓞 E)) [q.asIdeal.LiesOver v.asIdeal]
    [Fintype ((E ≃ₐ[F] E) ⧸ (decompositionHom v q).range)] (w : InfinitePlace E)
    (b : Rep.coind (decompositionHom v q)
      (unitsRepresentation (padicField v).Carrier (q.adicCompletion E))) :
    infiniteCoordinateLinear F w ((ideleSemilocalSection v q).hom b) = 0 := by
  rw [ideleSemilocalSection, Shapiro.coindSum_hom_apply, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  induction c using QuotientGroup.induction_on with | H g => ?_
  exact congrArg Additive.ofMul
    (ideleInfiniteCoordinate_relativeIdeleAut_eq_one g w (Units.ext rfl))

end Coordinates

section Blocks

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E]
  (wf : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
  [hwf : ∀ v, (wf v).asIdeal.LiesOver v.asIdeal] (wi : InfinitePlace F → InfinitePlace E)

/-- The decomposition subgroup of a block: the image of the decomposition map of the chosen
finite place, or the stabilizer of the chosen infinite place. -/
def blockSubgroup : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F → Subgroup (E ≃ₐ[F] E)
  | .inl v => (decompositionHom v (wf v)).range
  | .inr v => (MulAction.stabilizer (E ≃ₐ[F] E) (wi v)).subtype.range

/-- The semilocal section of a block. -/
def blockSection [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    (i : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F) :
    ideleBlock wf wi i ⟶ relativeIdeleRepresentation F E :=
  match i with
  | .inl v => @ideleSemilocalSection F E _ _ _ _ _ _ v (wf v) _ (hq (.inl v))
  | .inr v => @infiniteSemilocalSection F E _ _ _ _ (wi v) (hq (.inr v))

/-- The local endomorphism of a block: the single-coordinate embedding after the coordinate. -/
def blockLocal : ∀ _ : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F,
    (relativeIdeleRepresentation F E).V →ₗ[NormalizedTwoCocycle.CoefficientScalars]
      (relativeIdeleRepresentation F E).V
  | .inl v => (ideleLocalEmbedding v (wf v)).hom.toLinearMap ∘ₗ
      (ideleLocalProjection v (wf v)).hom.toLinearMap
  | .inr v => (infiniteLocalEmbedding F (wi v)).hom.toLinearMap ∘ₗ
      (infiniteLocalProjection F (wi v)).hom.toLinearMap

theorem blockLocal_comm (i : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F) (g : E ≃ₐ[F] E)
    (hg : g ∈ blockSubgroup wf wi i) (x : (relativeIdeleRepresentation F E).V) :
    blockLocal wf wi i ((relativeIdeleRepresentation F E).ρ g x) =
      (relativeIdeleRepresentation F E).ρ g (blockLocal wf wi i x) := by
  rcases i with v | v
  · exact localComposite_comm _ (ideleLocalEmbedding v (wf v)) (ideleLocalProjection v (wf v))
      g hg x
  · exact localComposite_comm _ (infiniteLocalEmbedding F (wi v)) (infiniteLocalProjection F (wi v))
      g hg x

/-- A block part of an idèle is the coset sum of the local endomorphism. -/
theorem blockSection_blockProjection [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    (i : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F) (x : (relativeIdeleRepresentation F E).V) :
    (blockSection wf wi i).hom ((ideleBlockProjection wf wi i).hom x) =
      cosetConj (relativeIdeleRepresentation F E) (blockSubgroup wf wi i) (blockLocal wf wi i) x := by
  rcases i with v | v
  · let : Fintype ((E ≃ₐ[F] E) ⧸ (decompositionHom v (wf v)).range) := hq (.inl v)
    exact coindSum_comp_hom (decompositionHom v (wf v)) (ideleLocalEmbedding v (wf v))
      (ideleLocalProjection v (wf v)) x
  · let : Fintype ((E ≃ₐ[F] E) ⧸ (MulAction.stabilizer (E ≃ₐ[F] E) (wi v)).subtype.range) :=
      hq (.inr v)
    exact coindSum_comp_hom (MulAction.stabilizer (E ≃ₐ[F] E) (wi v)).subtype
      (infiniteLocalEmbedding F (wi v)) (infiniteLocalProjection F (wi v)) x

theorem blockProjection_blockSection [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    (i : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F) (p : ideleBlock wf wi i) :
    (ideleBlockProjection wf wi i).hom ((blockSection wf wi i).hom p) = p := by
  rcases i with v | v
  · let : Fintype ((E ≃ₐ[F] E) ⧸ (decompositionHom v (wf v)).range) := hq (.inl v)
    exact ideleSemilocalProjection_ideleSemilocalSection v (wf v) p
  · let : Fintype ((E ≃ₐ[F] E) ⧸ (MulAction.stabilizer (E ≃ₐ[F] E) (wi v)).subtype.range) :=
      hq (.inr v)
    exact infiniteSemilocalProjection_infiniteSemilocalSection (wi v) p

variable (hwi : ∀ v, (wi v).comap (algebraMap F E) = v)

include hwi in
theorem blockProjection_blockSection_of_ne
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    (i i' : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F) (hne : i ≠ i') (p : ideleBlock wf wi i) :
    (ideleBlockProjection wf wi i').hom ((blockSection wf wi i).hom p) = 0 := by
  rcases i with v | v <;> rcases i' with v' | v'
  · -- two finite places
    have hvv : v ≠ v' := fun h => hne (congrArg Sum.inl h)
    let : Fintype ((E ≃ₐ[F] E) ⧸ (decompositionHom v (wf v)).range) := hq (.inl v)
    have hdiff : ∀ g : E ≃ₐ[F] E, finitePlaceEquiv g.toRingEquiv (wf v') ≠ wf v := by
      intro g hg
      have hl := Langlands.ClassFieldTheory.Global.liesOver_finitePlaceEquiv v' (wf v') g
      rw [hg] at hl
      exact hvv ((placeBelow_eq v (wf v)).symm.trans (placeBelow_eq v' (wf v)))
    have h0 := ideleSemilocalSection_comp_ideleLocalProjection_of_ne v v' (wf v) (wf v') hdiff
    apply Subtype.ext
    funext g
    change (ideleLocalProjection v' (wf v')).hom ((relativeIdeleRepresentation F E).ρ g
      ((ideleSemilocalSection v (wf v)).hom p)) = 0
    rw [← Rep.hom_comm_apply]
    exact congrArg (fun f => f.hom ((ideleBlock wf wi (.inl v)).ρ g p)) h0
  · -- a finite section and an infinite projection
    let : Fintype ((E ≃ₐ[F] E) ⧸ (decompositionHom v (wf v)).range) := hq (.inl v)
    apply Subtype.ext
    funext g
    change (infiniteLocalProjection F (wi v')).hom ((relativeIdeleRepresentation F E).ρ g
      ((ideleSemilocalSection v (wf v)).hom p)) = 0
    rw [← Rep.hom_comm_apply]
    exact infiniteCoordinateLinear_ideleSemilocalSection v (wf v) (wi v') _
  · -- an infinite section and a finite projection
    let : Fintype ((E ≃ₐ[F] E) ⧸ (MulAction.stabilizer (E ≃ₐ[F] E) (wi v)).subtype.range) :=
      hq (.inr v)
    apply Subtype.ext
    funext g
    change (ideleLocalProjection v' (wf v')).hom ((relativeIdeleRepresentation F E).ρ g
      ((infiniteSemilocalSection F (wi v)).hom p)) = 0
    rw [← Rep.hom_comm_apply]
    exact ideleCoordinateLinear_infiniteSemilocalSection v' (wf v') (wi v) _
  · -- two infinite places
    have hvv : v ≠ v' := fun h => hne (congrArg Sum.inr h)
    let : Fintype ((E ≃ₐ[F] E) ⧸ (MulAction.stabilizer (E ≃ₐ[F] E) (wi v)).subtype.range) :=
      hq (.inr v)
    have hdiff : ∀ g : E ≃ₐ[F] E, infinitePlaceEquiv g.toRingEquiv (wi v') ≠ wi v := by
      intro g hg
      exact hvv ((hwi v).symm.trans ((congrArg (fun w => w.comap (algebraMap F E)) hg).symm.trans
        ((comap_infinitePlaceEquiv g (wi v')).trans (hwi v'))))
    have h0 := infiniteSemilocalSection_comp_infiniteLocalProjection_of_ne (wi v) (wi v') hdiff
    apply Subtype.ext
    funext g
    change (infiniteLocalProjection F (wi v')).hom ((relativeIdeleRepresentation F E).ρ g
      ((infiniteSemilocalSection F (wi v)).hom p)) = 0
    rw [← Rep.hom_comm_apply]
    exact congrArg (fun f => f.hom ((ideleBlock wf wi (.inr v)).ρ g p)) h0

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

/-- Outside the ramified finite places and the infinite places, the invariants of an integral
block tensored with a free lattice are norms. -/
theorem finite_integralBlock_not_norm (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0}
      (E ≃ₐ[F] E)) [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X] :
    {i | ∃ y : (ideleIntegralBlock wf wi i ⊗ X : Rep _ _).ρ.invariants,
      y ∉ normImage (ideleIntegralBlock wf wi i ⊗ X)}.Finite := by
  refine ((finite_setOf_ramified_wf wf).image Sum.inl |>.union
    (Set.finite_range (Sum.inr : InfinitePlace F → _))).subset ?_
  rintro (v | v) ⟨y, hy⟩
  · refine Or.inl ⟨v, fun he => hy ?_, rfl⟩
    have : Module.Free NormalizedTwoCocycle.CoefficientScalars.{0}
        (Rep.res (decompositionHom v (wf v)) X) := ‹Module.Free _ X›
    have : Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0}
        (Rep.res (decompositionHom v (wf v)) X) := ‹Module.Finite _ X›
    exact RestrictedNorms.coind_tensor_mem_normImage (decompositionHom v (wf v))
      (decompositionHom_injective v (wf v)) (localUnitsRepresentation v (wf v)) X
      (fun y' => UnramifiedTensorNorm.integral_norm v (wf v) he _ y') y
  · exact Or.inr ⟨v, rfl⟩

include hwi in
/-- **Finite support of invariant idèle tensors.** For a finite free `Gal(E/F)`-lattice `X`, the
degree-zero Tate class of every invariant of `J_E ⊗ X` is a sum of corestrictions from the
decomposition groups of the chosen places. -/
theorem zeroClass_mem_iSup_range_corestriction
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    [∀ i, Fintype (blockSubgroup wf wi i)]
    (t : (relativeIdeleRepresentation F E ⊗ X : Rep _ _).ρ.invariants) :
    zeroClass (relativeIdeleRepresentation F E ⊗ X) t ∈
      ⨆ i, LinearMap.range (corestriction (blockSubgroup wf wi i)
        (relativeIdeleRepresentation F E ⊗ X) 0) := by
  classical
  obtain ⟨S, n, ht⟩ := RestrictedNorms.exists_sum_blocks (isRestrictedProduct_ideleBlock wf wi hwi)
    (blockSection wf wi) (blockProjection_blockSection wf wi)
    (blockProjection_blockSection_of_ne wf wi hwi) X (finite_integralBlock_not_norm wf wi X) t
  -- the block parts are coset norms
  let y : ∀ i, (Rep.res (blockSubgroup wf wi i).subtype
      (relativeIdeleRepresentation F E ⊗ X)).ρ.invariants := fun i =>
    tensorInvariant (blockLocal wf wi i) (fun h hh m => blockLocal_comm wf wi i h hh m) t
  have hb : ∀ i, RestrictedNorms.tensorMap X (ideleBlockProjection wf wi i ≫ blockSection wf wi i)
      t.1 = (cosetNorm (blockSubgroup wf wi i) (relativeIdeleRepresentation F E ⊗ X) (y i)).1 := by
    intro i
    rw [← cosetConj_tensor]
    have hlin : (ideleBlockProjection wf wi i ≫ blockSection wf wi i).hom.toLinearMap =
        cosetConj (relativeIdeleRepresentation F E) (blockSubgroup wf wi i) (blockLocal wf wi i) :=
      LinearMap.ext fun x => blockSection_blockProjection wf wi i x
    change TensorProduct.map _ _ t.1 = TensorProduct.map _ _ t.1
    rw [hlin]
  have ht' : t = ∑ i ∈ S, cosetNorm (blockSubgroup wf wi i)
      (relativeIdeleRepresentation F E ⊗ X) (y i) +
        normToInvariants (relativeIdeleRepresentation F E ⊗ X) n := by
    apply Subtype.ext
    rw [ht]
    simp only [Submodule.coe_add, Submodule.coe_sum, hb]
    rfl
  rw [ht', map_add, (zeroClass_eq_zero_iff _).2 ⟨n, rfl⟩, add_zero, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine Submodule.mem_iSup_of_mem i ⟨zeroClass _ (y i), ?_⟩
  exact corestrictionZero_zeroClass (blockSubgroup wf wi i) (y i)

include hwi in
/-- **Support of the image of invariant idèle tensors.** For any morphism `π` out of the idèles
and a finite free lattice `X`, the image of degree-zero Tate cohomology (written in degree
`2 + (-2)`) of `J_E ⊗ X` in that of `C ⊗ X` is contained in the sum of the corestrictions from
the decomposition groups of the chosen places. -/
theorem range_map_le_iSup_range_corestriction
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    [∀ i, Fintype (blockSubgroup wf wi i)]
    {C : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E)}
    (π : relativeIdeleRepresentation F E ⟶ C) :
    LinearMap.range ((tateCohomologyFunctor (2 + -2)).map (π ⊗ₘ 𝟙 X)).hom ≤
      ⨆ i, LinearMap.range (corestriction (blockSubgroup wf wi i) (C ⊗ X) (2 + -2)) := by
  have key : ∀ m : ℤ, m = 0 →
      LinearMap.range ((tateCohomologyFunctor m).map (π ⊗ₘ 𝟙 X)).hom ≤
        ⨆ i, LinearMap.range (corestriction (blockSubgroup wf wi i) (C ⊗ X) m) := by
    rintro m rfl
    rintro _ ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := zeroClass_surjective _ y
    have h := Submodule.mem_map_of_mem (f := ((tateCohomologyFunctor 0).map (π ⊗ₘ 𝟙 X)).hom)
      (zeroClass_mem_iSup_range_corestriction wf wi hwi X t)
    rw [Submodule.map_iSup] at h
    refine SetLike.le_def.mp (iSup_mono fun i => ?_) h
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, (corestriction_naturality (blockSubgroup wf wi i) 0 (π ⊗ₘ 𝟙 X) z).symm⟩
  exact key _ (by norm_num)

end Blocks

end Langlands.Stabilization.Elliptic.IdeleTensorSupport
