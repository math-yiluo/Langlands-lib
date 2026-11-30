import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapPlaceConjugacy
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapReduction
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferReduction
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalTowerStatement
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalCosets
import Langlands.ClassFieldTheory.Local.WeilReciprocityUniquenessProof

/-! # Local maps into relative Weil groups in a tower

This module proves `LocalRelativeWeilMapTowerStatement` as the theorem
`localRelativeWeilMapTower`. Let `c` be a class family compatible with restriction
(`FundamentalClass.Restriction c`, which forms `restrictionInclusion`). For finite places
`t | w | v` of a tower `F ⊆ K ⊆ E` of number fields with `E/F` Galois, a local Weil map
`ι : W_{F_v} → W_{E/F}` at `t` and a geometric reciprocity candidate `e'` for `E_t` over the
residue prime of `w` give a local Weil map `ψ : W_{K_w} → W_{E/K}` at `t` for `e'`. Its
composite with the intermediate-field inclusion is `ι` along `W_{K_w} → W_{F_v}`,
conjugated by an element of `W_{E/F}`.

The chosen algebraic closures of `F_v`, `K_w` and `E_t` give two embeddings of `E_t` into
`\bar{F_v}`: the direct one, and the one through `\bar{K_w}`. They differ by the absolute
Galois element `FiniteGaloisTower.towerCorrection`. Let `τ` be its image in `Gal(E/F)` and
`s₀ ∈ W_{E/F}` a lift of `τ`. Conjugation by `s₀⁻¹`, that is `x ↦ s₀⁻¹ * x * s₀`, sends
`ι` on the image of `W_{K_w}` into the image of `W_{E/K}`; the witness of the statement is
`s₀⁻¹`.
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open NumberField Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.AdelicFunctoriality Langlands.Weil.Local
open LocalFactor.RankOne LocalClassField FundamentalClass
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

attribute [local instance] relativeGaloisTopology

section PrimeTransport

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (v : Langlands.Global.FinitePlace F) (w : Langlands.Global.FinitePlace K)
  [w.asIdeal.LiesOver v.asIdeal]
  {p : ℕ} [Fact p.Prime] (hv : residuePrime v = p)

/-- The completion embedding with both scalar structures indexed by `p`. -/
def completionPadicAlgHomAt :
    letI := (padicFieldAt v hv).algebra
    letI := (padicFieldAt w ((residuePrime_eq v w).trans hv)).algebra
    (padicFieldAt v hv).Carrier →ₐ[Padic p]
      (padicFieldAt w ((residuePrime_eq v w).trans hv)).Carrier := by
  subst p
  exact completionPadicAlgHom v w

@[simp]
theorem completionPadicAlgHomAt_apply (x : v.adicCompletion F) :
    completionPadicAlgHomAt v w hv x = FiniteExtension.completionMap v w x := by
  subst p
  rfl

/-- The Galois projection is unchanged by prime transport. -/
theorem localProjection_padicFieldAtWeilEquiv
    (x : localWeilGroup (padicFieldAt v hv)) :
    localProjection (padicField v) (padicFieldAtWeilEquiv v hv x) =
      localProjection (padicFieldAt v hv) x := by
  subst p
  rfl

/-- The closure isomorphism along the transported completion embedding is the one along
the completion embedding of the canonical packages. -/
private theorem extensionClosureEquiv_completionPadicAlgHomAt :
    extensionClosureEquiv (padicFieldAt v hv) (padicFieldAt w ((residuePrime_eq v w).trans hv))
      (completionPadicAlgHomAt v w hv) =
      extensionClosureEquiv (padicField v) (towerPadicField v w) (completionPadicAlgHom v w) := by
  subst p
  rfl

/-- The local Weil map along the transported completion embedding is `completionWeilMap`
up to prime transport on both sides. -/
private theorem completionWeilMap_padicFieldAtWeilEquiv
    (x : localWeilGroup (padicFieldAt w ((residuePrime_eq v w).trans hv))) :
    padicFieldAtWeilEquiv v hv
      (extensionWeilMap (padicFieldAt v hv)
        (padicFieldAt w ((residuePrime_eq v w).trans hv)) (completionPadicAlgHomAt v w hv) x) =
      completionWeilMap v w ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm
        (padicFieldAtWeilEquiv w ((residuePrime_eq v w).trans hv) x)) := by
  subst p
  change completionWeilMap v w x =
    completionWeilMap v w ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm
      (padicFieldAtWeilEquiv w (residuePrime_eq v w) x))
  rw [ContinuousMulEquiv.symm_apply_apply]

end PrimeTransport

section ReciprocityTransport

variable {K : Type u} [Field K] [NumberField K] (w : Langlands.Global.FinitePlace K)
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : residuePrime w = p) (hq : residuePrime w = q)

/-- Two geometric reciprocity candidates for the same completion, packaged over equal
primes, agree after prime transport of the local Weil group. -/
private theorem reciprocityUnits_padicFieldAtWeilEquiv
    {e : ReciprocityCandidate (padicFieldAt w hp)} {e' : ReciprocityCandidate (padicFieldAt w hq)}
    (he : GeometricWeilReciprocityRelation (padicFieldAt w hp)
      (padicFieldAt w hp).canonicalTopologicalData e)
    (he' : GeometricWeilReciprocityRelation (padicFieldAt w hq)
      (padicFieldAt w hq).canonicalTopologicalData e')
    (x : localWeilGroup (padicFieldAt w hp)) :
    reciprocityUnits (padicFieldAt w hp) e x =
      reciprocityUnits (padicFieldAt w hq) e'
        ((padicFieldAtWeilEquiv w hq).symm (padicFieldAtWeilEquiv w hp x)) := by
  subst p
  subst q
  rw [ContinuousMulEquiv.symm_apply_apply,
    geometricWeilReciprocityUniqueness (residuePrime w) (padicField w) _ e e' he he']

end ReciprocityTransport

section Tower

variable {F K E : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  (v : Langlands.Global.FinitePlace F) (w : Langlands.Global.FinitePlace K)
  (t : Langlands.Global.FinitePlace E)
  [w.asIdeal.LiesOver v.asIdeal] [t.asIdeal.LiesOver w.asIdeal] [t.asIdeal.LiesOver v.asIdeal]

/-- The completion embeddings `F_v → K_w → E_t` compose to `F_v → E_t`. -/
private theorem completionPadicAlgHomAt_comp :
    letI := (padicField v).algebra
    letI := (towerPadicField v w).algebra
    letI := (towerPadicField v t).algebra
    (completionPadicAlgHomAt w t (residuePrime_eq v w)).comp (completionPadicAlgHom v w) =
      completionPadicAlgHom v t := by
  let := (padicField v).algebra
  let := (towerPadicField v w).algebra
  let := (towerPadicField v t).algebra
  apply AlgHom.ext
  intro x
  rw [AlgHom.comp_apply, completionPadicAlgHomAt_apply]
  exact DFunLike.congr_fun (CompletionTower.completionMap_comp v w t) x

/-- The element of `Gal(\bar{F_v}/F_v)` comparing the closure isomorphism
`\bar{F_v} → \bar{E_t}` along `F_v → E_t` with the composite through `\bar{K_w}`. -/
private def completionTowerCorrection : Field.absoluteGaloisGroup (v.adicCompletion F) :=
  FiniteGaloisTower.towerCorrection (padicField v) (towerPadicField v w) (towerPadicField v t)
    (completionPadicAlgHom v w) (completionPadicAlgHomAt w t (residuePrime_eq v w))

/-- The correction followed by the closure lift to `\bar{K_w}` carries the direct embedding
`E_t → \bar{F_v}` to the embedding `E_t → \bar{K_w}`. -/
private theorem extensionClosureLift_completionTowerCorrection (x : t.adicCompletion E) :
    extensionClosureLift (padicField v) (towerPadicField v w) (completionPadicAlgHom v w)
      (AlgEquiv.toAlgHom (completionTowerCorrection v w t) (completionClosureEmbedding v t x)) =
      completionClosureEmbedding w t x := by
  let g := completionPadicAlgHomAt w t (residuePrime_eq v w)
  apply (extensionClosureEquiv (towerPadicField v w) (towerPadicField v t) g).injective
  change FiniteGaloisTower.compositeClosureEquiv (padicField v)
    (towerPadicField v w) (towerPadicField v t) (completionPadicAlgHom v w) g
      (AlgEquiv.toAlgHom (completionTowerCorrection v w t) (completionClosureEmbedding v t x)) = _
  rw [completionTowerCorrection, FiniteGaloisTower.compositeClosureEquiv_towerCorrection,
    completionPadicAlgHomAt_comp]
  change extensionClosureEquiv (padicField v) (towerPadicField v t)
      (completionPadicAlgHom v t) (completionClosureEmbedding v t x) =
    extensionClosureEquiv (padicFieldAt w (residuePrime_eq v w))
      (padicFieldAt t ((residuePrime_eq w t).trans (residuePrime_eq v w)))
      (completionPadicAlgHomAt w t (residuePrime_eq v w)) (completionClosureEmbedding w t x)
  rw [extensionClosureEquiv_completionPadicAlgHomAt w t (residuePrime_eq v w),
    extensionClosureEquiv_apply, extensionClosureEquiv_apply]
  exact (extensionClosureLift_fieldEmbedding (padicField v) (towerPadicField v t)
    (completionPadicAlgHom v t) x).trans
    (extensionClosureLift_fieldEmbedding (padicField w) (towerPadicField w t)
      (completionPadicAlgHom w t) x).symm

/-- Prime transport between the two packages of `E_t`, over the residue primes of `v`
and `w`. -/
private def towerWeilEquiv :
    localWeilGroup (towerPadicField v t) ≃ₜ* localWeilGroup (towerPadicField w t) :=
  (padicFieldAtWeilEquiv t (residuePrime_eq v t)).trans
    (padicFieldAtWeilEquiv t (residuePrime_eq w t)).symm

/-- The composite `W_{E_t} → W_{K_w} → W_{F_v}` is the direct map `W_{E_t} → W_{F_v}`
followed by Galois conjugation by the correction. -/
private theorem completionWeilMap_tower (y : localWeilGroup (towerPadicField v t)) :
    completionWeilMap v w ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm
      (completionWeilMap w t (towerWeilEquiv v w t y))) =
    galoisConjugationWeil (padicField v) (completionTowerCorrection v w t)
      (completionWeilMap v t y) := by
  have h := completionWeilMap_padicFieldAtWeilEquiv w t (residuePrime_eq v w) y
  have h' := congrArg (padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm h
  rw [ContinuousMulEquiv.symm_apply_apply] at h'
  change extensionWeilMap (towerPadicField v w) (towerPadicField v t)
    (completionPadicAlgHomAt w t (residuePrime_eq v w)) y = _ at h'
  change completionWeilMap v w (_ : localWeilGroup (towerPadicField v w)) = _
  unfold towerWeilEquiv
  rw [ContinuousMulEquiv.trans_apply, ← h']
  exact (FiniteGaloisTower.extensionWeilMap_comp (padicField v) (towerPadicField v w)
    (towerPadicField v t) (completionPadicAlgHom v w)
    (completionPadicAlgHomAt w t (residuePrime_eq v w)) y).trans (by
      rw [completionPadicAlgHomAt_comp]
      rfl)

omit [Algebra F K] [IsScalarTower F K E] [w.asIdeal.LiesOver v.asIdeal] in
/-- Geometric reciprocity for the two packages of `E_t` agrees under prime transport. -/
private theorem reciprocityUnits_towerWeilEquiv
    {e : ReciprocityCandidate (towerPadicField v t)}
    {e' : ReciprocityCandidate (towerPadicField w t)}
    (he : GeometricWeilReciprocityRelation (towerPadicField v t)
      (towerPadicField v t).canonicalTopologicalData e)
    (he' : GeometricWeilReciprocityRelation (towerPadicField w t)
      (towerPadicField w t).canonicalTopologicalData e')
    (y : localWeilGroup (towerPadicField v t)) :
    reciprocityUnits (towerPadicField v t) e y =
      reciprocityUnits (towerPadicField w t) e' (towerWeilEquiv v w t y) :=
  reciprocityUnits_padicFieldAtWeilEquiv t (residuePrime_eq v t) (residuePrime_eq w t)
    he he' y

variable [IsGalois F E]

/-- `E_t/F_v` is Galois for the algebra structure of the completion embedding. -/
private theorem isGalois_completionExtension :
    letI := extensionAlgebra (padicField v) (towerPadicField v t) (completionPadicAlgHom v t)
    IsGalois (v.adicCompletion F) (t.adicCompletion E) :=
  isGalois_adicCompletion v t

/-- The restriction of the correction to `Gal(E_t/F_v)`. -/
private def completionTowerRestriction :
    t.adicCompletion E ≃ₐ[v.adicCompletion F] t.adicCompletion E :=
  finiteGaloisRestriction (padicField v) (towerPadicField v t) (completionPadicAlgHom v t)
    (isGalois_completionExtension v t) (completionTowerCorrection v w t)

/-- The image of the correction in `Gal(E/F)`. -/
private abbrev completionTowerAut : E ≃ₐ[F] E :=
  decompositionHom v t (completionTowerRestriction v w t)

/-- The closure lift to `\bar{K_w}` of `j_v ∘ τ` is the embedding `E → \bar{K_w}`
through `E_t`, where `τ = completionTowerAut v w t` and `j_v = closurePlaceEmbedding v t`. -/
private theorem extensionClosureLift_completionTowerAut (a : E) :
    extensionClosureLift (padicField v) (towerPadicField v w) (completionPadicAlgHom v w)
        (closurePlaceEmbedding v t (completionTowerAut v w t a)) =
      closurePlaceEmbedding w t a := by
  change extensionClosureLift (padicField v) (towerPadicField v w) (completionPadicAlgHom v w)
      (completionClosureEmbedding v t
        (algebraMap E (t.adicCompletion E) (completionTowerAut v w t a))) = _
  rw [algebraMap_decompositionHom]
  have h := finiteGaloisRestriction_apply (padicField v) (towerPadicField v t)
    (completionPadicAlgHom v t) (isGalois_completionExtension v t)
    (completionTowerCorrection v w t) (algebraMap E (t.adicCompletion E) a)
  change completionClosureEmbedding v t
      (completionTowerRestriction v w t (algebraMap E (t.adicCompletion E) a)) = _ at h
  rw [h]
  exact extensionClosureLift_completionTowerCorrection v w t _

/-- If `s ∈ W_{E/F}` lies over `τ = completionTowerAut v w t`, then `s⁻¹` represents the
place `w` of `K`: its coset embedding is the place embedding of `w`. -/
private theorem cosetEmbedding_inv_of_projection
    {c : FundamentalClass.ClassFamily.{u}} {s : RelativeWeilGroup c F E}
    (hs : projection c F E s = completionTowerAut v w t) (k : K) :
    cosetEmbedding c K v t s⁻¹ k = placeEmbedding v ⟨w, ‹_›⟩ k := by
  apply (extensionClosureLift (padicField v) (towerPadicField v w)
    (completionPadicAlgHom v w)).injective
  rw [cosetEmbedding_apply, map_inv, inv_inv, hs, extensionClosureLift_completionTowerAut]
  change completionClosureEmbedding w t (algebraMap E (t.adicCompletion E) (algebraMap K E k)) =
    extensionClosureLift (padicField v) (towerPadicField v w) (completionPadicAlgHom v w)
      (completionClosureEmbedding v w (algebraMap K (w.adicCompletion K) k))
  rw [← FiniteExtension.completionMap_coe w t]
  exact (completionClosureEmbedding_algebraMap w t _).trans
    (extensionClosureLift_fieldEmbedding (padicField v) (towerPadicField v w)
      (completionPadicAlgHom v w) _).symm

end Tower

section LocalMaps

variable {F K E : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois F E]
  (v : Langlands.Global.FinitePlace F) (w : Langlands.Global.FinitePlace K)
  (t : Langlands.Global.FinitePlace E)
  [w.asIdeal.LiesOver v.asIdeal] [t.asIdeal.LiesOver w.asIdeal] [t.asIdeal.LiesOver v.asIdeal]
  {c : FundamentalClass.ClassFamily.{u}} (h : FundamentalClass.Restriction c)
  {e : ReciprocityCandidate (towerPadicField v t)}
  {ι : letI := krullTopology F E; localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F E}
  (hι : IsLocalRelativeWeilMap v t e ι)
  {s : RelativeWeilGroup c F E} (hs : projection c F E s = completionTowerAut v w t)

/-- A continuous homomorphism with values in the range of a topological embedding factors
continuously through it. -/
private theorem exists_factorThrough {G H J : Type*} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
    (i : H →ₜ* J) (hi : Topology.IsEmbedding i) (f : G →ₜ* J)
    (hf : ∀ g, f g ∈ i.toMonoidHom.range) :
    ∃ g : G →ₜ* H, ∀ x, i (g x) = f x := by
  let j := InductionAlong.rangeInverse i.toMonoidHom hi.injective
  let f' := f.toMonoidHom.codRestrict i.toMonoidHom.range hf
  exact ⟨⟨j.comp f', (InductionAlong.continuous_rangeInverse i.toMonoidHom hi).comp
    (f.continuous.subtype_mk hf)⟩,
    fun x => InductionAlong.apply_rangeInverse i.toMonoidHom hi.injective (f' x)⟩

include hι hs in
/-- The conjugate by `s⁻¹` of `ι` on the image of `W_{K_w}` lies in the image of
`W_{E/K}`. -/
private theorem completionWeilMap_conj_mem
    (y : localWeilGroup (towerPadicField v w)) :
    s⁻¹ * ι (completionWeilMap v w y) * (s⁻¹)⁻¹ ∈
      (restrictionInclusion c F E K h).toMonoidHom.range := by
  let u : FinitePlacesAbove K v := ⟨w, inferInstance⟩
  let j := discreteLocalMap (c := c) (z := v) ι
  have hp (g : localWeilGroup (padicField v)) (a : E) :
      closurePlaceEmbedding v t (projection c F E (j.toMonoidHom g) a) =
        AlgEquiv.toAlgHom (localProjection (padicField v) g) (closurePlaceEmbedding v t a) :=
    hι.2.1 g a
  have hu (k : K) : cosetEmbedding c K v t s⁻¹ k = placeEmbedding v u k :=
    cosetEmbedding_inv_of_projection v w t hs k
  exact (conj_mem_range_restrictionInclusion_iff c K v t h j.toMonoidHom hp u
    s⁻¹ hu (completionWeilMap v u.1 y)).mpr ⟨y, rfl⟩

variable [IsGalois K E]

/-- The map `y ↦ s⁻¹ * j (completionWeilMap v w y) * s` on the Weil group of `K_w`. -/
private def conjCompletionMap
    (j : localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F E)
    (s : RelativeWeilGroup c F E) :
    localWeilGroup (towerPadicField v w) →ₜ* RelativeWeilGroup c F E :=
  ⟨((MulAut.conj s⁻¹).toMonoidHom.comp j.toMonoidHom).comp
      (completionWeilMap v w).toMonoidHom,
    (continuous_const.mul (j.continuous.comp (completionWeilMap v w).continuous)).mul
      continuous_const⟩

/-- Prime transport from the canonical package of `K_w` to the package over the residue
prime of `v`. -/
private def primeChange :
    localWeilGroup (padicField w) →ₜ* localWeilGroup (towerPadicField v w) :=
  let ew := (padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm
  ⟨ew.toMonoidHom, ew.continuous⟩

include hι hs in
/-- The conjugated map factors through `restrictionInclusion`, for the discrete topology on
`Gal(E/K)`. -/
private theorem exists_towerLocalMap_discrete :
    ∃ ψ : localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E,
      ∀ g : localWeilGroup (padicField w), restrictionInclusion c F E K h (ψ g) =
        s⁻¹ * ι (completionWeilMap v w
          ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g)) * s := by
  let j := discreteLocalMap (c := c) (z := v) ι
  let f := conjCompletionMap v w j s
  let i := restrictionInclusion c F E K h
  have hm (y : localWeilGroup (towerPadicField v w)) : f y ∈ i.toMonoidHom.range :=
    completionWeilMap_conj_mem v w t h hι hs y
  obtain ⟨ψ, hψ⟩ := exists_factorThrough i
    (isOpenEmbedding_restrictionInclusion c F E K h).isEmbedding f hm
  refine ⟨ψ.comp (primeChange v w), fun g => ?_⟩
  change i (ψ (primeChange v w g)) = _
  rw [hψ]
  let y := completionWeilMap v w (primeChange v w g)
  change s⁻¹ * ι y * (s⁻¹)⁻¹ = s⁻¹ * ι y * s
  rw [inv_inv]

/-- A continuous map into `W_{E/K}` for the discrete topology on `Gal(E/K)`, read for the
Krull topology. The underlying homomorphism is unchanged. -/
private def krullLocalMap
    (j : localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E) :
    letI := krullTopology K E
    localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E :=
  let f := j.toMonoidHom
  have hf : letI := relativeGaloisTopology K E; Continuous f := j.continuous_toFun
  letI := krullTopology K E
  ⟨f, continuous_krull_of_relativeGalois c f hf⟩

include hι hs in
/-- The factorization of `exists_towerLocalMap_discrete` for the Krull topology on
`Gal(E/K)`. -/
private theorem exists_towerLocalMap :
    letI := krullTopology K E
    ∃ ψ : localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E,
      ∀ g : localWeilGroup (padicField w), restrictionInclusion c F E K h (ψ g) =
        s⁻¹ * ι (completionWeilMap v w
          ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g)) * s := by
  obtain ⟨ψ, hψ⟩ := exists_towerLocalMap_discrete v w t h hι hs
  exact ⟨krullLocalMap w ψ, hψ⟩

variable {ψ : letI := krullTopology K E; localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E}
  (hψ : ∀ g : localWeilGroup (padicField w), restrictionInclusion c F E K h (ψ g) =
    s⁻¹ * ι (completionWeilMap v w ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g)) * s)

include hι hs hψ in
/-- The Galois condition of `IsLocalRelativeWeilMap` for `ψ`. -/
private theorem towerLocalMap_projection (g : localWeilGroup (padicField w)) (a : E) :
    closurePlaceEmbedding w t (projection c K E (ψ g) a) =
      AlgEquiv.toAlgHom (localProjection (padicField w) g) (closurePlaceEmbedding w t a) := by
  let f := completionWeilMap v w ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g)
  have hm : ι f * s = s * restrictionInclusion c F E K h (ψ g) := by
    rw [hψ g]
    change ι f * s = s * (s⁻¹ * ι f * s)
    group
  have hp : projection c F E (ι f) (completionTowerAut v w t a) =
      completionTowerAut v w t (projection c K E (ψ g) a) := by
    simpa only [map_mul, AlgEquiv.mul_apply, hs, projection_restrictionInclusion,
      AlgEquiv.restrictScalars_apply] using congrArg (fun x => projection c F E x a) hm
  rw [← extensionClosureLift_completionTowerAut v w t, ← hp]
  change extensionClosureLift (padicField v) (towerPadicField v w) (completionPadicAlgHom v w)
    (completionClosureEmbedding v t
      (algebraMap E (t.adicCompletion E) (projection c F E (ι f) (completionTowerAut v w t a)))) = _
  rw [hι.2.1]
  change extensionClosureLift (padicField v) (towerPadicField v w) (completionPadicAlgHom v w)
    (AlgEquiv.toAlgHom (localProjection (padicField v) f)
      (closurePlaceEmbedding v t (completionTowerAut v w t a))) = _
  dsimp only [f]
  rw [completionWeilMap, localProjection_extensionWeilMap, extensionClosureLift_galoisMap,
    extensionClosureLift_completionTowerAut, ← localProjection_padicFieldAtWeilEquiv,
    ContinuousMulEquiv.apply_symm_apply]

include hι hs hψ in
/-- The reciprocity condition of `IsLocalRelativeWeilMap` for `ψ` and `e'`. -/
private theorem towerLocalMap_reciprocity
    {e' : ReciprocityCandidate (towerPadicField w t)}
    (he' : GeometricWeilReciprocityRelation (towerPadicField w t)
      (towerPadicField w t).canonicalTopologicalData e')
    (y : localWeilGroup (towerPadicField w t)) :
    ψ (completionWeilMap w t y) =
      (inclusion c K E (IdeleClassGroup.ofAdicCompletion (𝓞 E) E t
        (reciprocityUnits (towerPadicField w t) e' y)))⁻¹ := by
  obtain ⟨x, rfl⟩ := (towerWeilEquiv v w t).surjective y
  let x' := finiteGaloisAbsoluteConjugation (padicField v) (towerPadicField v t)
    (completionPadicAlgHom v t) (isGalois_completionExtension v t)
    (completionTowerCorrection v w t) x
  let τ := completionTowerRestriction v w t
  let a := reciprocityUnits (towerPadicField v t) e x
  have hc : completionWeilMap v t x' =
      galoisConjugationWeil (padicField v) (completionTowerCorrection v w t)
        (completionWeilMap v t x) :=
    extensionWeilMap_finiteGaloisAbsoluteConjugation (padicField v) (towerPadicField v t)
      (completionPadicAlgHom v t) (isGalois_completionExtension v t) _ _
  have hxa : reciprocityUnits (towerPadicField v t) e x' =
      Units.map τ.toRingEquiv.toMonoidHom a :=
    reciprocityUnits_finiteGaloisAbsoluteConjugation (padicField v) (towerPadicField v t)
      (completionPadicAlgHom v t) (isGalois_completionExtension v t) e hι.1 _ _
  have hrec : reciprocityUnits (towerPadicField w t) e' (towerWeilEquiv v w t x) = a :=
    (reciprocityUnits_towerWeilEquiv v w t hι.1 he' x).symm
  let d := inclusion c F E (IdeleClassGroup.ofAdicCompletion (𝓞 E) E t a)
  have hconj : s * d * s⁻¹ = inclusion c F E
      (IdeleClassGroup.ofAdicCompletion (𝓞 E) E t (Units.map τ.toRingEquiv.toMonoidHom a)) := by
    dsimp only [d]
    rw [conjugation, hs]
    exact congrArg (inclusion c F E)
      (relativeIdeleClassAut_decompositionHom_ofAdicCompletion v t τ a)
  apply restrictionInclusion_injective c F E K h
  rw [hψ, completionWeilMap_tower, map_inv, restrictionInclusion_inclusion, ← hc,
    hι.2.2, hxa, hrec, ← hconj]
  change s⁻¹ * (s * d * s⁻¹)⁻¹ * s = d⁻¹
  group

omit hs in
include hι in
/-- A local Weil map for the bottom field supplies one for the intermediate field.
The two maps commute with restriction after conjugation in the bottom relative Weil group. -/
theorem exists_isLocalRelativeWeilMap_tower
    (e' : ReciprocityCandidate (towerPadicField w t))
    (he' : GeometricWeilReciprocityRelation (towerPadicField w t)
      (towerPadicField w t).canonicalTopologicalData e') :
    letI := krullTopology K E
    ∃ (s' : RelativeWeilGroup c F E)
      (ψ : localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E),
      IsLocalRelativeWeilMap w t e' ψ ∧
        ∀ g : localWeilGroup (padicField w), restrictionInclusion c F E K h (ψ g) =
          s' * ι (completionWeilMap v w
            ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g)) * (s')⁻¹ := by
  obtain ⟨s, hs⟩ := projection_surjective c F E (completionTowerAut v w t)
  obtain ⟨ψ, hψ⟩ := exists_towerLocalMap v w t h hι hs
  refine ⟨s⁻¹, ψ, ⟨he', towerLocalMap_projection v w t h hι hs hψ,
    towerLocalMap_reciprocity v w t h hι hs hψ he'⟩, fun g => ?_⟩
  rw [inv_inv]
  exact hψ g

end LocalMaps

/-- **Local maps in a tower.** `LocalRelativeWeilMapTowerStatement` holds at every
universe. -/
theorem localRelativeWeilMapTower : LocalRelativeWeilMapTowerStatement.{u} := by
  intro c h F K E _ _ _ _ _ _ _ _ _ _ _ v w t _ _ _ e ι e' hι he'
  have : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  exact exists_isLocalRelativeWeilMap_tower v w t h hι e' he'

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
