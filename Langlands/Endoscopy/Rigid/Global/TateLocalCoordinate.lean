import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Endoscopy.Rigid.Global.TateSigns
import Langlands.Endoscopy.Rigid.Global.FiniteLocalComparisonStatement
import Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalCocycle

/-! # Reading the local fundamental class in Tate's idèle cocycle -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open ClassFieldTheory.Local ProfiniteCohomology
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E

attribute [local instance] quotientIdeleAction localIdeleAction

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

section Infinite

variable (z : InfinitePlace F)
local notation "w" => realPlace ι E z
local notation "L" => AlgebraicClosure z.Completion

private theorem exists_complex_map :
    ∃ e : (w).Completion →+* ℂ, Continuous e ∧
      ∀ x : E, e (algebraMap E (w).Completion x) = realComplexEmbedding ι E z x := by
  let j := InfinitePlace.Completion.extensionEmbedding w
  have hj : Continuous j := (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous
  rcases InfinitePlace.mk_eq_iff.mp (show InfinitePlace.mk (w).embedding =
      InfinitePlace.mk (realComplexEmbedding ι E z) from InfinitePlace.mk_embedding w) with h | h
  · exact ⟨j, hj, fun x => (extensionEmbedding_algebraMap w x).trans (DFunLike.congr_fun h x)⟩
  · refine ⟨(starRingEnd ℂ).comp j, continuous_star.comp hj, fun x => ?_⟩
    rw [RingHom.comp_apply, show j (algebraMap E (w).Completion x) = _ from
      extensionEmbedding_algebraMap w x, ← h]
    rfl

private def complexMap := (exists_complex_map ι i z).choose

private theorem complexMap_coe (x : E) :
    complexMap ι i z (algebraMap E (w).Completion x) = closureToComplex z (ι.infinite z x) :=
  (exists_complex_map ι i z).choose_spec.2 x

private def archMap : (w).Completion →+* L :=
  (closureEquivComplex z).symm.toRingHom.comp (complexMap ι i z)

private theorem archMap_spec (a : (w).Completion) :
    closureToComplex z (archMap ι i z a) = complexMap ι i z a :=
  (closureEquivComplex z).apply_symm_apply _

private theorem archMap_smul (σ : Gal(L/z.Completion)) (x : J) :
    archMap ι i z (ideleInfiniteCoordinate w (relativeIdeleAut F E (realRestrict ι E z σ) x)) =
      σ (archMap ι i z (ideleInfiniteCoordinate w x)) := by
  let g := realRestrict ι E z σ
  have hw : infinitePlaceEquiv g.toRingEquiv w = w := by
    by_cases h : (QuotientGroup.mk σ : (i.atPlace ι (.inl z)).Quot) = 1
    · have hg : g = 1 := by rw [show g = _ from (i.toGal_infinite ι z σ).symm, h, map_one]
      rw [infinitePlaceEquiv_eq_self_iff, hg]
      exact one_mem _
    · rw [infinitePlaceEquiv_eq_self_iff]
      apply mem_stabilizer_of_isConj
      rw [show g = _ from (i.toGal_infinite ι z σ).symm]
      exact i.infinite_isConj ι z h
  obtain ⟨f, hf, hs⟩ : ∃ f : ℂ → ℂ, Continuous f ∧ ∀ a, closureToComplex z (σ a) =
      f (closureToComplex z a) := by
    rcases closureToComplex_comp_eq z σ with h | ⟨_, h⟩
    · exact ⟨id, continuous_id, h⟩
    · exact ⟨star, continuous_star, h⟩
  apply (closureToComplex z).injective
  rw [hs, archMap_spec, archMap_spec, ideleInfiniteCoordinate_relativeIdeleAut]
  let e := complexMap ι i z
  have he : Continuous e := (exists_complex_map ι i z).choose_spec.1
  have H : ∀ (a : InfinitePlace E) (h : a = w), ∃ k : a.Completion →+* ℂ,
      Continuous k ∧ (∀ b : E, k (algebraMap E a.Completion b) = closureToComplex z (ι.infinite z b)) ∧
      k (ideleInfiniteCoordinate a x) = e (ideleInfiniteCoordinate w x) := by
    rintro a rfl
    exact ⟨e, he, complexMap_coe ι i z, rfl⟩
  obtain ⟨k, hk, hka, hkx⟩ := H _ hw
  change e (infiniteCompletionMap g.toRingEquiv.toRingHom w
    (ideleInfiniteCoordinate (infinitePlaceEquiv g.toRingEquiv w) x).val) = f (e (ideleInfiniteCoordinate w x))
  rw [← hkx]
  suffices ∀ a : (infinitePlaceEquiv g.toRingEquiv w).Completion,
      e (infiniteCompletionMap g.toRingEquiv.toRingHom w a) = f (k a) from this _
  intro a
  induction a using InfinitePlace.Completion.induction_on with
  | hp => exact isClosed_eq (he.comp (continuous_infiniteCompletionMap _ w)) (hf.comp hk)
  | ih b =>
    change e (infiniteCompletionMap g.toRingEquiv.toRingHom w
      (algebraMap E _ (WithAbs.ofAbs b))) = f (k (algebraMap E _ (WithAbs.ofAbs b)))
    rw [infiniteCompletionMap_coe, hka, ← hs]
    exact (complexMap_coe ι i z (g (WithAbs.ofAbs b))).trans
      (congrArg (closureToComplex z) (realPlaceEmbedding_restrictNormal ι E z σ _))

end Infinite

/-- The idèle coordinate at the chosen lift, embedded into the local closure. -/
def readIdele : (v : Place F) → J →* (AlgebraicClosure (Completion v))ˣ
  | .inl z => (Units.map (archMap ι i z).toMonoidHom).comp
      (ideleInfiniteCoordinate (realPlace ι E z))
  | .inr z => (Units.map (i.finiteEmbedding ι z).toMonoidHom).comp
      (ideleCoordinate (i.finiteAbove ι z).val)

private theorem readIdele_arch (z : InfinitePlace F) (x : J) :
    i.readIdele ι (.inl z) x = Units.map (archMap ι i z).toMonoidHom
      (ideleInfiniteCoordinate (realPlace ι E z) x) := rfl

private theorem readIdele_adic (z : HeightOneSpectrum (𝓞 F)) (x : J) :
    i.readIdele ι (.inr z) x = Units.map (i.finiteEmbedding ι z).toMonoidHom
      (ideleCoordinate (i.finiteAbove ι z).val x) := rfl

variable (v : Place F)
local notation "K" => AlgebraicClosure (Completion v)
local notation "D" => Level.Quot (i.atPlace ι v)
local notation "Γ" => Gal(K/Completion v)

/-- The coordinate agrees with the chosen embedding on principal idèles. -/
theorem readIdele_principal (x : Eˣ) :
    i.readIdele ι v (IdeleGroup.unitEmbedding (𝓞 E) E x) =
      Units.map (embedding ι v).toMonoidHom (Units.map (algebraMap E (AlgebraicClosure F)).toMonoidHom x) := by
  cases v with
  | inr z => exact Units.ext (i.finiteEmbedding_apply ι z x)
  | inl z =>
    apply Units.ext
    apply (closureToComplex z).injective
    exact (archMap_spec ι i z _).trans (complexMap_coe ι i z x)

theorem readIdele_smul (σ : Γ) (x : J) :
    i.readIdele ι v (i.quotient (decomp ι v σ) • x) = σ • i.readIdele ι v x := by
  change i.readIdele ι v (relativeIdeleAut F E (i.toGal ι v (QuotientGroup.mk σ)) x) = _
  cases v with
  | inl z =>
    rw [i.toGal_infinite ι z σ]
    exact Units.ext (archMap_smul ι i z σ x)
  | inr z =>
    rw [i.toGal_finite ι z σ, readIdele_adic, ideleCoordinate_relativeIdeleAut_decompositionHom]
    exact Units.ext (i.finiteRestriction_apply ι z σ _)

/-- The unit cocycle at the chosen lift. -/
def localUnit (d e : D) : Kˣ := i.readIdele ι v (i.tateLocal ι v (d,e))

theorem localUnit_cocycle : IsTwoCocycle (fun σ τ : Γ => i.localUnit ι v σ τ) := by
  refine ⟨(i.atPlace ι v).isLocallyConstant_quot (i.localUnit ι v), fun σ τ ρ => ?_⟩
  have h := congrArg (i.readIdele ι v) ((i.tateLocal ι v).cocycle
    (QuotientGroup.mk σ) (QuotientGroup.mk τ) (QuotientGroup.mk ρ))
  simp only [map_mul] at h
  unfold localUnit
  rw [← readIdele_smul]
  exact h.symm.trans (mul_comm _ _)

section Finite

variable (z : HeightOneSpectrum (𝓞 F))
local notation "w" => Subtype.val (i.finiteAbove ι z)
local notation "Fv" => z.adicCompletion F
local notation "Ew" => HeightOneSpectrum.adicCompletion E w
local notation "L" => AlgebraicClosure Fv
local notation "G" => Gal(L/Fv)
local notation "B" => Level.Quot (i.atPlace ι (Sum.inr z))

private theorem localUnit_finite (σ τ : G) :
    i.localUnit ι (.inr z) (QuotientGroup.mk σ) (QuotientGroup.mk τ) = Units.map (i.finiteEmbedding ι z).toMonoidHom
      (i.finiteFundamental ι z (i.finiteRestriction ι z σ, i.finiteRestriction ι z τ)) := by
  unfold localUnit
  rw [readIdele_adic, tateLocal, tateFinite]
  change Units.map _ (ideleCoordinate w (IdeleGroup.ofAdicCompletion _ _ w
    (i.finiteFundamental ι z (i.finiteDecomposition ι z (QuotientGroup.mk σ),
      i.finiteDecomposition ι z (QuotientGroup.mk τ))))) = _
  rw [ideleCoordinate_ofAdicCompletion_self, finiteDecomposition_mk, finiteDecomposition_mk]

private theorem localUnit_finite_inv :
    HasInvariant (placeInvariant (.inr z)) (fun σ τ => i.localUnit ι (.inr z) σ τ)
      (rationalClass (1 / (Nat.card B : ℚ))) := by
  change HasInvariant (finiteInvariant z) (fun σ τ : G => i.localUnit ι (.inr z)
    (QuotientGroup.mk σ) (QuotientGroup.mk τ)) _
  let _ := isGalois_adicCompletion z w
  let _ := FiniteExtension.local_finite z w
  let _ := completionAlgebra ι i.field z
  have := isScalarTower_completionAlgebra ι i.field z
  have hdeg : Nat.card B = Module.finrank Fv Ew :=
    (Nat.card_congr (i.finiteDecomposition ι z).toEquiv).trans (IsGalois.card_aut_eq_finrank _ _)
  have hr (σ : G) : i.finiteRestriction ι z σ = AlgEquiv.restrictNormalHom Ew σ := by
    apply AlgEquiv.ext
    intro x
    apply (i.finiteEmbedding ι z).injective
    exact (i.finiteRestriction_apply ι z σ x).trans (AlgEquiv.restrictNormal_commutes σ Ew x).symm
  obtain ⟨a, ha, hav⟩ := exists_cocycle_relativeToContinuous_H2π Fv Ew L
    (i.finiteFundamental ι z).toCocycle₂
  refine ⟨a, ?_, ?_⟩
  · funext t
    dsimp only
    rw [localUnit_finite ι i z (t 0) (t 1), hr, hr]
    exact hav t
  · rw [ha, unitsModuleContinuousEquiv_symm_relativeToContinuous, hdeg, one_div]
    have hI := brauerInvariantFamily_spec.{u} (residuePrime z)
    exact (finiteInvariant_unitsTowerMap z Ew (brauerInvariantFamily (residuePrime z)) hI.2
      hI.1.2.2.1 (i.finiteFundamental ι z).cohomologyClass).trans (i.finiteFundamental_spec ι z)

end Finite

section Infinite

open ArchimedeanGalois

variable (z : InfinitePlace F)
local notation "L" => AlgebraicClosure z.Completion
local notation "G" => Gal(L/z.Completion)
local notation "B" => Level.Quot (i.atPlace ι (Sum.inl z))

private theorem localUnit_arch_inv :
    HasInvariant (placeInvariant (.inl z)) (fun σ τ => i.localUnit ι (.inl z) σ τ)
      (rationalClass (1 / (Nat.card B : ℚ))) := by
  classical
  let c : G → G → Lˣ := fun a b => i.localUnit ι (.inl z) (QuotientGroup.mk a) (QuotientGroup.mk b)
  change HasInvariant (realInvariant z) c _
  by_cases h : ∀ d : B, d = 1
  · have : Subsingleton B := ⟨fun a b => (h a).trans (h b).symm⟩
    have ht : c = fun _ _ => 1 := by
      funext σ τ
      unfold c localUnit
      rw [h (QuotientGroup.mk σ), NormalizedTwoCocycle.one_left, map_one]
      rfl
    have h1 : rationalClass 1 = 0 :=
      (FundamentalClass.rationalClass_eq_zero_iff _).mpr ⟨1, by simp⟩
    rw [ht, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one, div_one, h1]
    exact hasInvariant_one (isLocalInvariant_placeInvariant (.inl z))
  push Not at h
  obtain ⟨d, hd⟩ := h
  have hcard : Nat.card B = 2 := by
    have he : (Finset.univ : Finset B) = {d,1} := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact or_iff_not_imp_right.mpr fun he => i.infinite_eq ι z he hd
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, he, Finset.card_pair hd]
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective d
  let τ : G := σ
  have hs : τ ≠ 1 := by
    intro h
    change σ = 1 at h
    exact hd (by rw [h]; rfl)
  rcases z.isReal_or_isComplex with hz | hz
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hz
    have he : τ = conj e := (eq_one_or_eq_conj e τ).resolve_left hs
    have hc : IsTwoCocycle c := i.localUnit_cocycle ι (.inl z)
    have hneg : orderTwoValue (conj e) c = -1 := by
      rw [← he, orderTwoValue]
      have h11 : c 1 1 = 1 :=
        (congrArg (i.readIdele ι (.inl z)) (i.tateLocal ι (.inl z)).normalized).trans (map_one _)
      rw [h11, mul_one]
      change i.localUnit ι (.inl z) (QuotientGroup.mk σ) (QuotientGroup.mk σ) = -1
      rw [localUnit, tateLocal, tateInfinite_nontrivial ι i z hd,
        infiniteSign, readIdele_arch, ideleInfiniteCoordinate_ofCompletion_self]
      apply Units.ext
      change archMap ι i z (-1) = -1
      rw [map_neg, map_one]
    rw [hcard, Nat.cast_ofNat, hasInvariant_iff _ hc]
    have hn := not_isTwoCoboundary_of_orderTwoValue_eq_neg_one e hc hneg
    have hn' := mt (isTwoCoboundary_iff _ hc).2 hn
    exact ite_eq_right hn'
  · exact (hs (eq_one_of_isComplex z hz τ)).elim

end Infinite

/-- The invariant is the positive reciprocal of the order of the local quotient. -/
theorem localUnit_inv : HasInvariant (placeInvariant v) (fun σ τ => i.localUnit ι v σ τ)
    (rationalClass (1 / (Nat.card D : ℚ))) := by
  cases v with
  | inl z => exact localUnit_arch_inv ι i z
  | inr z => exact localUnit_finite_inv ι i z

private theorem realPlace_under (z : InfinitePlace F) :
    (realPlace ι E z).comap (algebraMap F E) = z := by
  rw [realPlace, InfinitePlace.comap_mk, realComplexEmbedding_comp_algebraMap,
    InfinitePlace.mk_embedding]

private theorem realPlace_eq (g : Gal(E/F)) (z t : InfinitePlace F)
    (h : infinitePlaceEquiv g.toRingEquiv (realPlace ι E z) = realPlace ι E t) : z = t := by
  have hh := congrArg (fun a : InfinitePlace E => a.comap (algebraMap F E)) h
  have hw : (infinitePlaceEquiv g.toRingEquiv (realPlace ι E z)).comap (algebraMap F E) =
      (realPlace ι E z).comap (algebraMap F E) := by
    ext x
    change realPlace ι E z (g (algebraMap F E x)) = realPlace ι E z (algebraMap F E x)
    rw [g.commutes]
  exact (realPlace_under ι i z).symm.trans (hw.symm.trans (hh.trans (realPlace_under ι i t)))

private theorem finitePlace_eq (g : Gal(E/F)) (z t : HeightOneSpectrum (𝓞 F))
    (h : finitePlaceEquiv g.toRingEquiv (i.finiteAbove ι z).val = (i.finiteAbove ι t).val) : z = t := by
  have he := Langlands.Global.HeckeCharacter.finitePlaceEquiv_algEquiv_under g (i.finiteAbove ι z).val
  rw [h, finitePlacesAbove_under t (i.finiteAbove ι t), finitePlacesAbove_under z (i.finiteAbove ι z)] at he
  exact he.symm

/-- After moving a single-place idèle, its value at the chosen lift can be nontrivial
only for the same base place and the identity coset. -/
theorem readIdele_support (u : Place F) (q : i.level.Quot) (a b : (i.atPlace ι u).Quot)
    (h : i.readIdele ι v (q • i.tateLocal ι u (a,b)) ≠ 1) : u = v ∧ q ∈ (i.incl ι u).range := by
  have hg : i.galEquiv q ∈ (i.toGal ι u).range → q ∈ (i.incl ι u).range := by
    rintro ⟨d, hd⟩
    exact ⟨d, i.galEquiv.injective hd⟩
  change i.readIdele ι v (relativeIdeleAut F E (i.galEquiv q) (i.tateLocal ι u (a,b))) ≠ 1 at h
  cases u with
  | inl t =>
    by_cases ha : a = 1
    · exact (h (by rw [ha, NormalizedTwoCocycle.one_left, map_one, map_one])).elim
    by_cases hb : b = 1
    · exact (h (by rw [hb, NormalizedTwoCocycle.one_right, map_one, map_one])).elim
    rw [tateLocal, ← i.infinite_eq ι t ha hb, tateInfinite_nontrivial ι i t ha] at h
    cases v with
    | inl z =>
      have he : infinitePlaceEquiv (i.galEquiv q).toRingEquiv (realPlace ι E z) = realPlace ι E t := by
        by_contra hn
        apply h
        rw [readIdele_arch, infiniteSign,
          ideleInfiniteCoordinate_relativeIdeleAut_ofCompletion_of_ne _ hn, map_one]
        rfl
      have hzt := realPlace_eq ι i (i.galEquiv q) z t he
      subst z
      exact ⟨rfl, hg ((TateTower.infinite_range ι t ha _).mpr he)⟩
    | inr z =>
      exfalso
      apply h
      rw [readIdele_adic]
      have hf := relativeIdeleAut_finite_eq_one (i.galEquiv q) (x := i.infiniteSign ι t) rfl
      exact (congrArg (Units.map (i.finiteEmbedding ι z).toMonoidHom)
        (show ideleCoordinate (i.finiteAbove ι z).val
          (relativeIdeleAut F E (i.galEquiv q) (i.infiniteSign ι t)) = 1 from Units.ext
          (congrArg (fun x => x (i.finiteAbove ι z).val) hf))).trans (map_one _)
  | inr t =>
    let y := i.finiteFundamental ι t (i.finiteDecomposition ι t a, i.finiteDecomposition ι t b)
    let j := IdeleGroup.ofAdicCompletion (𝓞 E) E (i.finiteAbove ι t).val y
    change i.readIdele ι v (relativeIdeleAut F E (i.galEquiv q) j) ≠ 1 at h
    cases v with
    | inl z =>
      exfalso
      apply h
      have hf := relativeIdeleAut_mem_ideleInfiniteTrivial (i.galEquiv q) (x := j) rfl
      rw [readIdele_arch,
        (ideleInfinite_eq_one_iff _).mp ((mem_ideleInfiniteTrivial_iff _).mp hf), map_one]
      rfl
    | inr z =>
      have he : finitePlaceEquiv (i.galEquiv q).toRingEquiv (i.finiteAbove ι z).val =
          (i.finiteAbove ι t).val := by
        by_contra hn
        apply h
        rw [readIdele_adic]
        exact (congrArg (Units.map (i.finiteEmbedding ι z).toMonoidHom)
          (ideleCoordinate_relativeIdeleAut_ofAdicCompletion_of_ne _ _ _ hn y)).trans (map_one _)
      have hzt := finitePlace_eq ι i (i.galEquiv q) z t he
      subst z
      exact ⟨rfl, hg (by rw [toGal_range, mem_range_decompositionHom_iff]; exact he)⟩

end Langlands.Endoscopy.Rigid.Global.Index
