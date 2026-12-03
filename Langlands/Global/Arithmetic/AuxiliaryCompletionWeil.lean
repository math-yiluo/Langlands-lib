import Langlands.LocalFactor.BrauerKernel.ConjugateTransport
import Langlands.Weil.Local.ExtensionWeilRangeConjugation
import Langlands.Weil.Local.ExtensionWeilEquiv
import Langlands.Weil.Local.IntermediateWeil
import Langlands.VirtualRepresentation.ExactInductionConjugation

/-! # Comparison of auxiliary Weil inductions across a completion square -/

noncomputable section

set_option autoImplicit false

universe uK uC uD uW

namespace Langlands.Global

open Weil.Local LocalClassField LocalFactor.CommonClosure
open LocalFactor.NonabelianBrauer VirtualRepresentation.ExactGrothendieckGroup

section Tower

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (C : PadicField.{uC} p)
  (D : PadicField.{uD} p) (f : K.Carrier ≃ₐ[Padic p] C.Carrier)
  (g : C.Carrier →ₐ[Padic p] D.Carrier)

set_option maxHeartbeats 600000 in
/-- The composite across a tower differs from the direct Weil map by the absolute
Galois conjugation comparing the chosen algebraic closure isomorphisms. -/
theorem exists_extensionWeilEquiv_comp_eq_conjugation :
    ∃ σ : Gal(AlgebraicClosure K.Carrier/K.Carrier), ∀ y : localWeilGroup D,
      extensionWeilEquiv K C f (extensionWeilMap C D g y) =
        galoisConjugationWeil K σ (extensionWeilMap K D (g.comp f.toAlgHom) y) := by
  let e₁ := extensionClosureEquiv K C f.toAlgHom
  let e₂ := extensionClosureEquiv C D g
  let e₃ := extensionClosureEquiv K D (g.comp f.toAlgHom)
  let σ : Gal(AlgebraicClosure K.Carrier/K.Carrier) :=
    AlgEquiv.ofRingEquiv (f := e₃.trans (e₁.trans e₂).symm) (by
      intro a
      apply (e₁.trans e₂).injective
      change (e₁.trans e₂) ((e₁.trans e₂).symm
        (e₃ (algebraMap K.Carrier (AlgebraicClosure K.Carrier) a))) = _
      rw [RingEquiv.apply_symm_apply]
      change extensionClosureEquiv K D (g.comp f.toAlgHom) (algebraMap _ _ a) =
        extensionClosureEquiv C D g (extensionClosureEquiv K C f.toAlgHom (algebraMap _ _ a))
      simp only [extensionClosureEquiv_apply, extensionClosureLift_algebraMap, AlgHom.comp_apply])
  have hs (a : AlgebraicClosure K.Carrier) : (e₁.trans e₂) (σ a) = e₃ a :=
    (e₁.trans e₂).apply_symm_apply _
  refine ⟨σ, fun y => localProjection_injective K ?_⟩
  let σ₀ : Field.absoluteGaloisGroup K.Carrier := σ
  change extensionGaloisMap K C f.toAlgHom (extensionGaloisMap C D g (localProjection D y)) =
    σ₀ * extensionGaloisMap K D (g.comp f.toAlgHom) (localProjection D y) * σ₀⁻¹
  let τ : Gal(AlgebraicClosure D.Carrier/D.Carrier) := localProjection D y
  apply AlgEquiv.ext
  intro a
  obtain ⟨b, rfl⟩ := σ.surjective a
  apply (e₁.trans e₂).injective
  change (e₁.trans e₂) (AlgEquiv.toAlgHom
    (extensionGaloisMap K C f.toAlgHom (extensionGaloisMap C D g τ)) (σ b)) =
    (e₁.trans e₂) (σ (AlgEquiv.toAlgHom
      (extensionGaloisMap K D (g.comp f.toAlgHom) τ) (σ.symm (σ b))))
  rw [AlgEquiv.symm_apply_apply, hs]
  change extensionClosureEquiv C D g (extensionClosureEquiv K C f.toAlgHom
    (AlgEquiv.toAlgHom (extensionGaloisMap K C f.toAlgHom (extensionGaloisMap C D g τ)) (σ b))) =
    extensionClosureEquiv K D (g.comp f.toAlgHom)
      (AlgEquiv.toAlgHom (extensionGaloisMap K D (g.comp f.toAlgHom) τ) b)
  rw [extensionClosureEquiv_apply K C f.toAlgHom, extensionClosureLift_galoisMap,
    extensionClosureEquiv_apply C D g, extensionClosureLift_galoisMap,
    extensionClosureEquiv_apply K D (g.comp f.toAlgHom), extensionClosureLift_galoisMap]
  exact congrArg τ (hs b)

omit C D f g in
/-- A continuous character of the Weil group is invariant under conjugation by
an absolute Galois element. This extends inner conjugation by density. -/
theorem character_galoisConjugationWeil (χ : localWeilGroup K →ₜ* ℂˣ)
    (σ : Field.absoluteGaloisGroup K.Carrier) (w : localWeilGroup K) :
    χ (galoisConjugationWeil K σ w) = χ w := by
  let c : Field.absoluteGaloisGroup K.Carrier → localWeilGroup K :=
    fun τ => galoisConjugationWeil K τ w
  have hc : Continuous c :=
    (((continuous_id.mul continuous_const).mul continuous_inv).prodMk continuous_const).subtype_mk _
  apply (localProjection_denseRange K).induction_on
    (p := fun τ => χ (c τ) = χ w) σ (isClosed_eq (χ.continuous.comp hc) continuous_const)
  intro y
  have hy : c (localProjection K y) = y * w * y⁻¹ := localProjection_injective K rfl
  change χ (c (localProjection K y)) = χ w
  rw [hy, map_mul, map_mul, map_inv, mul_comm (χ y) (χ w), mul_inv_cancel_right]

end Tower

section Induction

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (D : PadicField.{uD} p)
  (f : K.Carrier →ₐ[Padic p] D.Carrier) (K' : Extension K)
  (b : D.Carrier ≃+* K'.field)
  (hb : ∀ a : K.Carrier, b (f a) = algebraMap K.Carrier K'.field a)

local instance : TopologicalSpace D.Carrier := D.canonicalTopologicalData.topology

include hb in
/-- A Weil element implementing an identification of the chosen image of the inducing
field with its prescribed image in the common closure. -/
private theorem exists_weil_transports_fieldEmbedding :
    ∃ τ : localWeilGroup K, ∀ x : D.Carrier,
      AlgEquiv.toAlgHom (localProjection K τ) (extensionFieldEmbedding K D f x) =
        (b x : AlgebraicClosure K.Carrier) := by
  let ψ := K'.field.val.toRingHom.comp b.toRingHom
  have hψ (x : K.Carrier) : ψ (f x) = algebraMap K.Carrier _ x := by
    change (↑(b (f x)) : AlgebraicClosure K.Carrier) = _
    rw [hb]
    rfl
  obtain ⟨σ, hσ⟩ := exists_galois_comp_extensionFieldEmbedding K D f ψ hψ
  let J := extensionIntermediateField K D f
  let U := (fun τ => σ⁻¹ * τ) ⁻¹' (J.fixingSubgroup : Set Gal(AlgebraicClosure K.Carrier/K.Carrier))
  have hU : IsOpen U := J.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  have hσU : σ ∈ U := by
    change σ⁻¹ * σ ∈ J.fixingSubgroup
    rw [inv_mul_cancel]
    exact J.fixingSubgroup.one_mem
  obtain ⟨τ, hτ⟩ := (localProjection_denseRange K).exists_mem_open hU ⟨σ, hσU⟩
  refine ⟨τ, fun x => ?_⟩
  let a := extensionFieldEmbedding K D f x
  have ha : a ∈ J := (mem_extensionIntermediateField K D f _).mpr ⟨x, rfl⟩
  let τ' : Gal(AlgebraicClosure K.Carrier/K.Carrier) := localProjection K τ
  have hfix := (IntermediateField.mem_fixingSubgroup_iff J (σ⁻¹ * τ')).mp hτ a ha
  calc τ' a = σ ((σ⁻¹ * τ') a) :=
         (σ.apply_symm_apply _).symm
    _ = σ a := congrArg σ hfix
    _ = (b x : AlgebraicClosure K.Carrier) := hσ x

include hb in
set_option maxHeartbeats 600000 in
/-- Induction of the character on the prescribed intermediate field equals induction
along the standalone Weil map when the multiplicative characters correspond. -/
theorem continuousInduce_characterClass_eq_extensionWeilMap
    (e : ReciprocityFamily K) (he : NormalizedReciprocity K e) (χ : FieldCharacter K K')
    (χD : Correspondence.QuasiCharacter D)
    (hχ : ∀ a : D.Carrierˣ, χD a = χ (Units.map b.toRingHom.toMonoidHom a)) :
    continuousInduce (weilSubgroup K K') (weilSubgroup_open K K')
        (characterClass.{uK, uW} (weilCharacter K e K' χ)) =
      continuousInduceAlong (extensionWeilMap K D f) (extensionWeilMap_isOpenEmbedding K D f)
        (characterClass.{uD, uW} (LocalFactor.RankOne.weilCharacter D
          (extensionReciprocityCandidate K D f e) χD)) := by
  obtain ⟨τ, hτ⟩ := exists_weil_transports_fieldEmbedding K D f K' b hb
  let J := extensionFiniteIntermediate K D f
  have hrange (z : AlgebraicClosure K.Carrier) : z ∈ K'.field ↔ ∃ x : D.Carrier, b x = z := by
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := b.surjective ⟨z, hz⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, rfl⟩
      exact (b x).property
  have hfield : (J.conj (localProjection K τ)).field = K'.field :=
    conj_extensionFiniteIntermediate_field K K' (fun x => (b x : AlgebraicClosure K.Carrier))
      hrange τ hτ
  have hsub (x : localWeilGroup K) : x ∈ (extensionWeilMap K D f).toMonoidHom.range ↔
      τ * x * τ⁻¹ ∈ weilSubgroup K K' := by
    constructor
    · rintro ⟨y, rfl⟩
      exact conj_extensionWeilMap_mem K K' τ hfield y
    · intro hx
      change x ∈ extensionWeilRange K D f
      rw [extensionWeilRange_eq_fixing]
      change x ∈ weilSubgroup K J
      have hx' : τ * x * τ⁻¹ ∈ weilSubgroup K (J.conj (localProjection K τ)) := by
        change _ ∈ pullbackFixingSubgroup _ (J.conj (localProjection K τ)).field _
        rwa [hfield]
      let σ : Gal(AlgebraicClosure K.Carrier/K.Carrier) := localProjection K τ
      let γ : Gal(AlgebraicClosure K.Carrier/K.Carrier) := localProjection K x
      change σ * γ * σ⁻¹ ∈ (J.field.map σ.toAlgHom).fixingSubgroup at hx'
      change γ ∈ J.field.fixingSubgroup
      rw [IntermediateField.mem_fixingSubgroup_iff] at hx' ⊢
      intro a ha
      have hsa : σ a ∈ J.field.map σ.toAlgHom := by
        rw [IntermediateField.mem_map]
        exact ⟨a, ha, rfl⟩
      apply σ.injective
      specialize hx' (σ a) hsa
      change σ (γ (σ.symm (σ a))) = σ a at hx'
      rwa [σ.symm_apply_apply] at hx'
  have hmatch : (weilCharacter K e K' χ).comp
      (conjCodRestrict (extensionWeilMap K D f) (weilSubgroup K K') τ hsub) =
        LocalFactor.RankOne.weilCharacter D (extensionReciprocityCandidate K D f e) χD := by
    apply DFunLike.ext
    intro y
    change χ (reciprocityUnits K e K' ⟨τ * extensionWeilMap K D f y * τ⁻¹, _⟩) =
      χD (LocalFactor.RankOne.reciprocityUnits D (extensionReciprocityCandidate K D f e) y)
    rw [hχ]
    congr 1
    apply Units.ext
    apply Subtype.ext
    exact reciprocityUnits_conj_extension K e he K'
      (fun x => (b x : AlgebraicClosure K.Carrier)) τ hτ hfield y
  rw [continuousInduce_characterClass_eq_along_conj (extensionWeilMap K D f)
    (extensionWeilMap_isOpenEmbedding K D f) (weilSubgroup K K') (weilSubgroup_open K K')
    τ hsub, hmatch]

end Induction

end Langlands.Global
