import Langlands.Representation.Plancherel.ProductInducedOrbitCoefficientSmoothness
import Langlands.Representation.Plancherel.ProductInducedOrbitFullAction

/-! # Continuity of a compact-picture coefficient in the unramified twist

For a fixed element `φ` of the compact picture `I^{K×K}_{K∩P×K∩P}(A ⊗ Ǎ)` and a fixed group
point `g`, the coefficient `E^G_P Φ_χ (g)` of the element `Φ_χ` of the product induction of
`A ⊗ χ` whose compact picture is `φ` depends continuously on `χ`, along every continuous
family of unramified characters of constant modulus. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped TensorProduct NNReal

namespace Langlands.Plancherel

open Aubert.General Induction CompactInduction

universe uG uI uV uX

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (K : OpenSubgroup G) (hP : IsClosed (P : Set G))
  (hK : IsCompact (K : Set G)) (hν : ∀ i, Continuous (ν i))
  (hr : Continuous h.projection)
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (A : SmoothRep.{0, uG, uV} ℂ M)

set_option backward.isDefEq.respectTransparency false in
/-- **The diagonal integrand of a fixed compact picture is a character value times a
constant.** For every `k ∈ K` and `g ∈ G` there are `a ∈ M` and `w ∈ ℂ`, independent of the
character, such that the diagonal integrand at `k` of the element with compact picture `φ` in
the product induction of `A ⊗ χ` is `χ(a) w`, for every unramified character `χ`. -/
theorem integrand_compactEquiv_symm_eq_character_mul
    (φ : ProductInducedCompactPicture h K A) (g : G) (k : K) :
    ∃ a : M, ∃ w : ℂ, ∀ χ : unramifiedCharacters ν,
      integrand h hU (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)) K g
          ((productInducedCompactEquiv ν h K hP hK hν hr hU hPK χ A).symm φ) k =
        (χ.val a : ℂ) * w := by
  obtain ⟨p, l, hpl⟩ := product_compact_factorization K hPK ((k : G) * g, (k : G))
  refine ⟨h.projection ⟨p.val.1, p.property.1⟩ * (h.projection ⟨p.val.2, p.property.2⟩)⁻¹,
    TensorProduct.lift (smoothDualPairing A.representation).flip
      (inducingRepresentation (h.prod h) (hU.prod hU) (productLeviObject A A.contragredient) p
        (eval _ _ φ l)), fun χ => ?_⟩
  let T := productCompactTwistTensorEquiv ν χ A
  have hev := productInducedCompactEquiv_symm_mul ν h K hP hK hν hr hU hPK χ A φ p l
  have hind := productCompactTwistTensorEquiv_inducing h hU ν χ A p (T.symm (eval _ _ φ l))
  have hpair := productCompactTwistTensorEquiv_pairing ν χ A
    (inducingRepresentation (h.prod h) (hU.prod hU)
      (productLeviObject
        (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ))
        (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)).contragredient) p
      (T.symm (eval _ _ φ l)))
  change TensorProduct.lift (smoothDualPairing
      (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)).representation).flip
      (eval _ _ ((productInducedCompactEquiv ν h K hP hK hν hr hU hPK χ A).symm φ)
        ((k : G) * g, (k : G))) = _
  rw [hpl, hev, ← hpair, hind, LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]

variable [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace P]
  (hPK' : ∀ g : G, ∃ q ∈ P, ∃ k ∈ K, g = q * k)
  (hG : ∀ g : G, Measure.modularCharacter g = 1)
  (hδ : ∀ q : P, Measure.modularCharacter q =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0))

/-- **Continuity of a compact-picture coefficient in the twist, at one point.** Let `c` be a
family of unramified characters on a first-countable space, continuous at `x₀`, whose values
all have the modulus of `c x₀`. For a fixed compact picture `φ` and a fixed `g ∈ G`, the
coefficient at `g` of the element with compact picture `φ` in the product induction of
`A ⊗ c x` is continuous in `x` at `x₀`. The proof is dominated convergence for the compact
diagonal integral (`coefficientMap_integral`): by
`integrand_compactEquiv_symm_eq_character_mul` each integrand value is `χ(a) w`, so all
integrands have the norm of the integrand at `x₀`. -/
theorem continuousAt_compactCoefficient_twist
    {X : Type uX} [TopologicalSpace X] [FirstCountableTopology X]
    (c : X → unramifiedCharacters ν) {x₀ : X} (hc : ContinuousAt c x₀)
    (hmod : ∀ x (m : M), ‖((c x).val m : ℂ)‖ = ‖((c x₀).val m : ℂ)‖)
    (hA : ∀ x, (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x))).IsAdmissible)
    (φ : ProductInducedCompactPicture h K A) (g : G) :
    ContinuousAt (fun x =>
      coefficientMap h hU (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x)))
        K hK hP hr hPK' hG hδ (hA x)
        ((productInducedCompactEquiv ν h K hP hK hν hr hU hPK (c x) A).symm φ) g) x₀ := by
  let F : X → K → ℂ := fun x =>
    integrand h hU (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x))) K g
      ((productInducedCompactEquiv ν h K hP hK hν hr hU hPK (c x) A).symm φ)
  have he : (fun x =>
      coefficientMap h hU (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x)))
        K hK hP hr hPK' hG hδ (hA x)
        ((productInducedCompactEquiv ν h K hP hK hν hr hU hPK (c x) A).symm φ) g) =
      fun x => ∫ k, F x k ∂measure K hK := by
    funext x
    exact coefficientMap_integral h hU _ K hK hP hr hPK' hG hδ (hA x) _ g
  rw [he]
  choose a w hw using integrand_compactEquiv_symm_eq_character_mul h hU ν K hP hK hν hr hPK A φ g
  have hF : ∀ x k, F x k = ((c x).val (a k) : ℂ) * w k := fun x k => hw k (c x)
  apply continuousAt_of_dominated (bound := fun k => ‖F x₀ k‖)
  · exact Eventually.of_forall fun x =>
      (integrand_integrable h hU _ K hK _ g).aestronglyMeasurable
  · refine Eventually.of_forall fun x => Eventually.of_forall fun k => ?_
    rw [hF, hF, norm_mul, norm_mul, hmod x (a k)]
  · exact (integrand_integrable h hU _ K hK _ g).norm
  · refine Eventually.of_forall fun k => ?_
    have hfun : (fun x => F x k) = fun x => ((c x).val (a k) : ℂ) * w k := funext fun x => hF x k
    rw [hfun]
    exact ((((Units.continuous_val.comp (continuous_eval_const (a k))).comp
      continuous_subtype_val).continuousAt).comp hc).mul continuousAt_const

/-- **Continuity of a compact-picture coefficient in a unitary twist.** Along a continuous
family of unitary unramified characters on a first-countable space, the coefficient at a
fixed `g` of the element with a fixed compact picture `φ` is continuous. -/
theorem continuous_compactCoefficient_twist
    {X : Type uX} [TopologicalSpace X] [FirstCountableTopology X]
    (c : X → unramifiedCharacters ν) (hc : Continuous c)
    (hunit : ∀ x (m : M), ‖((c x).val m : ℂ)‖ = 1)
    (hA : ∀ x, (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x))).IsAdmissible)
    (φ : ProductInducedCompactPicture h K A) (g : G) :
    Continuous (fun x =>
      coefficientMap h hU (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x)))
        K hK hP hr hPK' hG hδ (hA x)
        ((productInducedCompactEquiv ν h K hP hK hν hr hU hPK (c x) A).symm φ) g) :=
  continuous_iff_continuousAt.mpr fun x₀ =>
    continuousAt_compactCoefficient_twist h hU ν K hP hK hν hr hPK A hPK' hG hδ c hc.continuousAt
      (fun x m => (hunit x m).trans (hunit x₀ m).symm) hA φ g

/-- **The same continuity, for the composite of the coefficient map with the inverse of the
compact-picture isomorphism.** This is the form in which compact-picture coefficients are
defined, as a composite of linear maps. -/
theorem continuous_compactCoefficient_comp_twist
    {X : Type uX} [TopologicalSpace X] [FirstCountableTopology X]
    (c : X → unramifiedCharacters ν) (hc : Continuous c)
    (hunit : ∀ x (m : M), ‖((c x).val m : ℂ)‖ = 1)
    (hA : ∀ x, (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x))).IsAdmissible)
    (φ : ProductInducedCompactPicture h K A) (g : G) :
    Continuous (fun x =>
      (coefficientMap h hU (A.twist (c x).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (c x)))
        K hK hP hr hPK' hG hδ (hA x) ∘ₗ
        (productInducedCompactEquiv ν h K hP hK hν hr hU hPK (c x)
          A).symm.toLinearEquiv.toLinearMap) φ g) :=
  continuous_compactCoefficient_twist h hU ν K hP hK hν hr hPK A hPK' hG hδ c hc hunit hA φ g

end Langlands.Plancherel
