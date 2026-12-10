import Langlands.Representation.RealReductive.LanglandsClassification.CommonQuotientCoefficientEquality
import Langlands.Representation.RealReductive.LanglandsClassification.CompactFiniteFunctionals

/-!
# Transfer of Hilbert coefficients through a Harish-Chandra quotient

A compact-finite test vector annihilating the kernel of one quotient map
determines a test vector for a second realization of the same quotient.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂ w₃

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A coefficient with test vector orthogonal to the kernel of a quotient map
can be computed in a second admissible Hilbert realization of the quotient. -/
def HilbertQuotientCoefficientTransferStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (H₁ : HilbertRepresentation.{v, w₁} G) (H₂ : HilbertRepresentation.{v, w₂} G)
    (ρ₁ : Representation ℂ R.maximalCompact (harishChandraSpace R H₁.toFrechet))
    (d₁ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R H₁.toFrechet))
    (h₁ : IsHarishChandraModuleOf R H₁.toFrechet ρ₁ d₁)
    (ρ₂ : Representation ℂ R.maximalCompact (harishChandraSpace R H₂.toFrechet))
    (d₂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R H₂.toFrechet))
    (h₂ : IsHarishChandraModuleOf R H₂.toFrechet ρ₂ d₂),
    let X₁ := GKModule.ofRepresentation H₁.toFrechet ρ₁ d₁ h₁
    let X₂ := GKModule.ofRepresentation H₂.toFrechet ρ₂ d₂ h₂
    ∀ (Y : GKModule.{u, v, w₃} R)
      (q₁ : X₁.Space →ₗ[ℂ] Y.Space) (q₂ : X₂.Space →ₗ[ℂ] Y.Space),
      X₁.IsIntertwiner Y q₁ → X₂.IsIntertwiner Y q₂ → Function.Surjective q₁ →
      IsAdmissibleLC H₁.action R.maximalCompact → IsAdmissibleLC H₂.action R.maximalCompact →
      (∀ (k : R.maximalCompact) (a b : H₁.Space),
        ⟪H₁.action (k : G) a, H₁.action (k : G) b⟫_ℂ = ⟪a, b⟫_ℂ) →
      (∀ (k : R.maximalCompact) (a b : H₂.Space),
        ⟪H₂.action (k : G) a, H₂.action (k : G) b⟫_ℂ = ⟪a, b⟫_ℂ) →
      ∀ (y₁ : harishChandraSpace R H₁.toFrechet),
        (∀ x : harishChandraSpace R H₁.toFrechet,
          q₁ x = 0 → @inner ℂ H₁.Space _ y₁.val x.val = 0) →
        ∃ y₂ : harishChandraSpace R H₂.toFrechet,
          ∀ (x₁ : harishChandraSpace R H₁.toFrechet) (x₂ : harishChandraSpace R H₂.toFrechet),
            q₁ x₁ = q₂ x₂ → ∀ g : G,
              @inner ℂ H₁.Space _ y₁.val (H₁.action g x₁.val) =
                @inner ℂ H₂.Space _ y₂.val (H₂.action g x₂.val)

theorem hilbertQuotientCoefficientTransfer :
    HilbertQuotientCoefficientTransferStatement.{u, v, w₁, w₂, w₃} R := by
  intro H₁ H₂ ρ₁ d₁ h₁ ρ₂ d₂ h₂
  dsimp only
  let X₁ : Submodule ℂ H₁.Space := harishChandraSpace R H₁.toFrechet
  let X₂ : Submodule ℂ H₂.Space := harishChandraSpace R H₂.toFrechet
  intro Y q₁ q₂ hq₁ hq₂ hSurj hadm₁ hadm₂ hUnitary₁ hUnitary₂ y₁ hAnn
  change X₁ →ₗ[ℂ] Y.Space at q₁
  change X₂ →ₗ[ℂ] Y.Space at q₂
  change X₁ at y₁
  let F₁ : H₁.Space →L[ℂ] ℂ := innerSL ℂ y₁.val
  let ℓ₁ : X₁ →ₗ[ℂ] ℂ := F₁.toLinearMap.comp X₁.subtype
  have hKer : q₁.ker ≤ ℓ₁.ker := fun _ hx => hAnn _ hx
  let e := q₁.quotKerEquivOfSurjective hSurj
  let ℓY := (q₁.ker.liftQ ℓ₁ hKer).comp e.symm.toLinearMap
  have hDesc (x : X₁) : ℓY (q₁ x) = ℓ₁ x := by
    change q₁.ker.liftQ ℓ₁ hKer (e.symm (q₁ x)) = ℓ₁ x
    rw [show e.symm (q₁ x) = Submodule.Quotient.mk (p := q₁.ker) x from
      q₁.quotKerEquivOfSurjective_symm_apply hSurj x, Submodule.liftQ_apply]
  let S := Submodule.span ℂ (Set.range fun k : R.maximalCompact => H₁.action (k : G) y₁.val)
  let : FiniteDimensional ℂ S := y₁.2.1
  have hyS : y₁.val ∈ S := by
    apply Submodule.subset_span
    refine ⟨1, ?_⟩
    change H₁.action ((1 : R.maximalCompact) : G) y₁.val = y₁.val
    rw [Subgroup.coe_one, map_one, one_apply_eq_self]
  have hSK (k : R.maximalCompact) (z : H₁.Space) (hz : z ∈ S) :
      H₁.action (k : G) z ∈ S := by
    have hle : S ≤ S.comap (H₁.action (k : G)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      apply Submodule.subset_span
      refine ⟨k * l, ?_⟩
      change H₁.action ((k * l : R.maximalCompact) : G) y₁.val =
        H₁.action (k : G) (H₁.action (l : G) y₁.val)
      rw [Subgroup.coe_mul, map_mul]
      rfl
    exact hle hz
  let A := Sᗮ.comap X₁.subtype
  have hAK (k : R.maximalCompact) (x : X₁) (hx : x ∈ A) : ρ₁ k x ∈ A := by
    have hxS : x.val ∈ Sᗮ := hx
    have heq : (ρ₁ k x).val = H₁.action (k : G) x.val := h₁.1 k x
    change (ρ₁ k x).val ∈ Sᗮ
    rw [heq]
    apply (S.mem_orthogonal _).2
    intro z hz
    have hz' : H₁.action ((k : G)⁻¹) z ∈ S := by
      simpa only [Subgroup.coe_inv] using hSK k⁻¹ z hz
    have hmul : H₁.action (k : G) (H₁.action ((k : G)⁻¹) z) = z := by
      change (H₁.action (k : G) * H₁.action ((k : G)⁻¹)) z = z
      rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have h := hUnitary₁ k (H₁.action ((k : G)⁻¹) z) x.val
    rw [hmul] at h
    exact h.trans (S.inner_right_of_mem_orthogonal hz' hxS)
  have hAfinite : FiniteDimensional ℂ (X₁ ⧸ A) := by
    let f : X₁ →ₗ[ℂ] S := S.orthogonalProjectionOnto.toLinearMap.comp X₁.subtype
    have hf : f.ker = A := by
      rw [LinearMap.ker_comp]
      exact congrArg (fun L : Submodule ℂ H₁.Space => L.comap X₁.subtype)
        (Submodule.ker_orthogonalProjectionOnto (K := S))
    rw [← hf]
    exact FiniteDimensional.of_injective _ f.quotKerEquivRange.injective
  let B := A.map q₁
  let qQuot := A.mapQ B q₁ (Submodule.le_comap_map q₁ A)
  have hqQuot : Function.Surjective qQuot := by
    intro z
    obtain ⟨b, rfl⟩ := B.mkQ_surjective z
    obtain ⟨a, rfl⟩ := hSurj b
    exact ⟨A.mkQ a, rfl⟩
  let : FiniteDimensional ℂ (Y.Space ⧸ B) := FiniteDimensional.of_surjective qQuot hqQuot
  let U := B.comap q₂
  have hUfinite : FiniteDimensional ℂ (X₂ ⧸ U) := by
    let f := B.mkQ.comp q₂
    have hf : f.ker = U := by
      change (B.mkQ.comp q₂).ker = B.comap q₂
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [← hf]
    exact FiniteDimensional.of_injective _ f.quotKerEquivRange.injective
  have hUK (k : R.maximalCompact) (x : X₂) (hx : x ∈ U) :
      harishChandraKAction R H₂.toFrechet k x ∈ U := by
    have hc : harishChandraKAction R H₂.toFrechet k x = ρ₂ k x :=
      Subtype.ext (((isHarishChandraModuleOf_harishChandra R H₂.toFrechet).1 k x).trans
        (h₂.1 k x).symm)
    change q₂ x ∈ B at hx
    obtain ⟨a, ha, heq⟩ := hx
    have hact : q₂ (ρ₂ k x) = q₁ (ρ₁ k a) :=
      (hq₂.1 k x).trans ((congrArg (Y.compactAction k) heq.symm).trans (hq₁.1 k a).symm)
    change q₂ (harishChandraKAction R H₂.toFrechet k x) ∈ B
    rw [hc, hact]
    exact ⟨ρ₁ k a, hAK k a ha, rfl⟩
  let ℓ₂ := ℓY.comp q₂
  have hVan : U ≤ ℓ₂.ker := by
    intro x hx
    change q₂ x ∈ B at hx
    obtain ⟨a, ha, heq⟩ := hx
    change ℓY (q₂ x) = 0
    rw [← heq, hDesc]
    exact S.inner_right_of_mem_orthogonal hyS ha
  obtain ⟨y₂, hy₂⟩ := compactFiniteFunctionals (R := R) H₂ hadm₂ hUnitary₂ U hUK hUfinite ℓ₂ hVan
  let F₂ : H₂.Space →L[ℂ] ℂ := innerSL ℂ (E := H₂.Space) y₂.val
  have hAgree (x₁ : X₁) (x₂ : X₂) (hx : q₁ x₁ = q₂ x₂) :
      F₁ x₁.val = F₂ x₂.val := by
    change ℓ₁ x₁ = @inner ℂ H₂.Space _ y₂.val x₂.val
    rw [hy₂ x₂, ← hDesc x₁, hx]
    rfl
  exact ⟨y₂, commonQuotientCoefficientEquality (R := R) H₁.toFrechet H₂.toFrechet
    ρ₁ d₁ h₁ ρ₂ d₂ h₂ Y q₁ q₂ hq₁ hq₂ hadm₁ hadm₂ F₁ F₂ hAgree⟩

end Langlands.RealReductive
