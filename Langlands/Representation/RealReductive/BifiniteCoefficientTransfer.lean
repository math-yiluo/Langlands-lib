import Langlands.Representation.RealReductive.LanglandsClassification.CommonQuotientCoefficientEquality
import Langlands.Representation.RealReductive.LanglandsClassification.CompactFiniteFunctionals
import Langlands.Representation.RealReductive.HilbertNilradicalVanishing
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement

/-! # Transferring bifinite coefficient bounds along an infinitesimal intertwiner -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w₁

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace BifiniteInduction

private theorem continuous_extension (π : HilbertRepresentation.{v, w} G)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (U : Submodule ℂ (harishChandraSpace R π.toFrechet))
    (hU : ∀ k x, x ∈ U → harishChandraKAction R π.toFrechet k x ∈ U)
    (hFinite : FiniteDimensional ℂ (harishChandraSpace R π.toFrechet ⧸ U))
    (ℓ : harishChandraSpace R π.toFrechet →ₗ[ℂ] ℂ) (hℓ : U ≤ ℓ.ker) :
    ∃ F : π.Space →L[ℂ] ℂ, ∀ x : harishChandraSpace R π.toFrechet, F x.val = ℓ x := by
  let X : Submodule ℂ π.Space := harishChandraSpace R π.toFrechet
  let L := (U.map X.subtype).topologicalClosure
  have hClosed : IsClosed (L : Set π.Space) := Submodule.isClosed_topologicalClosure _
  let Lperp : Submodule ℂ π.Space := Lᗮ
  let : CompleteSpace ↥Lperp := L.isClosed_orthogonal.completeSpace_coe
  let p := Lperp.orthogonalProjectionOnto
  let f : X →ₗ[ℂ] Lperp := p.toLinearMap.comp X.subtype
  have hKer : LinearMap.ker f = U := by
    have hpKer : p.ker = L :=
      (Submodule.ker_orthogonalProjectionOnto (K := Lperp)).trans
        ((Submodule.orthogonal_orthogonal_eq_closure L).trans
          hClosed.submodule_topologicalClosure_eq)
    change p.ker.comap X.subtype = U
    rw [hpKer]
    exact topologicalClosure_map_comap_eq hadm
      (isHarishChandraModuleOf_harishChandra R π.toFrechet) U hU
  let : FiniteDimensional ℂ (X ⧸ LinearMap.ker f) := hKer.symm ▸ hFinite
  let : FiniteDimensional ℂ (LinearMap.range f) :=
    FiniteDimensional.of_surjective _ (f.quotKerEquivRange.surjective)
  have hp : Function.Surjective p := fun y =>
    ⟨y.val, Lperp.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hDenseX : DenseRange (X.subtype : X → π.Space) := by
    change Dense (Set.range (Subtype.val : ↥(X : Set π.Space) → π.Space))
    rw [Subtype.range_val]
    exact dense_harishChandraSpace R π.toFrechet
  have hDense : DenseRange f := hp.denseRange.comp hDenseX p.continuous
  have hRange : LinearMap.range f = ⊤ := by
    rw [← (Submodule.closed_of_finiteDimensional (LinearMap.range f)).submodule_topologicalClosure_eq]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp hDense
  have hf : Function.Surjective f := LinearMap.range_eq_top.mp hRange
  let e := f.quotKerEquivOfSurjective hf
  let : FiniteDimensional ℂ Lperp := FiniteDimensional.of_surjective _ e.surjective
  let ℓ' := ((LinearMap.ker f).liftQ ℓ (hKer.trans_le hℓ)).comp e.symm.toLinearMap
  refine ⟨ℓ'.toContinuousLinearMap.comp p, fun x => ?_⟩
  change (LinearMap.ker f).liftQ ℓ (hKer.trans_le hℓ) (e.symm (f x)) = ℓ x
  rw [show e.symm (f x) = Submodule.Quotient.mk (p := f.ker) x from
    f.quotKerEquivOfSurjective_symm_apply hf x]
  rfl

set_option maxHeartbeats 800000 in
/-- The receiving Hilbert norm need only be invariant under the maximal compact.
The original norm is arbitrary. -/
theorem memLp_intertwiner [MeasurableSpace R.zeroGroup] {μ : Measure R.zeroGroup}
    {π : HilbertRepresentation.{v, w} G} {V : HilbertRepresentation.{v, w₁} G}
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hLp : HasTemperedBifiniteCoefficients R π μ)
    (hV : IsAdmissibleLC V.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (a b : V.Space),
      ⟪V.action (k : G) a, V.action (k : G) b⟫_ℂ = ⟪a, b⟫_ℂ)
    (T : harishChandraSpace R π.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet)
    (hT : (GKModule.ofHilbertRepresentation R π).IsIntertwiner
      (GKModule.ofHilbertRepresentation R V) T)
    (x : harishChandraSpace R π.toFrechet) (y : harishChandraSpace R V.toFrechet)
    (p : ℝ) (hp : 2 < p) :
    MemLp (fun g : R.zeroGroup => @inner ℂ V.Space _ y.val (V.action (g : G) (T x).val))
      (ENNReal.ofReal p) μ := by
  let X := harishChandraSpace R π.toFrechet
  let Y := harishChandraSpace R V.toFrechet
  let L : X →ₗ[ℂ] V.Space := Y.subtype.comp T
  let F : V.Space →L[ℂ] ℂ := innerSL ℂ y.val
  let ℓ := F.toLinearMap.comp L
  let S := Submodule.span ℂ (Set.range fun k : R.maximalCompact => V.action (k : G) y.val)
  let : FiniteDimensional ℂ S := y.2.1
  have hyS : y.val ∈ S := by
    apply Submodule.subset_span
    refine ⟨1, ?_⟩
    change V.action ((1 : R.maximalCompact) : G) y.val = y.val
    rw [Subgroup.coe_one, map_one]
    rfl
  have hSK (k : R.maximalCompact) (z : V.Space) (hz : z ∈ S) :
      V.action (k : G) z ∈ S := by
    have hle : S ≤ S.comap (V.action (k : G)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      apply Submodule.subset_span
      refine ⟨k * l, ?_⟩
      change V.action ((k * l : R.maximalCompact) : G) y.val =
        V.action (k : G) (V.action (l : G) y.val)
      rw [Subgroup.coe_mul, map_mul]
      rfl
    exact hle hz
  let A := Sᗮ.comap L
  have hAK (k : R.maximalCompact) (a : X) (ha : a ∈ A) :
      harishChandraKAction R π.toFrechet k a ∈ A := by
    have hxS : L a ∈ Sᗮ := ha
    have heq : L (harishChandraKAction R π.toFrechet k a) = V.action (k : G) (L a) :=
      (congrArg (fun b : Y => b.val) (hT.1 k a)).trans
        ((isHarishChandraModuleOf_harishChandra R V.toFrechet).1 k (T a))
    change L _ ∈ Sᗮ
    rw [heq]
    apply (S.mem_orthogonal _).2
    intro z hz
    have hz' : V.action ((k : G)⁻¹) z ∈ S := by
      simpa only [Subgroup.coe_inv] using hSK k⁻¹ z hz
    have hmul : V.action (k : G) (V.action ((k : G)⁻¹) z) = z := by
      change (V.action (k : G) * V.action ((k : G)⁻¹)) z = z
      rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have h := hK k (V.action ((k : G)⁻¹) z) (L a)
    rw [hmul] at h
    exact h.trans (S.inner_right_of_mem_orthogonal hz' hxS)
  have hAfinite : FiniteDimensional ℂ (X ⧸ A) := by
    let f : X →ₗ[ℂ] S := S.orthogonalProjectionOnto.toLinearMap.comp L
    have hf : f.ker = A := by
      rw [LinearMap.ker_comp]
      exact congrArg (fun D : Submodule ℂ V.Space => D.comap L)
        (Submodule.ker_orthogonalProjectionOnto (K := S))
    rw [← hf]
    exact FiniteDimensional.of_injective _ f.quotKerEquivRange.injective
  have hVan : A ≤ ℓ.ker := fun _ ha => S.inner_right_of_mem_orthogonal hyS ha
  obtain ⟨F₀, hF₀⟩ := continuous_extension π hadm A hAK hAfinite ℓ hVan
  have heq : (fun g : G => F₀ (π.action g x.val)) =
      (fun g : G => @inner ℂ V.Space _ y.val (V.action g (T x).val)) := by
    funext g
    exact commonQuotientCoefficientEquality (R := R) π.toFrechet V.toFrechet
      _ _ (isHarishChandraModuleOf_harishChandra R π.toFrechet)
      _ _ (isHarishChandraModuleOf_harishChandra R V.toFrechet)
      (GKModule.ofHilbertRepresentation R V) T LinearMap.id hT
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hadm hV F₀ F
      (fun a b hab => (hF₀ a).trans (congrArg (fun z : Y => F z.val) hab)) x (T x) rfl g
  have hbi : IsKBifiniteFunction R (fun g => F₀ (π.action g x.val)) := by
    rw [heq]
    exact NilradicalVanishing.isKBifiniteFunction_coefficient_of_compactUnitary
      (R := R) (π := V) hK _ _ y.2.1 (T x).2.1
  have h := hLp x.val x.2.1 F₀ hbi p hp
  rwa [show (fun g : R.zeroGroup => F₀ (π.action (g : G) x.val)) =
      (fun g : R.zeroGroup => @inner ℂ V.Space _ y.val (V.action (g : G) (T x).val))
      from funext fun g => congrFun heq (g : G)] at h

end BifiniteInduction
end Langlands.RealReductive
