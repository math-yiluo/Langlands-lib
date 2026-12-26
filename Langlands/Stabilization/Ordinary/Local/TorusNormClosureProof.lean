import Langlands.Stabilization.Ordinary.Local.TorusNormClosure
import Langlands.Stabilization.Ordinary.Local.BoundedApproximationProof

/-! # Approximation in each pure tensor coordinate -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity Filter
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v

namespace TorusNorm

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
  {X : Type v} [AddCommGroup X]

private theorem outside [NumberField F] {V : Finset (FinitePlace F)}
    {S T : Finset (FinitePlace E)} (hST : S ⊆ T) (x : Ideles E)
    (hx : ∀ w ∉ T, w.under (𝓞 F) ∉ V → ¬SplitsCompletelyAt (N := E) (w.under (𝓞 F)) →
      finiteIdeleProjection E w x ∈ (w.adicCompletionIntegers E).units) :
    away V S ((localIdele T (localComponents T x))⁻¹ * x) := by
  classical
  let c := fun v : FinitePlace E => finiteIdeleProjection E v x
  have hl : localIdele T (localComponents T x) =
      infiniteIdelesInclusion E (ideleProductEquiv E x).1 *
        ∏ v ∈ T, finiteIdeleInclusion E v (c v) := by
    rw [localIdele]
    congr 1
    exact Finset.prod_coe_sort T (fun v => finiteIdeleInclusion E v (c v))
  let y := localIdele T (localComponents T x)
  have hi : infPart y = infPart x := by
    simp only [y, hl, map_mul, map_prod, infPart_infiniteIdelesInclusion,
      infPart_finiteIdeleInclusion, Finset.prod_const_one, mul_one]
    rfl
  have hc (w : FinitePlace E) : coord w y = if w ∈ T then coord w x else 1 := by
    simp only [y, hl, map_mul, map_prod, coord_infiniteIdelesInclusion,
      coord_finiteIdeleInclusion, one_mul]
    exact Finset.prod_pi_mulSingle w (fun v => (c v).val) T
  change away V S (y⁻¹ * x)
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul, ← hi, ← map_mul, inv_mul_cancel, map_one]
  · intro w hw
    have hw' : coord w y = coord w x := by rw [hc, ite_eq_left (hST hw)]
    rw [map_mul, ← hw', ← map_mul, inv_mul_cancel, map_one]
  · intro w _ hv hns
    rw [map_mul, map_inv]
    by_cases ht : w ∈ T
    · have he : finiteIdeleProjection E w y = finiteIdeleProjection E w x :=
        Units.ext ((hc w).trans (ite_eq_left ht))
      rw [he, inv_mul_cancel]
      exact (w.adicCompletionIntegers E).units.one_mem
    · have he : finiteIdeleProjection E w y = 1 := Units.ext ((hc w).trans (ite_eq_right ht))
      rw [he, inv_one, one_mul]
      exact hx w ht hv hns

private theorem scalar [NumberField F] [IsGalois F E] [TopologicalSpace X]
    (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E))
    (φ : Ideles E → X) (hφ : Continuous φ) (hm : ∀ x y, φ (x * y) = φ x + φ y)
    (ha : ∀ x, away V S x → φ x = 0)
    (P : Set X) (hp : IsClosed P) (hd : ∀ a : Eˣ, φ (diagonalUnits E a) ∈ P)
    (x : Ideles E) : φ x ∈ P := by
  classical
  have hu : ∀ᶠ w : FinitePlace E in cofinite,
      finiteIdeleProjection E w x ∈ (w.adicCompletionIntegers E).units :=
    (IsDedekindDomain.FiniteAdeleRing.cofinite_mem_adicCompletionIntegers x.val.2).and
      (IsDedekindDomain.FiniteAdeleRing.cofinite_mem_adicCompletionIntegers (x⁻¹).val.2)
  let b := eventually_cofinite.mp hu
  let T := b.toFinset ∪ S
  let U := {w : FinitePlace E | w.under (𝓞 F) ∉ V ∧ SplitsCompletelyAt (N := E) (w.under (𝓞 F))}
  have hU : ∀ᶠ w : FinitePlace E in cofinite, w.asIdeal.absNorm.Prime → w ∈ U := by
    filter_upwards [BoundedApproximation.splitPlaces V (∅ : Finset (FinitePlace E))] with w hw
    exact fun h => (hw h).2
  have he (y : Ideles E) (hy : ∀ w ∉ T, w ∉ U →
      finiteIdeleProjection E w y ∈ (w.adicCompletionIntegers E).units) :
      φ (localIdele T (localComponents T y)) = φ y := by
    have h := ha _ (outside (T := T) Finset.subset_union_right y
      (fun w hw _ hns => hy w hw (fun h => hns h.2)))
    exact (add_zero _).symm.trans (by rw [← h, ← hm, mul_inv_cancel_left])
  rw [← he x (fun w hw _ => by
    by_contra hn
    exact hw (Finset.mem_union_left _ (b.mem_toFinset.mpr hn)))]
  have hc : IsClosed {q : LocalUnits T | φ (localIdele T q) ∈ P} :=
    hp.preimage (hφ.comp (continuous_localIdele T))
  refine hc.closure_subset_iff.mpr ?_ ((boundedApproximation.{u,u,u} E T).1 U hU _)
  rintro _ ⟨a, ha', rfl⟩
  change φ (localIdele T (localDiagonal T a)) ∈ P
  rw [← localComponents_diagonalUnits, he _ ha']
  exact hd a

variable [Fintype (E ≃ₐ[F] E)]

private theorem norm_principal (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (d : D) (a : Eˣ) :
    normToInvariants (adelic D) (pure D (diagonalUnits E a) d) ∈ (principal D).range := by
  let z : (unitsRepresentation F E ⊗ D).V :=
    TensorProduct.tmul IntegralScalar.{u} (M := (unitsRepresentation F E).V) (N := D.V)
      (Additive.ofMul a) d
  let j := principalIdeleCoefficients F E ⊗ₘ 𝟙 D
  have he : j.hom z = pure D (diagonalUnits E a) d := by
    exact Representation.IntertwiningMap.tensor_apply
      (principalIdeleCoefficients F E).hom (Rep.Hom.hom (𝟙 D)) (Additive.ofMul a) d
  refine ⟨normToInvariants _ z, Subtype.ext ?_⟩
  rw [← he]
  exact congrArg (fun k : (unitsRepresentation F E ⊗ D) ⟶ adelic D => k.hom z) (Rep.norm_comm j).symm

end TorusNorm

open TorusNorm in
/-- Approximate norms by localizing invariant principal tensors. -/
theorem torusNormClosure : TorusNormClosureStatement.{u,v} := by
  intro F E _ _ _ _ _ _ _ V S D X _ _ _ L hc ha y
  let P := (L.comp (principal D)).range
  refine TensorProduct.inductionOn (R := IntegralScalar.{u})
    (M := (relativeIdeleRepresentation F E).V) (N := D.V)
    (motive := fun z => L (normToInvariants (adelic D) z) ∈ P.topologicalClosure) y ?_ ?_
  · intro x d
    refine scalar V S _ (hc d) ?_ (fun z hz => ha z hz d) _ P.isClosed_topologicalClosure ?_ x.toMul
    · intro b c
      have hadd : TorusNorm.pure D (b * c) d = TorusNorm.pure D b d + TorusNorm.pure D c d :=
        TensorProduct.add_tmul (R := IntegralScalar.{u}) (M := (relativeIdeleRepresentation F E).V)
          (N := D.V) (Additive.ofMul b) (Additive.ofMul c) d
      rw [hadd, map_add, map_add]
    · intro a
      obtain ⟨z, hz⟩ := norm_principal D d a
      exact P.le_topologicalClosure ⟨z, congrArg L hz⟩
  · intro x z hx hz
    rw [map_add, map_add]
    exact P.topologicalClosure.add_mem hx hz

end Langlands.Stabilization.Ordinary.Local
