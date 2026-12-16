import Langlands.Ngo.LinearSpringer.SpectralNormalization
import Langlands.Ngo.LinearSpringer.SpectralOrderProof
import Langlands.CommutativeAlgebra.ProductDVRValuationProof
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Mathlib.LinearAlgebra.FreeModule.PID
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure

/-! # Normalization and valuations of a spectral order -/

namespace Langlands.Ngo.LinearSpringer

open Stacks.DiscreteValuationRing.Ramification Langlands.CommutativeAlgebra

universe u

private theorem restrictProduct {k : Type u} [Field k] (P : Polynomial (PowerSeries k))
    {ι : Type u} [Fintype ι] (L : ι → Type u) [∀ i, Field (L i)]
    [∀ i, Algebra (LaurentSeries k) (L i)] [∀ i, Algebra (PowerSeries k) (L i)]
    [∀ i, IsScalarTower (PowerSeries k) (LaurentSeries k) (L i)]
    [∀ i, Module.Finite (PowerSeries k) (integralClosure (PowerSeries k) (L i))]
    (f : E P ≃ₐ[LaurentSeries k] ∀ i, L i) :
    let D := fun i => ↥(integralClosure (PowerSeries k) (L i))
    ∃ e : normalization P ≃ₐ[PowerSeries k] ∀ i, D i,
      ∀ (x : normalization P) i, f x.val i = algebraMap (D i) (L i) (e x i) := by
  intro D
  let f' := f.restrictScalars (PowerSeries k)
  let j : (∀ i, D i) →ₐ[PowerSeries k] ∀ i, L i := AlgHom.pi fun i =>
    (integralClosure (PowerSeries k) (L i)).val.comp (Pi.evalAlgHom (PowerSeries k) D i)
  let g := f'.symm.toAlgHom.comp j
  let h := g.codRestrict (normalization P) fun x => (Algebra.IsIntegral.isIntegral x).map g
  have hj (x : ∀ i, D i) : f (h x).val = j x := f.apply_symm_apply _
  have hi : Function.Injective h := by
    intro x y he
    have he' : j x = j y := by rw [← hj, he, hj]
    exact funext fun i => Subtype.ext (congrFun he' i)
  have hs : Function.Surjective h := by
    intro x
    have hx (i : ι) : IsIntegral (PowerSeries k) (f x.val i) :=
      (show IsIntegral (PowerSeries k) x.val from x.property).map
        ((Pi.evalAlgHom (PowerSeries k) L i).comp f'.toAlgHom)
    refine ⟨fun i => ⟨f x.val i, hx i⟩, Subtype.ext (f.injective ?_)⟩
    exact hj _
  let e := AlgEquiv.ofBijective h ⟨hi, hs⟩
  refine ⟨e.symm, fun x i => ?_⟩
  have he : h (e.symm x) = x := e.apply_symm_apply _
  exact congrFun ((congrArg (fun z : normalization P => f z.val) he.symm).trans (hj _)) i

/-- The normalized order is the product of the rings of integers in the separable
field factors, with the joint valuation indexed by connected components. -/
theorem spectralNormalization : SpectralNormalizationStatement.{u} := by
  intro k _ P hm hp hs
  obtain ⟨_, _, _, _, _, hr, het, _⟩ := spectralOrder P hm hp hs
  obtain ⟨ι, _, L, _, _, f, hL⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod _ _).mp het
  let := Fintype.ofFinite ι
  have hfin (i : ι) := (hL i).1
  have hsep (i : ι) := (hL i).2
  let alg (i : ι) : Algebra (PowerSeries k) (L i) :=
    ((algebraMap (LaurentSeries k) (L i)).comp
      (algebraMap (PowerSeries k) (LaurentSeries k))).toAlgebra
  have tower (i : ι) : IsScalarTower (PowerSeries k) (LaurentSeries k) (L i) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D := fun i => ↥(integralClosure (PowerSeries k) (L i))
  have hFD (i : ι) : Module.Finite (PowerSeries k) (D i) :=
    IsIntegralClosure.finite (PowerSeries k) (LaurentSeries k) (L i) (D i)
  have hfaith (i : ι) : FaithfulSMul (PowerSeries k) (D i) :=
    faithfulSMul_integralClosure (PowerSeries k) (LaurentSeries k) (L i)
  have hD (i : ι) : IsDiscreteValuationRing (D i) :=
    isDiscreteValuationRing_integralClosure (PowerSeries k) (LaurentSeries k) (L i)
  have hfrac (i : ι) : IsFractionRing (D i) (L i) :=
    isFractionRing_integralClosure (PowerSeries k) (LaurentSeries k) (L i)
  have hfree (i : ι) : Module.Free (PowerSeries k) (D i) := by infer_instance
  have hd (i : ι) : Module.finrank (PowerSeries k) (D i) = Module.finrank (LaurentSeries k) (L i) :=
    (IsFractionRing.finrank_eq (PowerSeries k) (LaurentSeries k) (D i) (L i)).symm
  have hsum : (∑ i, Module.finrank (LaurentSeries k) (L i)) = P.natDegree := by
    rw [← Module.finrank_pi_fintype, ← f.toLinearEquiv.finrank_eq, hr]
  obtain ⟨e, he⟩ := restrictProduct P L f
  obtain ⟨c, v, hc, hv, hvs, hk⟩ := productDVRValuation (normalization P).val.toRingHom D L
    e.toRingEquiv f.toRingEquiv he
  refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, Module.Free.of_equiv e.symm.toLinearEquiv,
    ?_, Finite.of_equiv ι c, ?_, ι, inferInstance, L, inferInstance, inferInstance, alg, tower, f,
    fun i => ⟨hfin i, hsep i, hD i, hfrac i, hFD i, hfree i, hd i⟩, hsum, e, c, v, he,
    hc, hv, hvs, hk⟩
  · rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    exact (Finset.sum_congr rfl fun i _ => hd i).trans hsum
  · rw [← Nat.card_congr c, Nat.card_eq_fintype_card, ← hsum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show 1 ≤ Module.finrank (LaurentSeries k) (L i) from
        (Module.finrank_pos_iff_of_free _ _).mpr inferInstance)

end Langlands.Ngo.LinearSpringer
