import Langlands.BaseChange.CyclicAlgebraStructure
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.ClassFieldTheory.Global.FinitePlaceConjugacy
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.Arithmetic.CyclicHasseNorm
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Hasse norms for cyclic algebras over number fields -/

noncomputable section

namespace Langlands.Global

open NumberField BaseChange AdelicFunctoriality ClassFieldTheory.Global
open scoped TensorProduct NumberField.LiesOver AdelicFunctoriality.FiniteExtension
  AdelicFunctoriality.InfiniteExtension

universe u

private theorem exists_norm_eq_of_pi {K A C ι : Type*} [Field K] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] [Fintype ι] {B : ι → Type*}
    [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)] [∀ i, Module.Finite K (B i)]
    (e : A ≃ₐ[K] ∀ i, B i) (transport : ∀ i, B i ≃ₐ[K] C) (b : Aˣ) :
    ∃ z : Cˣ, Algebra.norm K (z : C) = Algebra.norm K (b : A) := by
  classical
  let x := MulEquiv.piUnits (Units.map e.toMonoidHom b)
  refine ⟨∏ i, Units.map (transport i).toMonoidHom (x i), ?_⟩
  rw [show (↑(∏ i, Units.map (transport i).toMonoidHom (x i)) : C) =
    ∏ i, transport i (e (b : A) i) from map_prod (Units.coeHom C) _ _, map_prod,
    ← Algebra.norm_eq_of_algEquiv e, norm_pi K ι B]
  exact Finset.prod_congr rfl fun i _ => Algebra.norm_eq_of_algEquiv (transport i) _

private theorem finiteHasseCondition {K L : Type u} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (a : Kˣ) (v : FinitePlace K) (w : FinitePlace L) [w.asIdeal.LiesOver v.asIdeal]
    (b : (v.adicCompletion K ⊗[K] L)ˣ)
    (hb : Algebra.norm (v.adicCompletion K) (b : v.adicCompletion K ⊗[K] L) =
      algebraMap K (v.adicCompletion K) (a : K)) :
    Units.map (algebraMap K (v.adicCompletion K)) a ∈
      (FiniteExtension.localUnitNorm v w).toMonoidHom.range := by
  classical
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  have h (q : FinitePlacesAbove L v) :
      Nonempty (q.1.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) := by
    obtain ⟨q, hq⟩ := q
    let := hq
    obtain ⟨g, rfl⟩ := exists_finitePlaceEquiv_eq v w q
    exact ⟨finiteCompletionAlgEquiv v w g⟩
  obtain ⟨z, hz⟩ := exists_norm_eq_of_pi e (fun q => (h q).some) b
  exact ⟨z, Units.ext (hz.trans hb)⟩

private theorem infiniteHasseCondition {K L : Type u} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (a : Kˣ) (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    (b : (v.Completion ⊗[K] L)ˣ)
    (hb : Algebra.norm v.Completion (b : v.Completion ⊗[K] L) =
      algebraMap K v.Completion (a : K)) :
    Units.map (algebraMap K v.Completion) a ∈
      (InfiniteExtension.localUnitNorm v w).toMonoidHom.range := by
  classical
  have h (q : InfinitePlacesAbove L v) : Nonempty (q.1.Completion ≃ₐ[v.Completion] w.Completion) := by
    obtain ⟨q, hq⟩ := q
    let := hq
    obtain ⟨g, hg⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
      ((InfinitePlace.LiesOver.comap_eq w v).trans (InfinitePlace.LiesOver.comap_eq q v).symm)
    have he : infinitePlaceEquiv (g⁻¹).toRingEquiv w = q := by
      rw [infinitePlaceEquiv_eq_inv_smul, inv_inv, hg]
    subst q
    let := IdeleGaloisDescentProof.liesOver_infinitePlaceEquiv g⁻¹ v w
    exact ⟨{
      __ := IdeleGaloisDescentProof.infiniteTransport g⁻¹ w
      commutes' := IdeleGaloisDescentProof.infiniteTransport_completionMap g⁻¹ v w }⟩
  obtain ⟨z, hz⟩ := exists_norm_eq_of_pi (infiniteTensorEquiv v) (fun q => (h q).some) b
  exact ⟨z, Units.ext (hz.trans hb)⟩

private theorem exists_norm_eq_of_constant_pi {K A L ι : Type*} [Field K]
    [CommRing A] [CommRing L] [Algebra K A] [Algebra K L] [Module.Finite K L] [Fintype ι]
    (e : A ≃ₐ[K] ι → L) (i₀ : ι) (z : Lˣ) :
    ∃ b : Aˣ, Algebra.norm K (b : A) = Algebra.norm K (z : L) := by
  classical
  let x : ι → Lˣ := fun i => if i = i₀ then z else 1
  let b := Units.map e.symm.toMonoidHom (MulEquiv.piUnits.symm x)
  refine ⟨b, ?_⟩
  have he : e (b : A) = fun i => (x i : L) :=
    e.apply_symm_apply (fun i => (x i : L))
  rw [← Algebra.norm_eq_of_algEquiv e, he, norm_pi K ι (fun _ => L)]
  simp only [x, apply_ite (fun y : Lˣ => Algebra.norm K (y : L)), Units.val_one,
    map_one, Fintype.prod_ite_eq']

private def tensorCoordinates {K A L ι C : Type*} [Field K] [CommRing A] [CommRing L] [CommRing C]
    [Algebra K A] [Algebra K L] [Algebra K C] [Fintype ι] (e : A ≃ₐ[K] ι → L) :
    C ⊗[K] A ≃ₐ[C] ι → C ⊗[K] L := by
  classical
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) e).trans
    (Algebra.TensorProduct.piRight K C C (fun _ : ι => L))

/-- A unit of a number field that is a scalar norm from a cyclic algebra at every
completion is a scalar norm from that algebra over the number field. -/
theorem exists_cyclicAlgebra_norm_eq {K : Type u} [Field K] [NumberField K]
    {A : Type u} [CommRing A] [Algebra K A] {σ : A ≃ₐ[K] A} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l) (a : Kˣ)
    (hfin : ∀ v : FinitePlace K, ∃ b : (v.adicCompletion K ⊗[K] A)ˣ,
      Algebra.norm (v.adicCompletion K) (b : v.adicCompletion K ⊗[K] A) =
        algebraMap K (v.adicCompletion K) (a : K))
    (hinf : ∀ v : InfinitePlace K, ∃ b : (v.Completion ⊗[K] A)ˣ,
      Algebra.norm v.Completion (b : v.Completion ⊗[K] A) =
        algebraMap K v.Completion (a : K)) :
    ∃ b : Aˣ, Algebra.norm K (b : A) = a := by
  obtain ⟨c⟩ := CyclicAlgebraStructure.exists_coordinates hσ
  let : c.m.asIdeal.IsMaximal := c.m.isMaximal
  let L := A ⧸ c.m.asIdeal
  let : Field L := Ideal.Quotient.field c.m.asIdeal
  let : FiniteDimensional K L := c.cyclic.1
  let : NumberField L := NumberField.of_module_finite K L
  let : IsGalois K L := c.cyclic.isGalois
  let : IsCyclic Gal(L/K) := isCyclic_of_orderOf_eq_card c.τ (by
    rw [IsGalois.card_aut_eq_finrank, c.cyclic.2.1, c.cyclic.2.2.2.1])
  have ha := cyclicNumberFieldHasseNorm K L a (fun v w _ => by
    obtain ⟨b, hb⟩ := hfin v
    let e := tensorCoordinates (C := v.adicCompletion K) c.coords
    obtain ⟨z, hz⟩ := exists_norm_eq_of_pi e (fun _ => AlgEquiv.refl) b
    exact finiteHasseCondition a v w z (hz.trans hb)) (fun v w _ => by
    obtain ⟨b, hb⟩ := hinf v
    let e := tensorCoordinates (C := v.Completion) c.coords
    obtain ⟨z, hz⟩ := exists_norm_eq_of_pi e (fun _ => AlgEquiv.refl) b
    exact infiniteHasseCondition a v w z (hz.trans hb))
  obtain ⟨z, hz⟩ := ha
  obtain ⟨b, hb⟩ := exists_norm_eq_of_constant_pi c.coords ⟨0, c.r_pos⟩ z
  exact ⟨b, hb.trans (congrArg Units.val hz)⟩

end Langlands.Global
