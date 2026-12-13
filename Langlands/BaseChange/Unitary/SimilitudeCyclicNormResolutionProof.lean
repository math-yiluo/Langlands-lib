import Langlands.BaseChange.Unitary.SimilitudeAmbientCyclicNorm

/-! # Rational norm lifts for the similitude norm resolution -/

noncomputable section

open NumberField Langlands.Global Langlands.GroupScheme.TensorGaloisPoint Langlands.Algebra
open Langlands.ClassFieldTheory.Global
open scoped NumberField TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false

variable {k L K P : Type} [Field k] [NumberField k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [Field K] [Field P] [NumberField P] [Algebra k K] [Algebra K P]
  [Algebra k P] [IsScalarTower k K P] {σ : L ≃ₐ[k] L} {l : ℕ}

private theorem scalarNormLift (h : IsCyclicAlgebra σ l) (a : kˣ) (z : (L ⊗[k] Adeles k)ˣ)
    (hz : tensorNormUnits k L (Adeles k) z = Units.map (algebraMap k (Adeles k)) a) :
    ∃ b : (L ⊗[k] k)ˣ, tensorNormUnits k L k b = a := by
  let : NumberField L := NumberField.of_module_finite k L
  let : IsGalois k L := h.isGalois
  let : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_orderOf_eq_card σ (by
    rw [IsGalois.card_aut_eq_finrank, h.2.1, h.2.2.2.1])
  obtain ⟨y, hy⟩ := cyclicHasseNorm k L a
    (Units.map (numberFieldAdeleTensorEquiv k L).toMonoidHom z)
    ((numberFieldAdeleTensorNormUnits_eq k L z).symm.trans hz)
  let e := (Algebra.TensorProduct.comm k L k).trans (Algebra.TensorProduct.lid k L)
  let b := Units.map e.symm.toMonoidHom y
  refine ⟨b, ?_⟩
  apply Units.ext
  have he : e b.val = y.val := e.apply_symm_apply _
  change Algebra.norm k (Algebra.TensorProduct.comm k L k b.val) = a.val
  rw [← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid k L)]
  change Algebra.norm k (e b.val) = a.val
  rw [he]
  exact congrArg Units.val hy

private theorem fixedNormLift (h : IsCyclicAlgebra σ l) (hp : IsField (P ⊗[k] L))
    (a : (FixedAlgebra k P k)ˣ) (z : (L ⊗[k] FixedAlgebra k P (Adeles k))ˣ)
    (hz : tensorNormUnits k L (FixedAlgebra k P (Adeles k)) z =
      fixedUnitMap P (Algebra.ofId k (Adeles k)) a) :
    ∃ b : (L ⊗[k] FixedAlgebra k P k)ˣ, tensorNormUnits k L (FixedAlgebra k P k) b = a := by
  let e := (Algebra.TensorProduct.rid k P P).restrictScalars k
  have he : fixedUnitMap P (Algebra.ofId k (Adeles k)) a =
      Units.map (algebraMap P (P ⊗[k] Adeles k)) (Units.map e.toMonoidHom a) := by
    apply Units.ext
    change fixedMap P (Algebra.ofId k (Adeles k)) a.val =
      algebraMap P (P ⊗[k] Adeles k) (e a.val)
    induction a.val using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul p c =>
      change p ⊗ₜ[k] algebraMap k (Adeles k) c = (c • p) ⊗ₜ[k] (1 : Adeles k)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  obtain ⟨y, hy⟩ := exists_norm_of_adelic_tensorNorm h hp (Units.map e.toMonoidHom a) z (hz.trans he)
  let u := Units.map (Algebra.TensorProduct.comm k P L).toMonoidHom y
  have hu : tensorNormUnits k L P u = Units.map e.toMonoidHom a := by
    apply Units.ext
    change Algebra.norm P ((Algebra.TensorProduct.comm k P L).symm
      ((Algebra.TensorProduct.comm k P L) y.val)) = _
    rw [AlgEquiv.symm_apply_apply]
    exact congrArg Units.val hy
  refine ⟨Units.map (Algebra.TensorProduct.lTensor (S := L) L e.symm.toAlgHom).toMonoidHom u, ?_⟩
  rw [tensorNormUnits_naturality, hu]
  exact Units.ext (e.symm_apply_apply _)

set_option maxHeartbeats 600000 in
theorem exists_rational_ambientCyclicNorm (h : IsCyclicAlgebra σ l) (hp : IsField (P ⊗[k] L))
    (g : Ambient k K P k) (x : Ambient k K P (L ⊗[k] Adeles k))
    (hx : IsAmbientCyclicNorm σ l (ambientMap (Algebra.ofId k (Adeles k)) g) x) :
    ∃ x₀, IsAmbientCyclicNorm σ l g x₀ := by
  obtain ⟨h₁, h₂⟩ := (isAmbientCyclicNorm_iff h _ _).mp hx
  obtain ⟨b, hb⟩ := fixedNormLift h hp (centralizerFlatten k K P k g.1) _
    (h₁.trans (centralizerFlatten_map (Algebra.ofId k (Adeles k)) g.1))
  obtain ⟨c, hc⟩ := scalarNormLift h g.2 x.2 h₂
  let e := ambientExchange k K P L k
  refine ⟨e.symm (b, c), (isAmbientCyclicNorm_iff h _ _).mpr ?_⟩
  change tensorNormUnits k L (FixedAlgebra k P k) (e (e.symm (b, c))).1 = _ ∧
    tensorNormUnits k L k (e (e.symm (b, c))).2 = _
  rw [e.apply_symm_apply]
  exact ⟨hb, hc⟩

set_option maxHeartbeats 800000 in
/-- Cyclic descent, the two rational norm lifts, and the compatible
coboundary in the fixed field. -/
theorem cyclicNormResolution : CyclicNormResolution := by
  intro k K P L _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ l h hp
  have ht := fixedCyclicDescent_rational (K := K) h
  refine ⟨⟨ambientCyclicDescent_rational h, ht⟩,
    ⟨ambientCyclicDescent_adelic h, fixedCyclicDescent_adelic h⟩, ?_⟩
  rintro g hg ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := exists_rational_ambientCyclicNorm h hp g x hx
  let i : Ambient k K P k →* Ambient k K P (L ⊗[k] k) := ambientMap (cyclicInclusion k L k)
  let t : Ambient k K P (L ⊗[k] k) →* Ambient k K P (L ⊗[k] k) :=
    ambientMap (coefficientConjugate k L k σ)
  let q := resolution k K P (L ⊗[k] k)
  have he : cyclicOrbitProduct (B := Ambient k K P (L ⊗[k] k)) t l x₀ = i g := hx₀
  have hy : cyclicOrbitProduct (fixedUnitMap K (coefficientConjugate k L k σ)) l (q x₀) = 1 := by
    refine (cyclicOrbitProduct_map (B := Ambient k K P (L ⊗[k] k))
      (D := (FixedAlgebra k K (L ⊗[k] k))ˣ) (s := t)
      (t := fixedUnitMap K (coefficientConjugate k L k σ)) q
      (resolution_map (K := K) (P := P) (coefficientConjugate k L k σ)) l x₀).symm.trans ?_
    rw [he]
    exact (resolution_map (cyclicInclusion k L k) g).trans (by rw [hg, map_one])
  obtain ⟨d₀, hd₀⟩ := ht.hilbert _ hy
  exact ⟨x₀, d₀, hx₀, hd₀.symm⟩

end Langlands.BaseChange.Unitary.SimilitudeTorus
