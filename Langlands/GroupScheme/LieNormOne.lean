import Langlands.GroupScheme.LieNormOneStatement
import Langlands.GroupScheme.Lie.DualCommutator
import Langlands.Algebra.ReducedNormDifferential
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Trace-zero coordinates for the reduced-norm-one Lie algebra -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct DualNumber CategoryTheory.MonObj
namespace Langlands.GroupScheme.CentralSimpleUnits
open CentralSimple
open scoped Lie.FieldLie

variable {K A : Type u} [Field K] [Ring A] [Algebra K A]

private lemma coeff_injective {S : Type u} [CommRing S] [Algebra K S]
    {t : S} (ht : t ≠ 0) {a b : A} (h : 1 + t ⊗ₜ[K] a = 1 + t ⊗ₜ[K] b) :
    a = b := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K ht
  have e := congrArg (fun z => TensorProduct.lid K A
    (TensorProduct.map l (LinearMap.id : A →ₗ[K] A) z)) (add_left_cancel h)
  simpa [hl] using e

private lemma dual_tensor (z : DualNumber K ⊗[K] A) :
    ∃ a b : A, z = 1 ⊗ₜ[K] a + ε ⊗ₜ[K] b := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm]⟩
  | tmul r a =>
    refine ⟨r.fst • a, r.snd • a, ?_⟩
    have hr : r.fst • (1 : DualNumber K) + r.snd • ε = r := by
      ext <;> simp
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, hr]

private lemma square_zero_tensor {S : Type u} [CommRing S] [Algebra K S]
    {t : S} (ht : t * t = 0) (a b : A) :
    (t ⊗ₜ[K] a) * (t ⊗ₜ[K] b) = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ht, TensorProduct.zero_tmul]

variable [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

private lemma norm_iff (a : A) :
    reducedNorm K A (DualNumber K) (1 + ε ⊗ₜ[K] a) = 1 ↔ reducedTraceLinear K A a = 0 := by
  have h := reducedNorm_one_add_smul_of_sq_zero K A (DualNumber.eps_mul_eps (R := K))
    ((1 : DualNumber K) ⊗ₜ[K] a)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, reducedTraceBaseChange_tmul, one_mul] at h
  rw [h, add_eq_left]
  constructor
  · intro he
    have hh := congrArg TrivSqZeroExt.snd he
    change (ε * TrivSqZeroExt.inl (reducedTraceLinear K A a) : DualNumber K).snd = 0 at hh
    simpa [TrivSqZeroExt.snd_mul] using hh
  · intro ha
    rw [ha, map_zero, mul_zero]

variable (K A)

private def tensorPoint {S : Type u} [CommRing S] [Algebra K S] :
    Lie.AffinePoints (normOne K A) S →* S ⊗[K] A :=
  (Units.coeHom _).comp ((reducedNormOne K A S).subtype.comp
    (normOneAffinePointsEquiv K A (CommAlgCat.of (CommRingCat.of K) S)).toMonoidHom)

private lemma tensorPoint_inj {S : Type u} [CommRing S] [Algebra K S] :
    Function.Injective (tensorPoint K A (S := S)) := by
  intro x y h
  apply (normOneAffinePointsEquiv K A (CommAlgCat.of (CommRingCat.of K) S)).injective
  exact Subtype.ext (Units.ext h)

private lemma tensorPoint_map {S T : Type u} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : S →ₐ[K] T) (x : Lie.AffinePoints (normOne K A) S) :
    tensorPoint K A (Lie.affineMap (normOne K A) f x) =
      Algebra.TensorProduct.map f (AlgHom.id K A) (tensorPoint K A x) := by
  change (normOneAffinePointsEquiv K A (CommAlgCat.of (CommRingCat.of K) T)
    ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op ≫ x)).val.val = _
  rw [normOneAffinePointsEquiv_val, Category.assoc, FiniteAlgebraUnits.affinePointsEquiv_naturality]
  rfl

private lemma exists_coeff (x : Additive (lieKernel (normOne K A) K)) :
    ∃ a : LinearMap.ker (reducedTraceLinear K A), tensorPoint K A x.toMul.val =
      1 + ε ⊗ₜ[K] a.val := by
  obtain ⟨a, b, he⟩ := dual_tensor (tensorPoint K A x.toMul.val)
  have hx : Lie.reduction (normOne K A) x.toMul.val = 1 := x.toMul.property
  have ht := congrArg (tensorPoint K A) hx
  rw [Lie.reduction, tensorPoint_map, he, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, map_one] at ht
  have ha : a = 1 := by
    have h := congrArg (Algebra.TensorProduct.lid K A) ht
    simpa using h
  rw [ha, ← Algebra.TensorProduct.one_def] at he
  have hb : reducedNorm K A (DualNumber K) (tensorPoint K A x.toMul.val) = 1 :=
    (mem_reducedNormOne K A (DualNumber K) _).mp
      (normOneAffinePointsEquiv K A (CommAlgCat.of (CommRingCat.of K) (DualNumber K))
        x.toMul.val).property
  rw [he, norm_iff] at hb
  exact ⟨⟨b, hb⟩, he⟩

private lemma one_add_unit {B : Type u} [Ring B] (x : B) (hx : x * x = 0) :
    ∃ u : Bˣ, u.val = 1 + x :=
  IsNilpotent.isUnit_one_add (r := x) ⟨2, (pow_two x).trans hx⟩

private lemma coeff_surj (a : LinearMap.ker (reducedTraceLinear K A)) :
    ∃ x : Additive (lieKernel (normOne K A) K), tensorPoint K A x.toMul.val =
      1 + ε ⊗ₜ[K] a.val := by
  obtain ⟨u, hu⟩ := one_add_unit ((ε : DualNumber K) ⊗ₜ[K] a.val)
    (square_zero_tensor DualNumber.eps_mul_eps _ _)
  have hmem : u ∈ reducedNormOne K A (DualNumber K) := by
    rw [mem_reducedNormOne, hu, norm_iff]
    exact a.property
  let e := normOneAffinePointsEquiv K A (CommAlgCat.of (CommRingCat.of K) (DualNumber K))
  let p := e.symm ⟨u, hmem⟩
  have hp : tensorPoint K A p = 1 + ε ⊗ₜ[K] a.val :=
    (congrArg (fun v : reducedNormOne K A (DualNumber K) => v.val.val)
      (e.apply_symm_apply ⟨u, hmem⟩)).trans hu
  have h : Lie.reduction (normOne K A) p = 1 := by
    apply tensorPoint_inj
    rw [Lie.reduction, tensorPoint_map, hp]
    simp
  exact ⟨Additive.ofMul ⟨p, h⟩, hp⟩

private lemma lie_coordinates :
    ∃ e : Additive (lieKernel (normOne K A) K) ≃ₗ[K] LinearMap.ker (reducedTraceLinear K A),
      ∀ x, tensorPoint K A x.toMul.val = 1 + ε ⊗ₜ[K] (e x).val := by
  have hε : (ε : DualNumber K) ≠ 0 :=
    fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)
  choose f hf using exists_coeff K A
  let l : Additive (lieKernel (normOne K A) K) →ₗ[K] LinearMap.ker (reducedTraceLinear K A) :=
    { toFun := f
      map_add' := by
        intro x y
        apply Subtype.ext
        apply coeff_injective (K := K) hε
        rw [← hf]
        change tensorPoint K A (x.toMul.val * y.toMul.val) =
          1 + ε ⊗ₜ[K] ((f x).val + (f y).val)
        rw [map_mul, hf, hf, add_mul, one_mul, mul_add, mul_one,
          square_zero_tensor DualNumber.eps_mul_eps, TensorProduct.tmul_add]
        abel
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply coeff_injective (K := K) hε
        rw [← hf]
        change tensorPoint K A (Lie.affineMap (normOne K A)
          (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) c) x.toMul.val) =
          1 + ε ⊗ₜ[K] (c • (f x).val)
        rw [tensorPoint_map, hf, map_add, map_one, Algebra.TensorProduct.map_tmul]
        change 1 + GeneralLinear.DualNumber.epsilonScale c ε ⊗ₜ[K] (f x).val = _
        rw [GeneralLinear.DualNumber.epsilonScale_eps, TensorProduct.smul_tmul] }
  have hb : Function.Bijective l := by
    constructor
    · intro x y h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply tensorPoint_inj
      change f x = f y at h
      rw [hf, hf, h]
    · intro a
      obtain ⟨x, hx⟩ := coeff_surj K A a
      exact ⟨x, Subtype.ext (coeff_injective hε ((hf x).symm.trans hx))⟩
  exact ⟨LinearEquiv.ofBijective l hb, hf⟩

omit [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] in
private lemma tensor_commutator {S : Type u} [CommRing S] [Algebra K S]
    (δ τ : S) (hd : δ * δ = 0) (he : τ * τ = 0) (a b : A) :
    (1 + δ ⊗ₜ[K] a) * (1 + (τ * δ) ⊗ₜ[K] (b * a - a * b)) * (1 + τ ⊗ₜ[K] b) =
      (1 + τ ⊗ₜ[K] b) * (1 + δ ⊗ₜ[K] a) := by
  let emb : A →ₐ[K] S ⊗[K] A := Algebra.TensorProduct.includeRight
  have h (r : S) (c : A) : r ⊗ₜ[K] c = r • emb c := by
    change _ = r • ((1 : S) ⊗ₜ[K] c)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, h, h, map_sub, map_mul, map_mul]
  exact Lie.one_add_smul_commutator _ _ hd he _ _

private lemma tensorPoint_lift {S : Type u} [CommRing S] [Algebra K S]
    (t : S) (ht : t * t = 0) (x : Additive (lieKernel (normOne K A) K))
    (a : A) (ha : tensorPoint K A x.toMul.val = 1 + ε ⊗ₜ[K] a) :
    tensorPoint K A (Lie.affineMap (normOne K A)
      (Lie.dualLift (CommRingCat.of K) (Algebra.ofId K S) t ht) x.toMul.val) =
      1 + t ⊗ₜ[K] a := by
  rw [tensorPoint_map, ha, map_add, map_one, Algebra.TensorProduct.map_tmul, DualNumber.eps,
    Lie.dualLift_inr, map_one, mul_one, AlgHom.id_apply]

private lemma coeff_bracket {S : Type u} [CommRing S] [Algebra K S]
    (δ τ : S) (hd : δ * δ = 0) (he : τ * τ = 0) (hne : τ * δ ≠ 0)
    (e : Additive (lieKernel (normOne K A) K) ≃ₗ[K] LinearMap.ker (reducedTraceLinear K A))
    (hc : ∀ x, tensorPoint K A x.toMul.val = 1 + ε ⊗ₜ[K] (e x).val)
    (x y : Additive (lieKernel (normOne K A) K)) :
    (e ⁅x, y⁆).val = (e x).val * (e y).val - (e y).val * (e x).val := by
  have hed : τ * δ * (τ * δ) = 0 := by rw [mul_mul_mul_comm, he, zero_mul]
  let p (t : S) (ht : t * t = 0) (z : Additive (lieKernel (normOne K A) K)) :=
    Lie.affineMap (normOne K A) (Lie.dualLift (CommRingCat.of K) (Algebra.ofId K S) t ht)
      z.toMul.val
  have hp (t : S) (ht : t * t = 0) (z) :
      tensorPoint K A (p t ht z) = 1 + t ⊗ₜ[K] (e z).val :=
    tensorPoint_lift K A t ht z _ (hc z)
  have h : p δ hd y * p (τ * δ) hed ⁅x, y⁆ * p τ he x = p τ he x * p δ hd y := by
    have h' : (p δ hd y)⁻¹ * p τ he x * p δ hd y * (p τ he x)⁻¹ = p (τ * δ) hed ⁅x, y⁆ :=
      Lie.commutator_dualLift (normOne K A) (Algebra.ofId K S) δ τ hd he hed y.toMul x.toMul
    rw [← h']
    group
  apply coeff_injective (K := K) hne
  apply ((Group.isUnit (p δ hd y)).map (tensorPoint K A)).mul_left_cancel
  apply ((Group.isUnit (p τ he x)).map (tensorPoint K A)).mul_right_cancel
  have hm := congrArg (tensorPoint K A) h
  simp only [map_mul, hp] at hm
  rw [hp, hp, hm]
  exact (tensor_commutator K A δ τ hd he _ _).symm

set_option maxRecDepth 4000 in
/-- The infinitesimal coefficient in a norm-one point identifies the tangent
bracket with the commutator on the reduced-trace kernel. -/
theorem normOneLie : NormOneLieStatement.{u} := by
  intro K A _ _ _ _ _ _
  obtain ⟨e, he⟩ := lie_coordinates K A
  refine ⟨e, he, ?_⟩
  let δ : DualNumber (DualNumber K) := TrivSqZeroExt.inl ε
  let τ : DualNumber (DualNumber K) := ε
  have hd : δ * δ = 0 := by
    apply TrivSqZeroExt.ext <;> simp [δ, TrivSqZeroExt.snd_mul]
  have hne : τ * δ ≠ 0 := by
    intro h
    have h' := congrArg (fun a : DualNumber (DualNumber K) => a.snd.snd) h
    simp [τ, δ, TrivSqZeroExt.snd_mul] at h'
  exact coeff_bracket K A (S := DualNumber (DualNumber K)) δ τ hd DualNumber.eps_mul_eps hne e he

end Langlands.GroupScheme.CentralSimpleUnits
