import Langlands.GroupScheme.AffineWeilEvaluation
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.AffinePointBaseChangeSmooth

/-! # Adjoint weights of a split torus in a Weil restriction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

namespace Langlands.GroupScheme.AffineWeil

/-! ### Dual numbers and scalar extension -/

section DualTensor

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]
  (A : Type u) [CommRing A] [Algebra K A]

/-- The coefficientwise comparison `L ⊗[K] A[ε] → (L ⊗[K] A)[ε]`. -/
def dualTensor : L ⊗[K] DualNumber A →ₐ[L] DualNumber (L ⊗[K] A) :=
  Algebra.TensorProduct.lift (Algebra.ofId L (DualNumber (L ⊗[K] A)))
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K)
      (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A))
    (fun _ _ => Commute.all _ _)

variable {A}

private theorem dualTensor_tmul (l : L) (z : DualNumber A) :
    dualTensor K L A (l ⊗ₜ z) = TrivSqZeroExt.inl (l ⊗ₜ[K] (1 : A)) *
      GeneralLinear.DualNumber.coefficientMap
        (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toRingHom z :=
  rfl

@[simp] theorem dualTensor_tmul_fst (l : L) (z : DualNumber A) :
    (dualTensor K L A (l ⊗ₜ z)).fst = l ⊗ₜ z.fst := by
  rw [dualTensor_tmul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    GeneralLinear.DualNumber.coefficientMap_fst]
  change l ⊗ₜ[K] (1 : A) * ((1 : L) ⊗ₜ z.fst) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp] theorem dualTensor_tmul_snd (l : L) (z : DualNumber A) :
    (dualTensor K L A (l ⊗ₜ z)).snd = l ⊗ₜ z.snd := by
  rw [dualTensor_tmul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    GeneralLinear.DualNumber.coefficientMap_snd, smul_zero, add_zero, smul_eq_mul]
  change l ⊗ₜ[K] (1 : A) * ((1 : L) ⊗ₜ z.snd) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Reduction modulo `ε` is the scalar extension of reduction modulo `ε`. -/
theorem fstHom_comp_dualTensor :
    (TrivSqZeroExt.fstHom (CommRingCat.of L) (L ⊗[K] A) (L ⊗[K] A)).comp (dualTensor K L A) =
      Algebra.TensorProduct.lTensor (S := L) L (TrivSqZeroExt.fstHom (CommRingCat.of K) A A) := by
  apply Algebra.TensorProduct.ext'
  intro l z
  change (dualTensor K L A (l ⊗ₜ z)).fst = l ⊗ₜ z.fst
  exact dualTensor_tmul_fst K L l z

/-- Constant dual numbers are the scalar extension of constant dual numbers. -/
theorem dualTensor_comp_lTensor_inl :
    (dualTensor K L A).comp
        (Algebra.TensorProduct.lTensor (S := L) L (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A)) =
      TrivSqZeroExt.inlAlgHom (CommRingCat.of L) (L ⊗[K] A) (L ⊗[K] A) := by
  apply Algebra.TensorProduct.ext'
  intro l a
  change dualTensor K L A (l ⊗ₜ TrivSqZeroExt.inl a) = TrivSqZeroExt.inl (l ⊗ₜ a)
  apply TrivSqZeroExt.ext
  · rw [dualTensor_tmul_fst]
    rfl
  · rw [dualTensor_tmul_snd]
    exact TensorProduct.tmul_zero _ _

theorem dualTensor_lTensor_inl (x : L ⊗[K] A) :
    dualTensor K L A
        (Algebra.TensorProduct.lTensor (S := L) L (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A) x) =
      TrivSqZeroExt.inl x :=
  DFunLike.congr_fun (dualTensor_comp_lTensor_inl K L) x

/-- Change of coefficients commutes with the comparison. -/
theorem dualTensor_comp_lTensor_coefficient {A' : Type u} [CommRing A'] [Algebra K A']
    (f : A →ₐ[K] A') :
    (dualTensor K L A').comp (Algebra.TensorProduct.lTensor (S := L) L
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) f)) =
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of L)
        (Algebra.TensorProduct.lTensor (S := L) L f)).comp (dualTensor K L A) := by
  apply Algebra.TensorProduct.ext'
  intro l z
  change dualTensor K L A' (l ⊗ₜ GeneralLinear.DualNumber.coefficientAlgMap
      (R := CommRingCat.of K) f z) =
    GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of L)
      (Algebra.TensorProduct.lTensor (S := L) L f) (dualTensor K L A (l ⊗ₜ z))
  apply TrivSqZeroExt.ext
  · rw [dualTensor_tmul_fst]
    change _ = Algebra.TensorProduct.lTensor (S := L) L f (dualTensor K L A (l ⊗ₜ z)).fst
    rw [dualTensor_tmul_fst]
    rfl
  · rw [dualTensor_tmul_snd]
    change _ = Algebra.TensorProduct.lTensor (S := L) L f (dualTensor K L A (l ⊗ₜ z)).snd
    rw [dualTensor_tmul_snd]
    rfl

/-- Epsilon scaling commutes with the comparison. -/
theorem dualTensor_comp_lTensor_scale (c : A) :
    (dualTensor K L A).comp (Algebra.TensorProduct.lTensor (S := L) L
        (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) c)) =
      (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of L)
        ((1 : L) ⊗ₜ[K] c)).comp (dualTensor K L A) := by
  apply Algebra.TensorProduct.ext'
  intro l z
  change dualTensor K L A (l ⊗ₜ GeneralLinear.DualNumber.epsilonScale c z) =
    GeneralLinear.DualNumber.epsilonScale ((1 : L) ⊗ₜ[K] c) (dualTensor K L A (l ⊗ₜ z))
  apply TrivSqZeroExt.ext
  · rw [dualTensor_tmul_fst, GeneralLinear.DualNumber.epsilonScale_fst,
      GeneralLinear.DualNumber.epsilonScale_fst, dualTensor_tmul_fst]
  · rw [dualTensor_tmul_snd, GeneralLinear.DualNumber.epsilonScale_snd,
      GeneralLinear.DualNumber.epsilonScale_snd, dualTensor_tmul_snd,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private def lTensorInr : L ⊗[K] A →ₗ[K] L ⊗[K] DualNumber A :=
  ((TrivSqZeroExt.inrHom A A).restrictScalars K).lTensor L

private theorem dualTensor_lTensorInr (x : L ⊗[K] A) :
    dualTensor K L A (lTensorInr K L x) = TrivSqZeroExt.inr x := by
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    change dualTensor K L A (l ⊗ₜ TrivSqZeroExt.inr a) = _
    apply TrivSqZeroExt.ext
    · rw [dualTensor_tmul_fst]
      exact TensorProduct.tmul_zero _ _
    · rw [dualTensor_tmul_snd]
      rfl
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, TrivSqZeroExt.inr_add]

/-- The inverse comparison extends each of the two coefficient inclusions. -/
private def dualTensorInv : DualNumber (L ⊗[K] A) →+ L ⊗[K] DualNumber A where
  toFun x :=
    Algebra.TensorProduct.lTensor (S := L) L (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A)
        x.fst + lTensorInr K L x.snd
  map_zero' := by
    simp
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
    abel

theorem dualTensor_bijective : Function.Bijective (dualTensor K L A) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨dualTensorInv K L, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.inductionOn with
    | tmul l z =>
      change Algebra.TensorProduct.lTensor (S := L) L
          (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A) (dualTensor K L A (l ⊗ₜ z)).fst +
        lTensorInr K L (dualTensor K L A (l ⊗ₜ z)).snd =
        l ⊗ₜ z
      rw [dualTensor_tmul_fst, dualTensor_tmul_snd]
      change l ⊗ₜ TrivSqZeroExt.inl z.fst + l ⊗ₜ TrivSqZeroExt.inr z.snd = _
      rw [← TensorProduct.tmul_add, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro x
    change dualTensor K L A
        (Algebra.TensorProduct.lTensor (S := L) L
            (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A) x.fst +
          lTensorInr K L x.snd) = x
    rw [map_add, dualTensor_lTensor_inl, dualTensor_lTensorInr,
      TrivSqZeroExt.inl_fst_add_inr_snd_eq]

end DualTensor

/-! ### The identity kernel of the Weil restriction -/

section Kernel

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (G : GroupScheme (Spec (CommRingCat.of L)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "W" => groupScheme K L G

/-- The original point comparison, written with `Lie.affineMap`. -/
theorem pointsEquiv_affineMap {T T' : Type u} [CommRing T] [CommRing T'] [Algebra K T]
    [Algebra K T'] (a : T →ₐ[K] T') (p : Lie.AffinePoints W T) :
    pointsEquiv K L G T' (Lie.affineMap W a p) =
      Lie.affineMap G (Algebra.TensorProduct.lTensor (S := L) L a) (pointsEquiv K L G T p) :=
  pointsEquiv_naturality K L G a p

/-- The dual-number kernel of `R_{L/K}(G)` over `A` maps to the dual-number kernel of `G`
over `L ⊗[K] A`. -/
def kernelTensor (A : Type u) [CommRing A] [Algebra K A] :
    lieKernel W A →* lieKernel G (L ⊗[K] A) where
  toFun x := ⟨Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val), by
    change Lie.affineMap G (TrivSqZeroExt.fstHom (CommRingCat.of L) (L ⊗[K] A) (L ⊗[K] A))
      (Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val)) = 1
    rw [← Lie.affineMap_comp, fstHom_comp_dualTensor, ← pointsEquiv_affineMap]
    change pointsEquiv K L G A (Lie.reduction W x.val) = 1
    rw [x.property, map_one]⟩
  map_one' := by
    apply Subtype.ext
    change Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    change Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A)
        (x.val * y.val)) =
      Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val) *
        Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) y.val)
    rw [map_mul, map_mul]

@[simp] theorem kernelTensor_val (A : Type u) [CommRing A] [Algebra K A] (x : lieKernel W A) :
    (kernelTensor K L G A x).val =
      Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val) := rfl

/-- The comparison is natural in the test algebra. -/
theorem kernelTensor_map {A A' : Type u} [CommRing A] [Algebra K A] [CommRing A']
    [Algebra K A'] (f : A →ₐ[K] A') (x : lieKernel W A) :
    kernelTensor K L G A' (lieKernelMap W f x) =
      lieKernelMap G (Algebra.TensorProduct.lTensor (S := L) L f) (kernelTensor K L G A x) := by
  apply Subtype.ext
  change Lie.affineMap G (dualTensor K L A') (pointsEquiv K L G (DualNumber A')
      (Lie.affineMap W (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) f)
        x.val)) =
    Lie.affineMap G (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of L)
        (Algebra.TensorProduct.lTensor (S := L) L f))
      (Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val))
  rw [pointsEquiv_affineMap, ← Lie.affineMap_comp, ← Lie.affineMap_comp,
    dualTensor_comp_lTensor_coefficient]

/-- The comparison carries conjugation to conjugation. -/
theorem kernelTensor_conj (A : Type u) [CommRing A] [Algebra K A]
    (g : Lie.AffinePoints W A) (x : lieKernel W A) :
    kernelTensor K L G A (lieKernelConjugation W g x) =
      lieKernelConjugation G (pointsEquiv K L G A g) (kernelTensor K L G A x) := by
  apply Subtype.ext
  have hc : Lie.affineMap G (dualTensor K L A)
      (pointsEquiv K L G (DualNumber A) (Lie.constant W g)) =
      Lie.constant G (pointsEquiv K L G A g) := by
    change Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A)
        (Lie.affineMap W (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A) g)) =
      Lie.affineMap G (TrivSqZeroExt.inlAlgHom (CommRingCat.of L) (L ⊗[K] A) (L ⊗[K] A))
        (pointsEquiv K L G A g)
    rw [pointsEquiv_affineMap, ← Lie.affineMap_comp, dualTensor_comp_lTensor_inl]
  change Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A)
      (Lie.constant W g * x.val * (Lie.constant W g)⁻¹)) =
    Lie.constant G (pointsEquiv K L G A g) *
      Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val) *
        (Lie.constant G (pointsEquiv K L G A g))⁻¹
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hc]

/-- The comparison carries epsilon scaling by `c` to epsilon scaling by `1 ⊗ c`. -/
theorem kernelTensor_scale (A : Type u) [CommRing A] [Algebra K A] (c : A)
    (x : lieKernel W A) :
    kernelTensor K L G A (lieKernelScale W c x) =
      lieKernelScale G ((1 : L) ⊗ₜ[K] c) (kernelTensor K L G A x) := by
  apply Subtype.ext
  change Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A)
      (Lie.affineMap W (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) c)
        x.val)) =
    Lie.affineMap G (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of L)
        ((1 : L) ⊗ₜ[K] c))
      (Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val))
  rw [pointsEquiv_affineMap, ← Lie.affineMap_comp, ← Lie.affineMap_comp,
    dualTensor_comp_lTensor_scale]

theorem kernelTensor_injective [IsAffineHom G.X.hom]
    (A : Type u) [CommRing A] [Algebra K A] :
    Function.Injective (kernelTensor K L G A) := by
  intro x y h
  apply Subtype.ext
  apply (pointsEquiv K L G (DualNumber A)).injective
  have hv : Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) x.val) =
      Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) y.val) :=
    congrArg Subtype.val h
  have hinj : Function.Injective (fun a : L ⊗[K] DualNumber A =>
      (dualTensor K L A a, dualTensor K L A a)) := fun a b hab =>
    (dualTensor_bijective K L).1 (congrArg Prod.fst hab)
  exact Lie.affineMap_jointly_injective G _ _ hinj hv hv

theorem kernelTensor_surjective (A : Type u) [CommRing A] [Algebra K A] :
    Function.Surjective (kernelTensor K L G A) := by
  intro y
  let e := AlgEquiv.ofBijective (dualTensor K L A) (dualTensor_bijective K L)
  let p := (pointsEquiv K L G (DualNumber A)).symm (Lie.affineMap G e.symm.toAlgHom y.val)
  have he : (dualTensor K L A).comp e.symm.toAlgHom = AlgHom.id L (DualNumber (L ⊗[K] A)) :=
    AlgHom.ext fun z => e.apply_symm_apply z
  have hp : Lie.affineMap G (dualTensor K L A) (pointsEquiv K L G (DualNumber A) p) = y.val := by
    simp only [p, MulEquiv.apply_symm_apply]
    rw [← Lie.affineMap_comp, he, Lie.affineMap_id]
  refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
  change Lie.reduction W p = 1
  apply (pointsEquiv K L G A).injective
  rw [map_one]
  change pointsEquiv K L G A
    (Lie.affineMap W (TrivSqZeroExt.fstHom (CommRingCat.of K) A A) p) = 1
  rw [pointsEquiv_affineMap, ← fstHom_comp_dualTensor, Lie.affineMap_comp, hp]
  exact y.property

end Kernel

/-! ### Torus weights and the evaluation of Weil restriction -/

section TestAlgebras

variable (K L A : Type u) [CommRing K] [CommRing L] [Algebra K L]
  [CommRing A] [Algebra K A]

/-- The tensor test algebra with its `K`-algebra structure restricted through `L`. -/
private def TensorTest := L ⊗[K] A

private instance : CommRing (TensorTest K L A) := inferInstanceAs (CommRing (L ⊗[K] A))

private instance : Algebra L (TensorTest K L A) := inferInstanceAs (Algebra L (L ⊗[K] A))

private instance : Algebra K (TensorTest K L A) :=
  Algebra.compHom (TensorTest K L A) (algebraMap K L)

variable {A}

private def TensorTest.equiv : L ⊗[K] A ≃ₐ[L] TensorTest K L A where
  __ := RingEquiv.refl (L ⊗[K] A)
  commutes' _ := rfl

private def TensorTest.incl : A →ₐ[K] TensorTest K L A where
  __ := (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toRingHom
  commutes' k := by
    change (1 : L) ⊗ₜ[K] algebraMap K A k = algebraMap K L k ⊗ₜ[K] (1 : A)
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := K) (A := L) (B := A) k).symm

variable (B : Type u) [CommRing B] [Algebra L B]

/-- Evaluation multiplies the left scalar into the test algebra. -/
private def tensorMul :
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    L ⊗[K] B →ₐ[L] B :=
  (evaluationCoefficientMap K L (CommAlgCat.of L B)).hom

private theorem tensorMul_tmul (l : L) (b : B) :
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    tensorMul K L B (l ⊗ₜ[K] b) = algebraMap L B l * b :=
  evaluationCoefficientMap_tmul K L (CommAlgCat.of L B) l b

end TestAlgebras

section Weights

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (G : GroupScheme (Spec (CommRingCat.of L)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "W" => groupScheme K L G
local notation "b" => algebraBaseMap K L

/-- The identification of the Lie kernel over `K` with the original Lie kernel over `L`. -/
def kernelWeil : lieKernel W K →* lieKernel G L :=
  (lieKernelMap G (Algebra.TensorProduct.rid K L L).toAlgHom).comp (kernelTensor K L G K)

omit [LocallyOfFiniteType G.X.hom] in
private theorem lieKernelMap_bijective {A B : Type u}
    [CommRing A] [CommRing B] [Algebra L A] [Algebra L B] (e : A ≃ₐ[L] B) :
    Function.Bijective (lieKernelMap G e.toAlgHom) :=
  (Additive.ofMul.trans ((Lie.kernelCoefficientEquiv G e).toEquiv.trans
    Additive.ofMul.symm)).bijective

theorem kernelWeil_bijective : Function.Bijective (kernelWeil K L G) :=
  (lieKernelMap_bijective L G (Algebra.TensorProduct.rid K L L)).comp
    ⟨kernelTensor_injective K L G K, kernelTensor_surjective K L G K⟩

private theorem kernelWeil_map (B : Type u) [CommRing B] [Algebra L B] (x : lieKernel W K) :
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    lieKernelMap G (tensorMul K L B)
      (kernelTensor K L G B (lieKernelMap W (Algebra.ofId K B) x)) =
      lieKernelMap G (Algebra.ofId L B) (kernelWeil K L G x) := by
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  change _ = lieKernelMap G (Algebra.ofId L B)
    (lieKernelMap G (Algebra.TensorProduct.rid K L L).toAlgHom (kernelTensor K L G K x))
  rw [kernelTensor_map, ← lieKernelMap_comp, ← lieKernelMap_comp]
  refine congrArg (fun f : L ⊗[K] K →ₐ[L] B =>
    lieKernelMap G f (kernelTensor K L G K x)) ?_
  apply Algebra.TensorProduct.ext'
  intro l k
  change tensorMul K L B (l ⊗ₜ[K] (algebraMap K B k)) =
    algebraMap L B (Algebra.TensorProduct.rid K L L (l ⊗ₜ[K] k))
  rw [tensorMul_tmul, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, map_mul, mul_comm]
  rfl

variable {T : CommGroupScheme (Spec (CommRingCat.of K))}
  (w : T.toGrp ⟶ groupScheme K L G)

local notation "T_L" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T

private def evaluatedTorusMap : (T_L).toGrp ⟶ G :=
  (GroupScheme.baseChange b).map w ≫ evaluation K L G

local notation "w_e" => evaluatedTorusMap K L G w

private theorem evaluation_point (B : Type u) [CommRing B] [Algebra L B]
    (t' : Lie.AffinePoints (T_L).toGrp B) :
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    letI : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
    t' ≫ (w_e).hom.hom =
      Lie.affineMap G (tensorMul K L B)
        (pointsEquiv K L G B
          (Lie.affineBaseChangeEquiv K L T.toGrp B t' ≫ w.hom.hom)) := by
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  rw [evaluatedTorusMap, Grp.comp_hom_hom, ← Category.assoc]
  rw [evaluation_affinePoints K L G (CommAlgCat.of L B)]
  change Lie.affineMap G (tensorMul K L B)
    (pointsEquiv K L G B ((affinePointsBaseChangeMulEquiv K L B W).symm
      (t' ≫ ((GroupScheme.baseChange b).map w).hom.hom))) = _
  congr 2
  rw [← Lie.affineBaseChangeEquiv_target K L w]
  apply Over.OverMorphism.ext
  rw [affinePointsBaseChangeMulEquiv_symm_left, Lie.affineBaseChangeEquiv_left]

private theorem weight_test (χ : characterLattice T) (x : Additive (lieKernel W K))
    (B : Type u) [CommRing B] [Algebra L B] (t' : Lie.AffinePoints (T_L).toGrp B) :
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    letI : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
    let t := Lie.affineBaseChangeEquiv K L T.toGrp B t'
    let y := lieKernelMapLinear G (Algebra.ofId L B) (Additive.ofMul (kernelWeil K L G x.toMul))
    let z := lieKernelMap W (Algebra.ofId K B) x.toMul
    (adjoint G B (t' ≫ (w_e).hom.hom) y =
        (Lie.characterValue (characterLattice.baseChange b T χ) t' : B) • y) ↔
      (lieKernelMap G (tensorMul K L B)
          (kernelTensor K L G B (lieKernelConjugation W (t ≫ w.hom.hom) z)) =
        lieKernelMap G (tensorMul K L B)
          (kernelTensor K L G B (lieKernelScale W (Lie.characterValue χ t : B) z))) := by
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  dsimp only
  rw [← Additive.toMul.injective.eq_iff]
  simp only [adjoint_toMul, lieKernel_smul_toMul, lieKernelMapLinear_toMul]
  rw [kernelTensor_conj, kernelTensor_scale, lieKernelConjugation_naturality,
    lieKernelMap_scale, kernelWeil_map, ← evaluation_point K L G w B t',
    Lie.characterValue_baseChange]
  simp only [tensorMul_tmul, map_one, one_mul]
  rfl

/-- The adjoint weight for a character of the torus in the Weil restriction agrees
with the weight for the extended character after evaluation. -/
theorem mem_weightSpace_weil_iff (χ : characterLattice T) (x : Additive (lieKernel W K)) :
    x ∈ weightSpace w χ ↔ Additive.ofMul (kernelWeil K L G x.toMul) ∈
      weightSpace (T := T_L) (w_e) (characterLattice.baseChange b T χ) := by
  constructor
  · intro hx B _ _ t'
    let : Algebra K B := Algebra.compHom B (algebraMap K L)
    let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
    have h := hx B (Lie.affineBaseChangeEquiv K L T.toGrp B t')
    have hm := congrArg Additive.toMul h
    simp only [adjoint_toMul, lieKernel_smul_toMul, lieKernelMapLinear_toMul] at hm
    apply (weight_test K L G w χ x B t').mpr
    rw [hm]
  · intro hx A _ _ t
    let B := TensorTest K L A
    let i : A →ₐ[K] B := TensorTest.incl K L
    let e : L ⊗[K] A ≃ₐ[L] B := TensorTest.equiv K L
    let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
    let t' := (Lie.affineBaseChangeEquiv K L T.toGrp B).symm (Lie.affineMap T.toGrp i t)
    have ht : Lie.affineBaseChangeEquiv K L T.toGrp B t' = Lie.affineMap T.toGrp i t :=
      MulEquiv.apply_symm_apply _ _
    have hcoeff : (tensorMul K L B).comp (Algebra.TensorProduct.lTensor (S := L) L i) =
        e.toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro l a
      change tensorMul K L B (l ⊗ₜ[K] i a) = e (l ⊗ₜ[K] a)
      rw [tensorMul_tmul]
      change (l ⊗ₜ[K] (1 : A)) * ((1 : L) ⊗ₜ[K] a) = l ⊗ₜ[K] a
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have he (z : lieKernel W A) :
        lieKernelMap G e.toAlgHom (kernelTensor K L G A z) =
          lieKernelMap G (tensorMul K L B)
            (kernelTensor K L G B (lieKernelMap W i z)) := by
      rw [kernelTensor_map, ← lieKernelMap_comp, hcoeff]
    have hi : i.comp (Algebra.ofId K A) = Algebra.ofId K B := AlgHom.ext i.commutes
    have htw : Lie.affineMap W i (t ≫ w.hom.hom) = Lie.affineMap T.toGrp i t ≫ w.hom.hom := by
      rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
    have hχ : (Lie.characterValue χ (Lie.affineMap T.toGrp i t) : B) =
        i (Lie.characterValue χ t : A) :=
      congrArg Units.val (CocharacterDatum.characterValue_affineMap χ i t)
    apply Additive.toMul.injective
    simp only [adjoint_toMul, lieKernel_smul_toMul, lieKernelMapLinear_toMul]
    apply kernelTensor_injective K L G A
    apply (lieKernelMap_bijective L G e).injective
    rw [he, he, lieKernelConjugation_naturality, lieKernelMap_scale, ← lieKernelMap_comp, hi,
      htw, ← hχ, ← ht]
    exact (weight_test K L G w χ x B t').mp (hx B t')

/-- Roots of a split torus in the Weil restriction are the roots of its
scalar extension acting through evaluation. -/
def WeilRootComparisonStatement : Prop :=
  IsSplitTorus T.toGrp → ∀ χ : characterLattice T,
    χ ∈ roots w ↔ characterLattice.baseChange b T χ ∈ roots (T := T_L) (w_e)

theorem mem_roots_weil_iff : WeilRootComparisonStatement K L G w := by
  intro hT χ
  let e := characterLattice.baseChangeEquiv b T hT
  change (χ ≠ 0 ∧ weightSpace w χ ≠ ⊥) ↔ (e χ ≠ 0 ∧ weightSpace (w_e) (e χ) ≠ ⊥)
  have hχ : χ ≠ 0 ↔ e χ ≠ 0 := by rw [← e.map_zero, e.injective.ne_iff]
  rw [hχ, and_congr_right_iff]
  intro _
  simp only [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hx0⟩
    refine ⟨Additive.ofMul (kernelWeil K L G x.toMul), (mem_weightSpace_weil_iff K L G w χ x).mp hx, ?_⟩
    intro h
    apply hx0
    apply Additive.toMul.injective
    apply (kernelWeil_bijective K L G).injective
    change kernelWeil K L G x.toMul = kernelWeil K L G 1
    rw [map_one]
    exact congrArg Additive.toMul h
  · rintro ⟨y, hy, hy0⟩
    obtain ⟨x, hx⟩ := (kernelWeil_bijective K L G).surjective y.toMul
    refine ⟨Additive.ofMul x, (mem_weightSpace_weil_iff K L G w χ _).mpr ?_, ?_⟩
    · change Additive.ofMul (kernelWeil K L G x) ∈ weightSpace (w_e) (e χ)
      rw [hx]
      exact hy
    · intro h
      apply hy0
      apply Additive.toMul.injective
      rw [← hx, show x = 1 from congrArg Additive.toMul h, map_one]
      rfl

end Weights

end Langlands.GroupScheme.AffineWeil
