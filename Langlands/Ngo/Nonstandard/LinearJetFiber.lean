import Langlands.Ngo.Nonstandard.OpenParameter
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Affine coordinates for a prescribed linear jet -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory TensorProduct Module MvPolynomial

namespace Langlands.Ngo.Nonstandard

/-- A finite dimensional parameter space and a surjective linear restriction
with prescribed value. -/
structure LinearJetFiber (k : Type u) [Field k] where
  V : Type u
  [addV : AddCommGroup V]
  [modV : Module k V]
  [finV : Module.Finite k V]
  W : Type u
  [addW : AddCommGroup W]
  [modW : Module k W]
  ev : V →ₗ[k] W
  onto : Function.Surjective ev
  value : W

namespace LinearJetFiber
attribute [local instance] addV modV finV addW modW
variable {k : Type u} [Field k] (J : LinearJetFiber k)

abbrev ι := Module.Free.ChooseBasisIndex k (LinearMap.ker J.ev)
abbrev σ := Module.Free.ChooseBasisIndex k J.V
abbrev direction := Module.Free.chooseBasis k (LinearMap.ker J.ev)
abbrev basis := Module.Free.chooseBasis k J.V

def origin : J.V := (J.onto J.value).choose

theorem ev_origin : J.ev J.origin = J.value := (J.onto J.value).choose_spec

section
variable {E : Type u} [CommRing E] [Algebra k E]

/-- Translate a combination of a basis of the kernel by a fixed lift. -/
def parametrize (x : J.ι → E) : E ⊗[k] J.V :=
  (1 : E) ⊗ₜ[k] J.origin + (LinearMap.ker J.ev).subtype.baseChange E
    ((J.direction.baseChange E).equivFun.symm x)

theorem parametrize_sum (x : J.ι → E) :
    J.parametrize x = (1 : E) ⊗ₜ[k] J.origin +
      ∑ i, x i • ((1 : E) ⊗ₜ[k] (J.direction i : J.V)) := by
  simp only [parametrize, Basis.equivFun_symm_apply, map_sum, map_smul, Basis.baseChange_apply,
    LinearMap.baseChange_tmul, Submodule.subtype_apply]

theorem prescribed (x : J.ι → E) :
    J.ev.baseChange E (J.parametrize x) = (1 : E) ⊗ₜ[k] J.value := by
  rw [parametrize_sum]
  simp only [map_add, LinearMap.baseChange_tmul, ev_origin, map_sum, map_smul,
    LinearMap.mem_ker.mp (J.direction _).property, tmul_zero, smul_zero, Finset.sum_const_zero, add_zero]

theorem injective : Function.Injective (J.parametrize (E := E)) := by
  intro x y h
  apply (J.direction.baseChange E).equivFun.symm.injective
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := E) _ (LinearMap.ker J.ev).injective_subtype
  exact add_left_cancel h

theorem range_parametrize : Set.range (J.parametrize (E := E)) =
    {v | J.ev.baseChange E v = (1 : E) ⊗ₜ[k] J.value} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact J.prescribed x
  · intro hv
    have h : v - (1 : E) ⊗ₜ[k] J.origin ∈ LinearMap.ker (J.ev.baseChange E) := by
      rw [LinearMap.mem_ker, map_sub, LinearMap.baseChange_tmul, ev_origin, sub_eq_zero]
      exact hv
    have hr : LinearMap.ker (J.ev.baseChange E) =
        LinearMap.range ((LinearMap.ker J.ev).subtype.baseChange E) :=
      Module.Flat.ker_lTensor_eq E E J.ev
    rw [hr] at h
    obtain ⟨w, hw⟩ := h
    refine ⟨(J.direction.baseChange E).equivFun w, ?_⟩
    rw [parametrize, LinearEquiv.symm_apply_apply, hw, add_sub_cancel]

/-- Ambient coordinates of a parameter, expressed over the ground field. -/
def coordinate (j : J.σ) : MvPolynomial J.ι k :=
  C (J.basis.repr J.origin j) + ∑ i, X i * C (J.basis.repr (J.direction i : J.V) j)

theorem coordinate_eval (x : J.ι → E) (j : J.σ) :
    aeval x (J.coordinate j) = (J.basis.baseChange E).equivFun (J.parametrize x) j := by
  rw [coordinate, parametrize_sum]
  simp [Basis.equivFun_apply, Algebra.smul_def]

end

/-- The affine linear map from the space of free parameters to the ambient space. -/
def map : Spec (.of (MvPolynomial J.ι k)) ⟶ Spec (.of (MvPolynomial J.σ k)) :=
  Spec.map (CommRingCat.ofHom (aeval J.coordinate).toRingHom)

theorem map_over : J.map ≫ Spec.algebraMap k (MvPolynomial J.σ k) =
    Spec.algebraMap k (MvPolynomial J.ι k) := by
  rw [map, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext a : 2
  exact (aeval J.coordinate).commutes a

/-- In affine coordinates, a vector over an extension field determines a point. -/
def vector {E : Type u} [Field E] [Algebra k E] (v : E ⊗[k] J.V) :
    Spec (.of E) ⟶ Spec (.of (MvPolynomial J.σ k)) :=
  Spec.map (CommRingCat.ofHom (aeval ((J.basis.baseChange E).equivFun v)).toRingHom)

theorem map_apply {E : Type u} [Field E] [Algebra k E] (x : J.ι → E) :
    Spec.map (CommRingCat.ofHom (aeval (R := k) x).toRingHom) ≫ J.map = J.vector (J.parametrize x) := by
  have h : (aeval x).comp (aeval J.coordinate) = aeval ((J.basis.baseChange E).equivFun (J.parametrize x)) := by
    ext j
    simp only [AlgHom.comp_apply, aeval_X, coordinate_eval]
  rw [map, vector, ← Spec.map_comp, ← h]
  rfl

/-- Any field point of the parameter space gives a vector satisfying the jet equation. -/
theorem map_fieldPoint {E : Type u} [Field E] [Algebra k E]
    (y : Spec (.of E) ⟶ Spec (.of (MvPolynomial J.ι k)))
    (hy : y ≫ Spec.algebraMap k (MvPolynomial J.ι k) = Spec.algebraMap k E) :
    ∃ v : E ⊗[k] J.V, J.ev.baseChange E v = (1 : E) ⊗ₜ[k] J.value ∧ y ≫ J.map = J.vector v := by
  let p : MvPolynomial J.ι k →ₐ[k] E := Spec.homEquivAlgHom ⟨y, hy⟩
  have eq : Spec.map (CommRingCat.ofHom p.toRingHom) = y :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨y, hy⟩)
  refine ⟨J.parametrize (p ∘ X), J.prescribed _, ?_⟩
  rw [aeval_unique p] at eq
  rw [← eq, map_apply]

variable (O : (Spec (.of (MvPolynomial J.σ k))).Opens)

/-- A geometric vector with the prescribed jet in the allowed locus. -/
def Meets : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
    (v : K ⊗[k] J.V), J.ev.baseChange K v = (1 : K) ⊗ₜ[k] J.value ∧
    Set.range (J.vector v).base ⊆ O

theorem preimage_nonempty (h : J.Meets O) :
    ∃ x : PrimeSpectrum (MvPolynomial J.ι k), x ∈ J.map ⁻¹ᵁ O := by
  obtain ⟨K, _, _, _, v, hv, sub⟩ := h
  obtain ⟨x, rfl⟩ := (J.range_parametrize (E := K)).symm ▸
    (show v ∈ {v | J.ev.baseChange K v = (1 : K) ⊗ₜ[k] J.value} from hv)
  rw [← map_apply] at sub
  let q := Spec.map (CommRingCat.ofHom (aeval (R := k) x).toRingHom)
  exact ⟨q (IsLocalRing.closedPoint _), sub ⟨IsLocalRing.closedPoint _, rfl⟩⟩

variable {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsSeparated Z.hom] (h : J.Meets O)
    (i : Over.mk (O.ι ≫ Spec.algebraMap k (MvPolynomial J.σ k)) ⟶ Z)

/-- Restrict the given comparison map to the allowed parameters of the fibre. -/
def onOpen : OpenParameter k where
  Z := Z
  ι := J.ι
  U := J.map ⁻¹ᵁ O
  nonempty := J.preimage_nonempty O h
  i := Over.homMk (J.map.resLE O _ le_rfl ≫ i.left) (by
    rw [Category.assoc, Over.w]
    change _ ≫ O.ι ≫ Spec.algebraMap k (MvPolynomial J.σ k) = _
    rw [Scheme.Hom.resLE_comp_ι_assoc, map_over]
    rfl)

/-- Recover the ambient vector and its jet from any parameter in this open. -/
theorem onOpen_vector {E : Type u} [Field E] [Algebra k E] (y : (J.onOpen O h i).Parameters E) :
    ∃ v : E ⊗[k] J.V, J.ev.baseChange E v = (1 : E) ⊗ₜ[k] J.value ∧
      (y.1 ≫ J.map.resLE O _ le_rfl) ≫ O.ι = J.vector v := by
  obtain ⟨v, hv, eq⟩ := J.map_fieldPoint (E := E) (y.1 ≫ (J.map ⁻¹ᵁ O).ι)
    (by rw [Category.assoc]; exact y.2)
  exact ⟨v, hv, by rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc]; exact eq⟩

/-- One geometric solution in the open yields solutions over every
sufficiently large finite extension, with the same prescribed jet. -/
theorem vectors_large [Finite k] (meets : J.Meets O) :
    ∃ n₀ : ℕ, ∀ (E : Type u) [Field E] [Algebra k E] [Finite E], n₀ ≤ Module.finrank k E →
      ∃ v : E ⊗[k] J.V, J.ev.baseChange E v = (1 : E) ⊗ₜ[k] J.value ∧
        Set.range (J.vector v).base ⊆ O := by
  let B := Over.mk (𝟙 (Spec (.of k)))
  let a : Over.mk (O.ι ≫ Spec.algebraMap k (MvPolynomial J.σ k)) ⟶ B :=
    Over.homMk _ (Category.comp_id _)
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
  have : QuasiCompact B.hom := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of k))))
  have : IsSeparated B.hom := inferInstanceAs (IsSeparated (𝟙 (Spec (.of k))))
  obtain ⟨n₀, hn⟩ := (J.onOpen O meets a).points_large
  refine ⟨n₀, ?_⟩
  intro E _ _ _ hE
  obtain ⟨y⟩ := hn E hE
  obtain ⟨v, hv, eq⟩ := J.onOpen_vector O meets a y
  refine ⟨v, hv, ?_⟩
  rw [← eq, ← O.range_ι]
  rintro _ ⟨x, rfl⟩
  exact ⟨(y.1 ≫ J.map.resLE O _ le_rfl) x, rfl⟩

end LinearJetFiber
end Langlands.Ngo.Nonstandard
