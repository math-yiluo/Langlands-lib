import Langlands.BaseChange.Unitary.SimilitudeTorusCyclicDescent
import Mathlib.FieldTheory.Galois.Infinite

/-! # Descent of ambient units over an arbitrary Galois extension -/

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false

private theorem descendUnit {A B Γ : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (s : Γ → B →+* B)
    (hd : ∀ x, (∀ g, s g x = x) → ∃ y, f y = x)
    (u : Bˣ) (hu : ∀ g, Units.map (s g).toMonoidHom u = u) :
    ∃ v, Units.map f.toMonoidHom v = u := by
  obtain ⟨x, hx⟩ := hd u.val (fun g => congrArg Units.val (hu g))
  obtain ⟨y, hy⟩ := hd u.inv (fun g => congrArg Units.val
    (show Units.map (s g).toMonoidHom u⁻¹ = u⁻¹ by rw [map_inv, hu]))
  have he : x * y = 1 := hf (by rw [map_mul, hx, hy, u.val_inv, map_one])
  exact ⟨Units.mkOfMulEqOne x y he, Units.ext hx⟩

variable {k K P F E : Type} [Field k] [Field K] [Field P] [Field F] [Field E]
  [Algebra k K] [Algebra k P] [Algebra K P] [IsScalarTower k K P]
  [Algebra k F] [Algebra k E]

private theorem coeff_map {ι : Type} [DecidableEq ι] (b : Module.Basis ι k K) (f : F →ₐ[k] E)
    (z : K ⊗[k] F) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft (N := E) b (fixedMap K f z) i =
      f (TensorProduct.equivFinsuppOfBasisLeft (N := F) b z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    change TensorProduct.equivFinsuppOfBasisLeft (N := E) b (a ⊗ₜ[k] f x) i = _
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]

theorem fixedMap_field_injective (K : Type) [Field K] [Algebra k K] (f : F →ₐ[k] E) :
    Function.Injective (fixedMap K f) := by
  classical
  intro x y he
  let b := Module.Free.chooseBasis k K
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := F) b).injective
  ext i
  apply f.injective
  exact (coeff_map b f x i).symm.trans (by rw [he]; exact coeff_map b f y i)

variable [Algebra F E] [IsScalarTower k F E]

local notation "ι" => IsScalarTower.toAlgHom k F E
local notation "act[" ρ "]" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom ρ)

variable [IsGalois F E]

private theorem descendFixed [FiniteDimensional k K] (x : K ⊗[k] E)
    (hx : ∀ ρ : E ≃ₐ[F] E, fixedMap K act[ρ] x = x) :
    ∃ y, fixedMap K ι y = x := by
  classical
  let b := Module.Free.chooseBasis k K
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := E) b
  have h (i : Module.Free.ChooseBasisIndex k K) : ∃ t : F, algebraMap F E t = e x i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro ρ
    change act[ρ] (e x i) = e x i
    rw [show act[ρ] (e x i) = e (fixedMap K act[ρ] x) i from (coeff_map b _ _ _).symm, hx]
  choose t ht using h
  refine ⟨(TensorProduct.equivFinsuppOfBasisLeft (N := F) b).symm
    (Finsupp.equivFunOnFinite.symm t), e.injective ?_⟩
  ext i
  unfold e
  rw [coeff_map, LinearEquiv.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm]
  exact ht i

/-- The extension of coefficients on the two terms before imposing the
similitude condition identifies the original group with the fixed elements. -/
theorem descendAmbient [FiniteDimensional k P] (x : Ambient k K P E)
    (hx : ∀ ρ : E ≃ₐ[F] E, ambientMap act[ρ] x = x) : ∃ y, ambientMap ι y = x := by
  have hp (ρ : E ≃ₐ[F] E) : fixedUnitMap P act[ρ] (centralizerFlatten k K P E x.1) =
      centralizerFlatten k K P E x.1 := by
    rw [← centralizerFlatten_map]
    exact congrArg (centralizerFlatten k K P E) (congrArg Prod.fst (hx ρ))
  obtain ⟨a, ha⟩ := descendUnit (fixedMap P ι).toRingHom (fixedMap_field_injective P ι)
    (fun ρ : E ≃ₐ[F] E => (fixedMap P act[ρ]).toRingHom) (descendFixed (F := F)) _ hp
  obtain ⟨b, hb⟩ := descendUnit (algebraMap F E) (algebraMap F E).injective
    (fun ρ : E ≃ₐ[F] E => ρ.toAlgHom.toRingHom)
    (fun z hz => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr hz) x.2
    (fun ρ => congrArg Prod.snd (hx ρ))
  refine ⟨((centralizerFlatten k K P F).symm a, b), Prod.ext ?_ hb⟩
  apply (centralizerFlatten k K P E).injective
  change centralizerFlatten k K P E (Units.map (centralizerMap K P ι).toMonoidHom
    ((centralizerFlatten k K P F).symm a)) = _
  rw [centralizerFlatten_map, MulEquiv.apply_symm_apply]
  exact ha

end Langlands.BaseChange.Unitary.SimilitudeTorus
