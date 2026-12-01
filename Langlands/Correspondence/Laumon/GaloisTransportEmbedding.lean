import Mathlib.FieldTheory.Galois.Basic

/-!
# The Galois embedding of a finite separable extension, transported along separable closures

Let `KY / KX` be a field extension, `ΩX` an extension of `KX` and `ΩY` an extension of `KY`, and
let `τ : ΩY ≃+* ΩX` be a ring isomorphism that restricts to the identity of `KX`, that is
`τ (a) = a` for `a ∈ KX ⊆ KY ⊆ ΩY`. Conjugation by `τ` carries a `KY`-automorphism `σ` of `ΩY`
to the `KX`-automorphism `τ σ τ⁻¹` of `ΩX` (`galoisTransportHom`). When `KY / KX` is finite
separable and `ΩY` and `ΩX` are separable closures of `KY` and `KX` respectively, conjugation
identifies `Gal(ΩY/KY)` with the open subgroup `Gal(ΩX/τ(KY))` of `Gal(ΩX/KX)`.

With `ΩX = ΩY` and `τ` the identity, the range is the fixing subgroup of `KY`. Two inclusions
along which representations are induced are applications of this subgroup construction:
`Gal(L/K') ⊆ Gal(L/K)` for a finite Galois extension `L / K` containing `K'`, in Serre,
*Local Fields*, VI §2, Proposition 4 and its corollary; and, in the local step of Raynaud,
Séminaire Bourbaki 286, §4, Lemme 1 (through Proposition 1(c)), `Gal(M/K'_{x'}) ⊆ Gal(M/K_x)`
for the completed fields `K_x` and `K'_{x'}` at a point `x'` above `x` and a finite Galois
extension `M / K_x` containing `K'_{x'}`.

## Main results

* `galoisTransportHom τ hτ : (ΩY ≃ₐ[KY] ΩY) →* (ΩX ≃ₐ[KX] ΩX)`, `σ ↦ τ σ τ⁻¹`;
* `galoisTransportHom_injective`;
* `galoisTransportField`: the image `τ(KY)`, an intermediate field of `ΩX / KX`;
* `range_galoisTransportHom`: the range is the fixing subgroup of `τ(KY)`;
* `index_range_galoisTransportHom`: if `ΩX / KX` is Galois, the index of the range is
  `[KY : KX]`, so the range has finite index when `KY / KX` is finite (an instance).
-/

namespace Langlands.Henniart.Laumon

variable {KX KY ΩX ΩY : Type*} [Field KX] [Field KY] [Field ΩX] [Field ΩY]
  [Algebra KX KY] [Algebra KX ΩX] [Algebra KY ΩY]

/-- **Transport of Galois automorphisms.** For a ring isomorphism `τ : ΩY ≃+* ΩX` restricting to
the identity of `KX` (`hτ`), the `KX`-automorphism `τ σ τ⁻¹` of `ΩX` attached to a
`KY`-automorphism `σ` of `ΩY`. -/
def galoisTransportHom (τ : ΩY ≃+* ΩX)
    (hτ : ∀ a : KX, τ (algebraMap KY ΩY (algebraMap KX KY a)) = algebraMap KX ΩX a) :
    (ΩY ≃ₐ[KY] ΩY) →* (ΩX ≃ₐ[KX] ΩX) where
  toFun σ :=
    { toRingEquiv := (τ.symm.trans σ.toRingEquiv).trans τ
      commutes' := fun a ↦ by
        have h : τ.symm (algebraMap KX ΩX a) = algebraMap KY ΩY (algebraMap KX KY a) := by
          rw [← hτ a, RingEquiv.symm_apply_apply]
        change τ (σ (τ.symm (algebraMap KX ΩX a))) = algebraMap KX ΩX a
        rw [h, AlgEquiv.commutes, hτ] }
  map_one' := by
    ext x
    change τ (τ.symm x) = x
    exact τ.apply_symm_apply x
  map_mul' σ σ' := by
    ext x
    change τ ((σ * σ') (τ.symm x)) = τ (σ (τ.symm (τ (σ' (τ.symm x)))))
    rw [RingEquiv.symm_apply_apply]
    rfl

variable (τ : ΩY ≃+* ΩX)
  (hτ : ∀ a : KX, τ (algebraMap KY ΩY (algebraMap KX KY a)) = algebraMap KX ΩX a)

@[simp]
theorem galoisTransportHom_apply (σ : ΩY ≃ₐ[KY] ΩY) (x : ΩX) :
    galoisTransportHom τ hτ σ x = τ (σ (τ.symm x)) :=
  rfl

/-- Transport of Galois automorphisms is injective. -/
theorem galoisTransportHom_injective : Function.Injective (galoisTransportHom τ hτ) := by
  intro σ σ' h
  ext y
  have := congrArg (fun g : ΩX ≃ₐ[KX] ΩX ↦ τ.symm (g (τ y))) h
  simpa using this

/-- The `KX`-algebra embedding `KY → ΩX`, `b ↦ τ(b)`. -/
def galoisTransportAlgHom : KY →ₐ[KX] ΩX where
  toRingHom := τ.toRingHom.comp (algebraMap KY ΩY)
  commutes' a := hτ a

/-- The image `τ(KY)` of `KY` in `ΩX`, an intermediate field of `ΩX / KX`. -/
def galoisTransportField : IntermediateField KX ΩX :=
  (galoisTransportAlgHom τ hτ).fieldRange

/-- The range of `galoisTransportHom τ hτ` is the subgroup of `KX`-automorphisms of `ΩX` fixing
`τ(KY)`. -/
theorem range_galoisTransportHom :
    (galoisTransportHom τ hτ).range =
      (galoisTransportField τ hτ).fixingSubgroup := by
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    rintro ⟨_, ⟨b, rfl⟩⟩
    change τ (σ (τ.symm (τ (algebraMap KY ΩY b)))) = τ (algebraMap KY ΩY b)
    rw [RingEquiv.symm_apply_apply, AlgEquiv.commutes]
  · intro hg
    have hfix : ∀ b : KY, g (τ (algebraMap KY ΩY b)) = τ (algebraMap KY ΩY b) := fun b ↦
      hg ⟨_, ⟨b, rfl⟩⟩
    let σ : ΩY ≃ₐ[KY] ΩY :=
      { toRingEquiv := (τ.trans g.toRingEquiv).trans τ.symm
        commutes' := fun b ↦ by
          change τ.symm (g (τ (algebraMap KY ΩY b))) = algebraMap KY ΩY b
          rw [hfix, RingEquiv.symm_apply_apply] }
    refine ⟨σ, ?_⟩
    ext x
    change τ (τ.symm (g (τ (τ.symm x)))) = g x
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The index of the range of `galoisTransportHom τ hτ` is the degree `[KY : KX]`, when `ΩX / KX`
is Galois. -/
theorem index_range_galoisTransportHom [IsGalois KX ΩX] :
    (galoisTransportHom τ hτ).range.index = Module.finrank KX KY := by
  rw [range_galoisTransportHom, ← IntermediateField.finrank_eq_fixingSubgroup_index,
    galoisTransportField]
  exact (AlgEquiv.ofInjectiveField (galoisTransportAlgHom τ hτ)).toLinearEquiv.finrank_eq.symm

/-- For a finite extension `KY / KX` and `ΩX / KX` Galois, the range of
`galoisTransportHom τ hτ` has finite index. -/
instance finiteIndex_range_galoisTransportHom [IsGalois KX ΩX]
    [FiniteDimensional KX KY] : (galoisTransportHom τ hτ).range.FiniteIndex :=
  ⟨by rw [index_range_galoisTransportHom]; exact Module.finrank_pos.ne'⟩

end Langlands.Henniart.Laumon

