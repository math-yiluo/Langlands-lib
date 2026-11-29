import Langlands.Global.AdelicNormalizedLeviSliceL2

/-! # Finite bases of normalized Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  (p : P ⟶ G) (l : M ⟶ P)
  {K : Subgroup (AdelicGroupPoints F G)}

/-- As the compact translate varies, normalized Levi slices are a finite sum of fixed
slices of the same function, with continuous coefficients on the compact subgroup. -/
def NormalizedLeviSliceBasisStatement : Prop :=
  IsMaximalCompactSubgroup F G K →
  ∀ (ψ : AdelicGroupPoints F G → ℂ),
    IsAdelicSmoothFunction F G ψ →
    IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) ψ →
    ∃ (n : ℕ) (k₀ : Fin n → K) (c : K → Fin n → ℂ),
      (∀ i, Continuous fun k => c k i) ∧
      ∀ k m, normalizedLeviValue p l ψ m k.val =
        ∑ i, c k i * normalizedLeviValue p l ψ m (k₀ i).val

set_option maxHeartbeats 3400000 in
theorem normalizedLeviSliceBasis : NormalizedLeviSliceBasisStatement (K := K) p l := by
  intro hK ψ hs hfin
  let W := Submodule.span ℂ (Set.range fun k : K => fun g : AdelicGroupPoints F G => ψ (g * k.val))
  let : FiniteDimensional ℂ W := finiteDimensional_compactRightTranslateSpan_of_adelicSmooth hK hs hfin
  let L : (AdelicGroupPoints F G → ℂ) →ₗ[ℂ] (AdelicGroupPoints F M → ℂ) :=
    { toFun := fun f m => normalizedLeviValue p l f m 1
      map_add' := fun f g => by ext m; simp [normalizedLeviValue, mul_add]
      map_smul' := fun c f => by ext m; simp [normalizedLeviValue, mul_left_comm] }
  let v (k : K) (m : AdelicGroupPoints F M) := normalizedLeviValue p l ψ m k.val
  have hv (k : K) : v k = L (fun g => ψ (g * k.val)) := by
    funext m
    simp [L, v, normalizedLeviValue]
  let S := Submodule.span ℂ (Set.range v)
  have hS : S ≤ W.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, (hv k).symm⟩
  let : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hS
  obtain ⟨w, hw, hspan, hindep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose k₀ hk₀ using hw
  let T := Submodule.span ℂ (Set.range w)
  let E := LinearEquiv.ofEq T S hspan
  let b := (Module.Basis.span hindep).map E
  let vel (k : K) : S := ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩
  let c (k : K) (i : Fin (Module.finrank ℂ S)) := b.equivFun (vel k) i
  refine ⟨_, k₀, c, ?_, ?_⟩
  · have hc (m : AdelicGroupPoints F M) : Continuous (fun k : K => v k m) := by
      exact continuous_const.mul (hs.1.comp (continuous_const.mul continuous_subtype_val))
    have hvel : Continuous vel := (continuous_pi hc).subtype_mk _
    intro i
    exact (continuous_apply i).comp ((b.equivFun.toLinearMap.continuous_of_finiteDimensional).comp hvel)
  · intro k m
    have he (i : Fin (Module.finrank ℂ S)) : (b i : AdelicGroupPoints F M → ℂ) = v (k₀ i) := by
      change (E (Module.Basis.span hindep i) : AdelicGroupPoints F M → ℂ) = v (k₀ i)
      rw [LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply, hk₀]
    have h := congrArg (fun z : S => (z : AdelicGroupPoints F M → ℂ) m) (b.sum_equivFun (vel k))
    simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      he, c, vel, v] using h.symm

end Langlands.Global.AdelicGroupPoints
