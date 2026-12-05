import Langlands.Shimura.Coefficients.IrreducibleAlgebraicFinite
import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-!
# Finiteness of irreducible Harris coefficients

The universal-similitude orbit argument gives finite dimensionality over the
coefficient field from irreducibility over `ℂ`.
-/

open scoped TensorProduct

universe u v w a

namespace Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

variable {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
variable {σ : AlgebraInvolution K A}
variable {W : Type w} [AddCommGroup W] [Module K W]

/-- An algebraic representation of the similitude group of an involution of a
finite-dimensional algebra over a field `K` is finite-dimensional when its points over some
field `T ⊇ K` act irreducibly on `T ⊗_K W`. -/
private theorem finite_of_isIrreducible_points (ρ : σ.AlgebraicRepresentation W)
    (T : Type u) [Field T] [Algebra K T]
    (hρ : Representation.IsIrreducible
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act T))) :
    Module.Finite K W := by
  classical
  set π := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act T) with hπ
  have hπapply : ∀ (g : σ.Points T) (x : T ⊗[K] W), π g x = ρ.act T g x := fun _ _ => rfl
  let b : Module.Basis (ULift.{u} (Fin (Module.finrank K A))) K A :=
    (Module.finBasis K A).reindex Equiv.ulift.symm
  -- Some vector `w` has `1 ⊗ w ≠ 0`, since `T ⊗_K W` is nonzero.
  obtain ⟨w, hw⟩ : ∃ w : W, (1 : T) ⊗ₜ[K] w ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : ∀ x : T ⊗[K] W, x = 0 := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul t v =>
        rw [← mul_one t, ← smul_eq_mul, ← TensorProduct.smul_tmul', h v, smul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    apply (bot_ne_top : (⊥ : Subrepresentation π) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    change (⊥ : Submodule T (T ⊗[K] W)) = ⊤
    exact eq_top_iff.2 fun x _ => by rw [hzero x]; exact zero_mem _
  -- The universal similitude acts on `1 ⊗ w` through a finite-dimensional subspace `W₀`.
  obtain ⟨W₀, hW₀, hy⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    {ρ.act (σ.similitudeCoordinateRing b) (σ.universalSimilitude b)
      ((1 : σ.similitudeCoordinateRing b) ⊗ₜ[K] w)} (Set.finite_singleton _)
  obtain ⟨z, hz⟩ := hy (Set.mem_singleton _)
  have hz' : ρ.act (σ.similitudeCoordinateRing b) (σ.universalSimilitude b)
      ((1 : σ.similitudeCoordinateRing b) ⊗ₜ[K] w) = W₀.subtype.lTensor _ z := hz.symm
  -- Every point over `T` sends `1 ⊗ w` into `T ⊗_K W₀`.
  let N : Submodule T (T ⊗[K] W) := LinearMap.range (W₀.subtype.baseChange T)
  have horbit : ∀ g : σ.Points T, π g ((1 : T) ⊗ₜ[K] w) ∈ N := by
    intro g
    rw [hπapply, act_one_tmul b ρ g w]
    refine ⟨(σ.similitudeHom b g).toLinearMap.rTensor W₀ z, ?_⟩
    rw [LinearMap.baseChange_eq_lTensor, hz']
    change ((W₀.subtype.lTensor T).comp ((σ.similitudeHom b g).toLinearMap.rTensor W₀)) z =
      (((σ.similitudeHom b g).toLinearMap.rTensor W).comp (W₀.subtype.lTensor _)) z
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  -- The span of the orbit is a nonzero subrepresentation.
  let S : Submodule T (T ⊗[K] W) :=
    Submodule.span T (Set.range fun g : σ.Points T => π g ((1 : T) ⊗ₜ[K] w))
  have hS : ∀ (g : σ.Points T) ⦃x : T ⊗[K] W⦄, x ∈ S → π g x ∈ S := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨g * g', ?_⟩
      show π (g * g') _ = π g (π g' _)
      rw [π.map_mul, Module.End.mul_apply]
    | zero => rw [map_zero]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [map_add]; exact add_mem hx hx'
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  let P : Subrepresentation π := ⟨S, hS⟩
  have hwS : (1 : T) ⊗ₜ[K] w ∈ S := by
    apply Submodule.subset_span
    refine ⟨1, ?_⟩
    show π 1 _ = _
    rw [π.map_one, Module.End.one_apply]
  have hP : P = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top P with h | h
    · exfalso
      apply hw
      have hmem : (1 : T) ⊗ₜ[K] w ∈ P.toSubmodule := hwS
      rw [h] at hmem
      exact (Submodule.mem_bot T).1 hmem
    · exact h
  have hSN : S ≤ N := Submodule.span_le.2 (Set.range_subset_iff.2 horbit)
  have hN : N = ⊤ := by
    apply eq_top_iff.2
    have hStop : S = ⊤ := congrArg Subrepresentation.toSubmodule hP
    rw [← hStop]
    exact hSN
  -- Faithful flatness of `T` over `K` gives `W₀ = W`.
  have hsurj : Function.Surjective (W₀.subtype.lTensor T) := by
    intro x
    have hx : x ∈ N := hN ▸ Submodule.mem_top
    obtain ⟨x', hx'⟩ := hx
    exact ⟨x', by rw [← hx', LinearMap.baseChange_eq_lTensor]⟩
  have hsub : Function.Surjective W₀.subtype :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective K T W₀.subtype).1 hsurj
  exact Module.Finite.of_surjective W₀.subtype hsub

end Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

namespace Langlands.Shimura.KottwitzReal

open Algebra AlgebraInvolution NumberField

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The irreducibility test over `ℂ` forces the coefficient module to be finite over `L`. -/
def HarrisIrreducibleCoefficientFiniteStatement : Prop :=
  IsIrreducibleCoefficient D ρ → Module.Finite L W

/-- Finite dimensionality of the Harris coefficients follows from the universal orbit of a vector. -/
theorem harrisIrreducibleCoefficientFinite : HarrisIrreducibleCoefficientFiniteStatement D ρ := by
  intro hρ
  let : Module.Finite ℚ A := D.finite_rat
  exact AlgebraicRepresentation.finite_of_isIrreducible_points ρ ℂ hρ

end Langlands.Shimura.KottwitzReal
