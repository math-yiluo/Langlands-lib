import Langlands.Global.FiniteAdeleCoprime
import Langlands.Global.ShearDeterminant

/-! # Choosing finite-adelic parameters for an invertible shear -/
noncomputable section
set_option autoImplicit false
open IsDedekindDomain Filter Module
open scoped Classical RestrictedProduct

namespace Langlands.Global

variable {F ι : Type*} [Field F] [NumberField F]
local notation "A" => FiniteAdeles F
local notation "V" => FinitePlace F

namespace FiniteAdeles

/-- Patching a finite list of adeles place by place. -/
def patch (S : Finset ι) (i : V → ↥S) (x : ι → A) : A :=
  ⟨fun v => x (i v) v, by
    have H : ∀ᶠ v : V in cofinite, ∀ j ∈ S, x j v ∈ v.adicCompletionIntegers F :=
      (eventually_all_finset S).mpr fun j _ => (x j).cofinite_mem_adicCompletionIntegers
    exact H.mono fun v hv => hv _ (i v).property⟩

/-- A finite family generating the unit ideal admits an invertible patch. -/
theorem exists_unit_patch (S : Finset ι) (b x : ι → A)
    (h : ∑ j ∈ S, b j * x j = 1) : ∃ i : V → ↥S, IsUnit (patch S i x) := by
  have H (v : V) : ∃ j : ↥S, 1 ≤ Valued.v (b j v * x j v) := by
    let e : A →+* FiniteCompletion F v := RestrictedProduct.evalRingHom (FiniteCompletion F) v
    have hv := congrArg e h
    rw [map_sum,map_one] at hv
    by_contra! hn
    have hlt : Valued.v (∑ j ∈ S, e (b j * x j)) < 1 :=
      Valued.v.map_sum_lt one_ne_zero fun j hj => hn ⟨j,hj⟩
    rw [hv,map_one] at hlt
    exact lt_irrefl _ hlt
  choose i hi using H
  refine ⟨i,isUnit_of_local _ ?_ ?_⟩
  · intro v hz
    change x (i v) v = 0 at hz
    simpa [hz] using hi v
  · have hb : ∀ᶠ v : V in cofinite, ∀ j ∈ S, b j v ∈ v.adicCompletionIntegers F :=
      (eventually_all_finset S).mpr fun j _ => (b j).cofinite_mem_adicCompletionIntegers
    filter_upwards [hb] with v hv
    have h₁ := hv _ (i v).property
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h₁
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,map_inv₀]
    apply inv_le_one_of_one_le₀
    have h₂ := hi v
    rw [map_mul] at h₂
    exact h₂.trans (mul_le_of_le_one_left' h₁)

end FiniteAdeles

namespace WeilSiegel

/-- The rational-parameter Bézout identity yields a single invertible
shear over the finite adeles. -/
theorem exists_unit_finiteShear [Algebra ℚ (FiniteAdeles F)] {M : Type*} [AddCommGroup M]
    [Module A M] [Module.Free A M] [Module.Finite A M]
    (X Y Z T : End A M) (hT : IsUnit T) (hx : Commute T X) (hy : Commute T Y)
    (hz : Commute T Z) (h : IsCoprime X.det Y.det) :
    ∃ r s : A, IsUnit (linearShear X Y Z T r (-r ^ 2 * algebraMap ℚ A ((2 : ℚ)⁻¹)) s) := by
  obtain ⟨S,b,hb⟩ := exists_shearDet_combination X Y Z T hT hx hy hz h
  let r (p : ℚ × ℚ) := algebraMap ℚ A p.1
  let s (p : ℚ × ℚ) := algebraMap ℚ A p.2
  let x (p : ℚ × ℚ) := shearDet X Y Z T (r p) (s p)
  obtain ⟨i,hi⟩ := FiniteAdeles.exists_unit_patch S b x hb
  refine ⟨FiniteAdeles.patch S i r,FiniteAdeles.patch S i s,?_⟩
  rw [LinearMap.isUnit_iff_isUnit_det]
  refine Eq.mpr (congrArg IsUnit ?_) hi
  apply RestrictedProduct.ext
  intro v
  let e : A →+* FiniteCompletion F v := RestrictedProduct.evalRingHom (FiniteCompletion F) v
  exact shearDet_map_congr X Y Z T e (r := FiniteAdeles.patch S i r)
    (s := FiniteAdeles.patch S i s) (r' := r (i v)) (s' := s (i v)) rfl rfl

end WeilSiegel
end Langlands.Global
