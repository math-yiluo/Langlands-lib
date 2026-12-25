import Langlands.Stabilization.Descent.DescentCentralImage

/-! # Equivalence of central cocycles by the quotient criterion -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

private theorem central_ratio {Γ Z I : Type*} [Group Γ] [CommGroup Z] [Group I]
    [MulDistribMulAction Γ Z] [MulDistribMulAction Γ I]
    (j : Z →* I) (hj : ∀ (σ : Γ) (z : Z), j (σ • z) = σ • j z)
    (hc : ∀ z, j z ∈ Subgroup.center I) (x y : H1 Γ Z) :
    mapH1 j hj x = mapH1 j hj y ↔ mapH1 j hj (y * x⁻¹) = neutral Γ I := by
  induction x using Quotient.inductionOn with | _ a =>
  induction y using Quotient.inductionOn with | _ b =>
  change Quotient.mk _ (mapCocycle j hj a) = Quotient.mk _ (mapCocycle j hj b) ↔
    Quotient.mk _ (mapCocycle j hj (mulCocycle b (invCocycle a))) = _
  have hm (σ : Γ) (g : I) :
      j (b.val σ) = g⁻¹ * j (a.val σ) * σ • g ↔
      j (b.val σ * (a.val σ)⁻¹) = g⁻¹ * (1 : I) * σ • g := by
    rw [map_mul, map_inv, mul_one, mul_inv_eq_iff_eq_mul, mul_assoc,
      ← Subgroup.mem_center_iff.mp (hc (a.val σ)) (σ • g), mul_assoc]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Eq.symm (Quotient.sound ⟨g, fun σ => (hm σ g).mp (hg σ)⟩)
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    exact Quotient.sound ⟨g, fun σ => (hm σ g).mpr (hg σ)⟩

theorem descentCentralImage : DescentCentralImageStatement := by
  intro Γ Z I _ _ _ _ _ _ j hj hc c
  have he (x y : LocallyConstantH1 Γ Z) :
      c x = c y ↔ (c (y * x⁻¹)).val = neutral Γ I := by
    rw [Subtype.ext_iff]
    exact central_ratio j hj hc x.val y.val
  refine ⟨he, ?_⟩
  have h1 : (c 1).val = neutral Γ I := by
    simpa using (he 1 1).mp rfl
  let N := Subgroup.ofDiv {z | (c z).val = neutral Γ I} ⟨1, h1⟩
    (fun x hx y hy => (he y x).mp (Subtype.ext (Eq.trans hy (Eq.symm hx))))
  have hn (x y : LocallyConstantH1 Γ Z) : x⁻¹ * y ∈ N ↔ c x = c y := by
    rw [mul_comm]
    exact (he x y).symm
  let f : (LocallyConstantH1 Γ Z ⧸ N) → LocallyConstantH1 Γ I :=
    Quotient.lift c (fun x y h => (hn x y).mp (QuotientGroup.leftRel_apply.mp h))
  have hinj : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with | _ a =>
    induction y using QuotientGroup.induction_on with | _ b =>
    exact fun h => QuotientGroup.eq.mpr ((hn a b).mpr h)
  refine ⟨N, fun _ => Iff.rfl, ⟨f, hinj⟩, fun _ => rfl, ?_⟩
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with | _ a => exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨↑a, rfl⟩

end Langlands.Stabilization.Descent
