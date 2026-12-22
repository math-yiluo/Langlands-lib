import Langlands.Endoscopy.LocalDuality.SplittingProof

/-! # Descent of cochains with an inflated differential -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.KottwitzDescent

open CategoryTheory _root_.AlgebraicGeometry TwistedConjugacy StableOrbit
open GroupScheme GroupScheme.TorusPointsTensorGalois ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

section Descent

variable {Γ Δ B : Type u} [Group Γ] [Group Δ] [CommGroup B] [MulDistribMulAction Γ B]
  (p : Γ →* Δ) (A : Rep.{u} (ULift.{u} ℤ) Δ) (f : A → B)
  (hadd : ∀ x y, f (x + y) = f x * f y)
  (hact : ∀ (σ : Γ) x, f (A.ρ (p σ) x) = σ • f x)
  (hinj : Function.Injective f) (hp : Function.Surjective p)
  (hfixed : ∀ b : B, (∀ σ, p σ = 1 → σ • b = b) → ∃ a, f a = b)

include hadd hact hinj hp hfixed

/-- When the differential is inflated and normalized, killing the restriction
to the kernel by a coboundary allows the entire cochain to descend. -/
theorem descend (c : Γ → B) (a : Δ → Δ → A)
    (ha : ∀ g, a g 1 = 0) (ha' : ∀ g, a 1 g = 0)
    (hc : ∀ σ τ, c σ * σ • c τ = c (σ * τ) * f (a (p σ) (p τ)))
    (hres : ∃ b : B, ∀ σ, p σ = 1 → c σ = b⁻¹ * σ • b) :
    ∃ (z : Δ → A) (b : B),
      (∀ g h, A.ρ g (z h) - z (g * h) + z g = a g h) ∧
      ∀ σ, c σ = b⁻¹ * f (z (p σ)) * σ • b := by
  have h0 : f 0 = 1 := mul_left_cancel ((hadd 0 0).symm.trans (by rw [zero_add, mul_one]))
  obtain ⟨b,hb⟩ := hres
  let d (σ : Γ) := b * c σ * (σ • b)⁻¹
  have hd (σ : Γ) (hσ : p σ = 1) : d σ = 1 := by
    unfold d
    rw [hb σ hσ, mul_inv_cancel_left, mul_inv_cancel]
  have hm (σ τ : Γ) : d σ * σ • d τ = d (σ * τ) * f (a (p σ) (p τ)) := by
    unfold d
    rw [smul_mul', smul_mul', smul_inv', mul_smul]
    calc
      _ = b * (c σ * σ • c τ) * (σ • τ • b)⁻¹ := by group
      _ = _ := by rw [hc]; ac_rfl
  have hconst (σ τ : Γ) (h : p σ = p τ) : d σ = d τ := by
    have ht : p (τ⁻¹ * σ) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    simpa only [mul_inv_cancel_left, hd _ ht, ht, ha, h0, smul_one, mul_one]
      using (hm τ (τ⁻¹ * σ)).symm
  have hval (σ : Γ) : ∃ x, f x = d σ := by
    refine hfixed _ fun τ hτ => ?_
    have h := hm τ σ
    rwa [hd τ hτ, hτ, ha', h0, mul_one, one_mul,
      hconst (τ * σ) σ (by rw [map_mul, hτ, one_mul])] at h
  choose g hg using hval
  let z (δ : Δ) := g (Function.surjInv hp δ)
  have hz (σ : Γ) : f (z (p σ)) = d σ :=
    (hg _).trans (hconst _ _ (Function.surjInv_eq hp _))
  refine ⟨z,b,?_,fun σ => ?_⟩
  · rw [hp.forall]
    intro σ
    rw [hp.forall]
    intro τ
    rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, ← hinj.eq_iff, hadd, hadd, hact, ← map_mul,
      hz, hz, hz, mul_comm, hm, mul_comm]
  · rw [hz]
    unfold d
    group

/-- A trivialization of an inflated cochain comes from the quotient. -/
theorem principal (z : Δ → A) (b : B)
    (hb : ∀ σ, f (z (p σ)) = b⁻¹ * σ • b) :
    ∃ v : A, ∀ g, A.ρ g v - v = z g := by
  have h1 := hb 1
  rw [map_one, one_smul, inv_mul_cancel] at h1
  obtain ⟨v,rfl⟩ := hfixed b fun σ hσ => by
    have h := hb σ
    rw [hσ, h1, eq_inv_mul_iff_mul_eq, mul_one] at h
    exact h.symm
  refine ⟨v, ?_⟩
  rw [hp.forall]
  intro σ
  rw [sub_eq_iff_eq_add, ← hinj.eq_iff, hadd, hact, hb, mul_comm _ (f v),
    mul_inv_cancel_left]

end Descent

open GaloisPoint

variable (F E K : Type u) [Field F] [Field E] [Field K]
  [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  [IsGalois F E] [IsGalois E K]

/-- Restriction to the kernel is a coboundary by split Hilbert 90 over the middle field. -/
theorem restriction (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (hG : IsSplitTorus (GaloisPointComparison.baseChanged F E G))
    (c : Gal(K/F) → G.affinePoints (CommAlgCat.of F K))
    (hc : IsLocallyConstant c)
    (hm : ∀ σ τ : Gal(K/F), σ.restrictNormal E = 1 → c (σ * τ) = c σ * σ • c τ) :
    ∃ b : G.affinePoints (CommAlgCat.of F K),
      ∀ σ : Gal(K/F), σ.restrictNormal E = 1 → c σ = b⁻¹ * σ • b := by
  let S := GaloisPointComparison.baseChanged F E G
  have : IsAffine S.X.left := by
    change IsAffine (Limits.pullback G.X.hom (GaloisPointComparison.baseMap F E))
    infer_instance
  let e := GaloisPointComparison.coefficientBaseChangeEquiv F E K G
  have he (σ : Gal(K/E)) (x : S.affinePoints (CommAlgCat.of E K)) :
      e (conjugate E K S σ x) = (σ.restrictScalars F) • e x :=
    GaloisPointComparison.coefficientBaseChangeEquiv_conjugate F E K G σ x
  let d (σ : Gal(K/E)) := e.symm (c (σ.restrictScalars F))
  have hd (σ τ : Gal(K/E)) : d (σ * τ) = d σ * conjugate E K S σ (d τ) := by
    apply e.injective
    rw [map_mul, he]
    simp only [d, MulEquiv.apply_symm_apply]
    exact hm (σ.restrictScalars F) (τ.restrictScalars F) (restrictNormal_relativeAut F E K σ)
  have hlc : IsLocallyConstant d :=
    (hc.comp_continuous (BrauerComparison.krullRestrictScalars F E K).continuous).comp e.symm
  have h1 : d 1 = 1 := by
    apply mul_left_cancel (a := d 1)
    simpa only [one_mul, conjugate_one, mul_one] using (hd 1 1).symm
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff E K _).mp
    ((hlc.isOpen_fiber 1).mem_nhds h1)
  obtain ⟨a, ha⟩ := GroupScheme.TorusH1.split_coboundary_of_finite S hG d hd
    ⟨L, hL, fun _ hσ => hsub hσ⟩
  refine ⟨e a, fun σ hσ => ?_⟩
  let τ := towerRestrictionKernelEquiv F E K ⟨σ, hσ⟩
  have h := congrArg e (ha τ)
  rw [map_mul, map_inv, he, show d τ = e.symm (c σ) from rfl, MulEquiv.apply_symm_apply] at h
  exact h

end Langlands.Endoscopy.Rigid.KottwitzDescent
