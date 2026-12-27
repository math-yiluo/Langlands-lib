import Langlands.Endoscopy.Rigid.Reductive.RealTwist
import Langlands.Endoscopy.LocalDuality.EllipticWeylTwistProof

/-! # Splitting tensor two-cocycles after a Weyl twist -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Reductive

open LocalDuality.NormalizerCocycleLift ArchimedeanGalois _root_.Topology
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open scoped TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {J M N : Type u} [Finite J] [AddCommGroup M] [AddCommGroup N]

/-- Vanishing of degree two cohomology in the tensor model for torus points. -/
def SplitsTensor (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) N) : Prop :=
  ∀ c : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → Additive Kˣ ⊗[ULift.{u} ℤ] N, IsLocallyConstant c →
    (∀ σ τ υ, c (σ * τ, υ) + c (σ, τ) = tensorAction ψ σ (c (τ, υ)) + c (σ, τ * υ)) →
    ∃ f : (K ≃ₐ[F] K) → Additive Kˣ ⊗[ULift.{u} ℤ] N, IsLocallyConstant f ∧
      ∀ σ τ, c (σ, τ) = tensorAction ψ σ (f τ) - f (σ * τ) + f σ

omit [IsSepClosure F K] in
private theorem tensorAction_one (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) N)
    (x : Additive Kˣ ⊗[ULift.{u} ℤ] N) : tensorAction ψ 1 x = x := by
  unfold tensorAction
  rw [map_one, map_one]
  exact DFunLike.congr_fun TensorProduct.map_id x

private theorem splitsTensor_nonarchimedean [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Module.Free (ULift.{u} ℤ) N]
    (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) N)
    (hopen : {n | ψ n = 1} ∈ 𝓝 (1 : K ≃ₐ[F] K))
    (hell : ∀ x, (∀ σ, ψ σ x = x) → x = 0) : SplitsTensor ψ := by
  intro c hc hcc
  rw [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at hopen
  obtain ⟨L, hL⟩ := hopen
  obtain ⟨E, hE⟩ := AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂ F K hc
  have hl := IntermediateField.fixingSubgroup_le
    (show L.toIntermediateField ≤ (L ⊔ E).toIntermediateField from
      le_sup_left (a := L) (b := E))
  have he := IntermediateField.fixingSubgroup_le
    (show E.toIntermediateField ≤ (L ⊔ E).toIntermediateField from
      le_sup_right (a := L) (b := E))
  obtain ⟨D, f, hD, hf⟩ := exists_coboundary_tensor ψ (L ⊔ E)
    (fun _ hn => hL (hl hn)) hell c hcc (fun σ τ n hn => hE σ τ n (he hn))
  exact ⟨f, GaloisCohomology.Local.isLocallyConstant_of_rightInvariant F K f D.toIntermediateField hD, hf⟩

/-- For the root datum of a simply connected semisimple group one can twist the
Galois action by the Weyl group so that every tensor two-cocycle splits. -/
theorem exists_twist_splits [Module.Free (ULift.{u} ℤ) N]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (P : RootDatum J M N) [P.IsReduced] (hspan : P.corootSpan ℤ = ⊤)
    (hroot : ∀ ν : N, (∀ i, P.toLinearMap (P.root i) ν = 0) → ν = 0)
    (ρ : (K ≃ₐ[F] K) →* P.Aut) (hρ : IsOpen (ρ.ker : Set (K ≃ₐ[F] K))) :
    ∃ w : (K ≃ₐ[F] K) → P.weylGroup, IsLocallyConstant w ∧
      ∃ hw : ∀ σ τ, (w (σ * τ)).val * ρ (σ * τ) = (w σ).val * ρ σ * ((w τ).val * ρ τ),
        SplitsTensor (twistRepresentation (fun σ => (w σ).val * ρ σ) hw) := by
  classical
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let := v
    let := t
    have : IsNonarchimedeanLocalField F := hF
    obtain ⟨w, hwc, hw, hell⟩ := LocalDuality.EllipticWeylTwistProof.ellipticWeylTwist
      F K J M N P inferInstance hroot ρ hρ
    refine ⟨w, hwc, hw, splitsTensor_nonarchimedean _ ?_ ?_⟩
    · have hw1 : (w 1).val = 1 := by
        have h := hw 1 1
        simp only [mul_one, map_one] at h
        exact mul_eq_left.1 h.symm
      have ho := (hwc.isOpen_fiber (w 1)).inter hρ
      have hm : (1 : K ≃ₐ[F] K) ∈ {n | w n = w 1} ∩ (ρ.ker : Set (K ≃ₐ[F] K)) :=
        ⟨rfl, one_mem _⟩
      apply Filter.mem_of_superset ((ho.preimage continuous_inv).mem_nhds
        (x := (1 : K ≃ₐ[F] K)) (by simpa only [Set.mem_preimage, inv_one] using hm))
      intro n hn
      have hw' : w n⁻¹ = w 1 := hn.1
      have hr' : ρ n⁻¹ = 1 := hn.2
      apply LinearMap.ext
      intro x
      rw [twistRepresentation_apply, hw', hw1, hr', mul_one]
      rfl
    · intro x hx
      refine hell x fun σ => ?_
      have h := hx σ⁻¹
      rwa [twistRepresentation_apply, inv_inv] at h
  | archimedean hF =>
    have := discreteTopology_of_archimedean (K := K) hF
    rcases hF with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · let s := conj (K := K) e
      have hs : s * s = 1 := conj_mul_self e
      obtain ⟨a, I, hI, B, p, ha, hp, hb⟩ := negative_twist P hspan (ρ s)
        (by rw [← map_mul, hs, map_one])
      let w (σ : K ≃ₐ[F] K) := if σ = 1 then (1 : P.weylGroup) else a
      have h1 : (w 1).val * ρ 1 = 1 := by simp [w]
      have hws : w s = a := ite_eq_right (conj_ne_one e)
      have hw : ∀ σ τ, (w (σ * τ)).val * ρ (σ * τ) = (w σ).val * ρ σ * ((w τ).val * ρ τ) := by
        intro σ τ
        rcases eq_one_or_eq_conj e σ with hσ | hσ
        · rw [hσ, one_mul, h1, one_mul]
        rcases eq_one_or_eq_conj e τ with hτ | hτ
        · rw [hτ, mul_one, h1, mul_one]
        rw [hσ, hτ, hs, h1, hws, ha]
      refine ⟨w, IsLocallyConstant.of_discrete _, hw, ?_⟩
      let ψ := twistRepresentation.{u} (fun σ => (w σ).val * ρ σ) hw
      have hr : ∀ i, ψ s (B i) = -B (p i) := by
        intro i
        unfold ψ
        rw [twistRepresentation_apply, inv_eq_of_mul_eq_one_right hs, hws, hb]
      intro c _ hc
      obtain ⟨f, hf⟩ := order_two_coboundary s hs (eq_one_or_eq_conj e)
        (fun σ => tensorAction ψ σ) (tensorAction_one ψ) (fun x y => map_add (tensorAction ψ s) x y)
        (real_norm e ψ B p hp hr) c hc
      exact ⟨f, IsLocallyConstant.of_discrete _, hf⟩
    · refine ⟨fun _ => 1, IsLocallyConstant.of_discrete _, by simp, ?_⟩
      intro c _ _
      refine ⟨fun _ => c (1, 1), IsLocallyConstant.of_discrete _, fun σ τ => ?_⟩
      rw [eq_one_of_complex e σ, eq_one_of_complex e τ, tensorAction_one, sub_self, zero_add]

end Langlands.Endoscopy.Rigid.Reductive
