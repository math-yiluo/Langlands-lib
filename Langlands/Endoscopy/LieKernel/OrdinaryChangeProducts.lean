import Langlands.Endoscopy.LieKernel.OrdinaryChangeNorm
import Langlands.Endoscopy.TransferFactor.ToralTransport

/-! # Transport and restriction of the product of orbit norm signs -/

noncomputable section
open Classical
namespace Langlands.Endoscopy.TransferFactor.ADataChange.NormSigns

universe u

variable {F K X Y : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [AddCommGroup Y]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {ρ' : Representation ℤ (K ≃ₐ[F] K) Y}
  {R S : Finset X} {R' : Finset Y} {b : X → Kˣ} {b' : Y → Kˣ}

private theorem norm_galois (σ : K ≃ₐ[F] K) {x : X} {v : Kˣ} (hn : IsRootNorm ρ x v) :
    IsRootNorm ρ (ρ σ x) (Units.map (σ : K →* K) v) := by
  obtain ⟨w, hw, τ, hτ, hv⟩ := hn
  refine ⟨Units.map (σ : K →* K) w, ?_, σ * τ * σ⁻¹, ?_, ?_⟩
  · intro γ hγ
    have he := hw (σ⁻¹ * γ * σ) (by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hγ,
        Representation.inv_self_apply])
    change γ (σ (w : K)) = σ (w : K)
    exact (σ.apply_symm_apply _).symm.trans (congrArg σ he)
  · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      Representation.inv_self_apply, hτ, map_neg]
  · change σ (v : K) = σ (w : K) * σ (τ (σ.symm (σ (w : K))))
    rw [σ.symm_apply_apply, hv, map_mul]

private theorem norm_galois_iff (σ : K ≃ₐ[F] K) (x : X) (v : Kˣ) :
    IsRootNorm ρ (ρ σ x) (Units.map (σ : K →* K) v) ↔ IsRootNorm ρ x v := by
  refine ⟨fun h => ?_, norm_galois σ⟩
  have h' := norm_galois σ⁻¹ h
  rw [Representation.inv_self_apply, show Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K)
    (Units.map (σ : K →* K) v) = v from Units.ext (σ.symm_apply_apply _)] at h'
  exact h'

local notation "symmRoots" ρ:arg R:arg =>
  Finset.filter (fun O => IsSymmetric ρ (Quotient.out O)) (orbits ρ R)

theorem coe_product (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) (b : X → Kˣ) :
    (product ρ R b : ℂ) = ∏ O ∈ symmRoots ρ R,
      if IsRootNorm ρ O.out (b O.out) then (1 : ℂ) else -1 := by
  change ((∏ O ∈ symmRoots ρ R, if IsRootNorm ρ O.out (b O.out) then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = _
  exact (map_prod (Units.coeHom ℂ) _ _).trans (Finset.prod_congr rfl fun O _ => by
    split <;> rfl)

private theorem mem_symm (h : ∀ σ, ∀ x ∈ R, ρ σ x ∈ R) (O : Quotient (orbitSetoid ρ)) :
    O ∈ symmRoots ρ R ↔ O.out ∈ R ∧ IsSymmetric ρ O.out := by
  rw [Finset.mem_filter]
  exact and_congr_left' ⟨out_mem_of_galois_stable h,
    fun hO => mem_orbits.mpr ⟨_, hO, O.out_eq⟩⟩

theorem product_sdiff (h : S ⊆ R) (hR : ∀ σ, ∀ x ∈ R, ρ σ x ∈ R)
    (hS : ∀ σ, ∀ x ∈ S, ρ σ x ∈ S) :
    product ρ (R \ S) b * product ρ S b = product ρ R b := by
  have hd (σ) (x) (hx : x ∈ R \ S) : ρ σ x ∈ R \ S := by
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hR σ x hx, fun h' => hn ?_⟩
    simpa only [Representation.inv_self_apply] using hS σ⁻¹ _ h'
  have hs : symmRoots ρ S ⊆ symmRoots ρ R := by
    intro O hO
    exact (mem_symm hR O).mpr (((mem_symm hS O).mp hO).imp_left (@h _))
  have he : symmRoots ρ (R \ S) = (symmRoots ρ R) \ (symmRoots ρ S) := by
    ext O
    rw [mem_symm hd, Finset.mem_sdiff, Finset.mem_sdiff, mem_symm hR, mem_symm hS]
    tauto
  let f := fun O : Quotient (orbitSetoid ρ) =>
    if IsRootNorm ρ O.out (b O.out) then (1 : ℂˣ) else -1
  change (∏ O ∈ symmRoots ρ (R \ S), f O) * _ = _
  rw [he]
  exact Finset.prod_sdiff hs

/-- Comparing products via the map on orbits requires changing the chosen
representative by a Galois element. Both the norm test and its argument move. -/
theorem product_congr (e : X ≃+ Y) (he : ∀ σ x, ρ' σ (e x) = e (ρ σ x))
    (h : ∀ x, e x ∈ R' ↔ x ∈ R)
    (hR : ∀ σ, ∀ x ∈ R, ρ σ x ∈ R)
    (hb : ∀ x ∈ R, b' (e x) = b x)
    (hg : ∀ σ, ∀ y ∈ R', b' (ρ' σ y) = Units.map (σ : K →* K) (b' y)) :
    product ρ R b = product ρ' R' b' := by
  let q : Quotient (orbitSetoid ρ) → Quotient (orbitSetoid ρ') :=
    Quotient.map e fun α β ⟨σ, h⟩ => ⟨σ, by rw [he, h]⟩
  have hq (O : Quotient (orbitSetoid ρ)) :
      ∃ σ, ρ' σ (e O.out) = (q O).out := by
    have hm : Quotient.mk (orbitSetoid ρ') (e O.out) = q O := by
      exact congrArg q O.out_eq
    exact Quotient.exact ((q O).out_eq.trans hm.symm)
  have heq : symmRoots ρ' R' = (symmRoots ρ R).image q := by
    ext O
    constructor
    · intro hO
      obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hO
      obtain ⟨y, hy, rfl⟩ := mem_orbits.mp hm
      obtain ⟨x, rfl⟩ := e.surjective y
      refine Finset.mem_image.mpr ⟨Quotient.mk (orbitSetoid ρ) x, Finset.mem_filter.mpr
        ⟨mem_orbits.mpr ⟨x, (h x).mp hy, rfl⟩, ?_⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ') (e x)
      rw [← hσ, isSymmetric_galois_iff, isSymmetric_congr e he] at hs
      obtain ⟨γ, hγ⟩ := exists_galois_eq_out (ρ := ρ) x
      rw [← hγ]
      exact hs.galois _
    · intro hO
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨hm, hs⟩ := (mem_symm hR B).mp hB
      obtain ⟨σ, hσ⟩ := hq B
      refine Finset.mem_filter.mpr ⟨mem_orbits.mpr ⟨e B.out, (h _).mpr hm, congrArg q B.out_eq⟩, ?_⟩
      rwa [← hσ, isSymmetric_galois_iff, isSymmetric_congr e he]
  have hqi : Function.Injective q := by
    intro A B
    induction A using Quotient.ind with | _ x =>
      induction B using Quotient.ind with | _ y =>
        intro hxy
        obtain ⟨σ, hσ⟩ := Quotient.exact (show Quotient.mk (orbitSetoid ρ') (e x) =
          Quotient.mk (orbitSetoid ρ') (e y) from hxy)
        exact Quotient.sound ⟨σ, e.injective (by rw [← he, hσ])⟩
  change (∏ O ∈ symmRoots ρ R, if IsRootNorm ρ O.out (b O.out) then (1 : ℂˣ) else -1) =
    ∏ O ∈ symmRoots ρ' R', if IsRootNorm ρ' O.out (b' O.out) then (1 : ℂˣ) else -1
  rw [heq, Finset.prod_image hqi.injOn]
  refine Finset.prod_congr rfl fun O hO => ?_
  have hm := ((mem_symm hR O).mp hO).1
  obtain ⟨σ, hσ⟩ := hq O
  rw [← hσ, hg σ _ ((h _).mpr hm), hb _ hm, norm_galois_iff, isRootNorm_congr e he]

end Langlands.Endoscopy.TransferFactor.ADataChange.NormSigns
