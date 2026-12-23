import Langlands.LinearAlgebra.GeneralLinearGaloisFixedBasis
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Hilbert 90 for `SL_n`

Every `SL_n`-valued `1`-cocycle of the Galois group of a finite Galois extension is a coboundary,
and so is every locally constant `SL_n(K)`-valued `1`-cocycle of the Krull-topologized Galois group
of an arbitrary Galois extension `K/F`, with the Galois action on matrix entries
(Serre, *Galois Cohomology*, Chap. III, §1.1, Lemma 1, for `GL_n`; the case of `SL_n` follows
through the determinant). -/

noncomputable section

universe u

open Matrix

namespace Langlands.LinearAlgebra.SpecialLinearGalois

section Finite

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {n : Type} [Fintype n] [DecidableEq n]

/-- **Hilbert 90 for `SL_n`, finite form.** A `GL_n(L)`-valued cocycle of `Gal(L/K)` with
determinant-one values is the coboundary of a determinant-one matrix: there is `P ∈ SL_n(L)` with
`g_σ σ(P) = P` for every `σ`. -/
theorem exists_fixed_det_one [Nonempty n] (g : (L ≃ₐ[K] L) → GL n L)
    (hg : ∀ σ τ, g (σ * τ) = g σ * GeneralLinearGroup.map (σ : L →+* L) (g τ))
    (hdet : ∀ σ, (g σ : Matrix n n L).det = 1) :
    ∃ P : GL n L, (P : Matrix n n L).det = 1 ∧
      ∀ σ, g σ * GeneralLinearGroup.map (σ : L →+* L) P = P := by
  obtain ⟨P, hP⟩ := Langlands.LinearAlgebra.GaloisFixedBasis.exists_fixed (g := g) hg
  have hPdet : (P : Matrix n n L).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  have hfix : ∀ σ : L ≃ₐ[K] L, σ (P : Matrix n n L).det = (P : Matrix n n L).det := by
    intro σ
    have h := congrArg (fun Q : GL n L => (Q : Matrix n n L).det) (hP σ)
    simp only [Units.val_mul, Matrix.det_mul, hdet, one_mul] at h
    have e : σ (P : Matrix n n L).det = ((σ : L →+* L).mapMatrix (P : Matrix n n L)).det :=
      RingHom.map_det (σ : L →+* L) (P : Matrix n n L)
    rw [e]
    exact h
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K)
    (P : Matrix n n L).det).mpr hfix
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact hPdet ha.symm
  let i₀ : n := Classical.arbitrary n
  let v : n → K := Function.update 1 i₀ a⁻¹
  have hv : (Matrix.diagonal v).det = a⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀)]
    simp
  let D : GL n K := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal v)
    (by rw [hv]; exact inv_ne_zero ha0)
  let DL : GL n L := GeneralLinearGroup.map (algebraMap K L) D
  have hDL : ∀ σ : L ≃ₐ[K] L, GeneralLinearGroup.map (σ : L →+* L) DL = DL := by
    intro σ
    apply Units.ext
    ext i j
    exact σ.commutes _
  refine ⟨P * DL, ?_, fun σ => ?_⟩
  · rw [Units.val_mul, Matrix.det_mul, ← ha]
    change algebraMap K L a * ((algebraMap K L).mapMatrix (Matrix.diagonal v)).det = 1
    rw [← RingHom.map_det, hv, ← map_mul, mul_inv_cancel₀ ha0, map_one]
  · rw [map_mul, hDL, ← mul_assoc, hP σ]

end Finite

section Infinite

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {n : Type} [Fintype n] [DecidableEq n]

/-- A locally constant cocycle is trivial on an open normal subgroup `H`, is right `H`-invariant,
and has values fixed by `H`. -/
theorem exists_openNormalSubgroup_cocycle
    (c : (K ≃ₐ[F] K) → Matrix.SpecialLinearGroup n K) (hlc : IsLocallyConstant c)
    (hc : ∀ σ τ, (c (σ * τ) : Matrix n n K) = c σ * (c τ : Matrix n n K).map σ) :
    ∃ H : OpenNormalSubgroup (K ≃ₐ[F] K),
      (∀ σ, ∀ ν ∈ (H : Subgroup (K ≃ₐ[F] K)), c (σ * ν) = c σ) ∧
      ∀ σ, ∀ ν ∈ (H : Subgroup (K ≃ₐ[F] K)), (c σ : Matrix n n K).map ν = c σ := by
  have hmap1 : ∀ M : Matrix n n K, M.map (1 : K ≃ₐ[F] K) = M := fun M => by
    ext i j
    rfl
  have h1 : c 1 = 1 := by
    have h : c 1 * c 1 = c 1 := Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      have := hc 1 1
      rw [one_mul, hmap1] at this
      exact congrArg (fun M => M i j) this.symm
    exact mul_eq_left.mp h
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (hlc.isClopen_fiber 1) (show c 1 ∈ ({1} : Set _) from h1)
  have hH1 : ∀ ν ∈ (H : Subgroup (K ≃ₐ[F] K)), c ν = 1 := fun ν hν => hH hν
  have hright : ∀ σ, ∀ ν ∈ (H : Subgroup (K ≃ₐ[F] K)), c (σ * ν) = c σ := by
    intro σ ν hν
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [hc σ ν, hH1 ν hν]
    simp
  refine ⟨H, hright, fun σ ν hν => ?_⟩
  have hconj : σ⁻¹ * ν * σ ∈ (H : Subgroup (K ≃ₐ[F] K)) := by
    have := H.isNormal'.conj_mem ν hν σ⁻¹
    simpa using this
  have e1 : (c (ν * σ) : Matrix n n K) = (c σ : Matrix n n K).map ν := by
    rw [hc ν σ, hH1 ν hν]
    simp
  have e2 : c (ν * σ) = c σ := by
    have : ν * σ = σ * (σ⁻¹ * ν * σ) := by group
    rw [this, hright σ _ hconj]
  rw [← e1, e2]

/-- **Hilbert 90 for `SL_n`.** Every locally constant `SL_n(K)`-valued `1`-cocycle of the
Galois group of a Galois extension `K/F`, for the action on matrix entries, is a coboundary:
`c(σ) = a σ(a)⁻¹` for some `a ∈ SL_n(K)`. -/
theorem exists_coboundary [Nonempty n]
    (c : (K ≃ₐ[F] K) → Matrix.SpecialLinearGroup n K) (hlc : IsLocallyConstant c)
    (hc : ∀ σ τ, (c (σ * τ) : Matrix n n K) = c σ * (c τ : Matrix n n K).map σ) :
    ∃ a : Matrix.SpecialLinearGroup n K, ∀ σ,
      c σ = a * Matrix.SpecialLinearGroup.map (σ : K →+* K) a⁻¹ := by
  obtain ⟨H, hright, hfixv⟩ := exists_openNormalSubgroup_cocycle c hlc hc
  let L : IntermediateField F K := IntermediateField.fixedField (H : Subgroup (K ≃ₐ[F] K))
  have hL : L.fixingSubgroup = (H : Subgroup (K ≃ₐ[F] K)) :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨(H : Subgroup (K ≃ₐ[F] K)), (H : Subgroup (K ≃ₐ[F] K)).isClosed_of_isOpen H.isOpen⟩
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).mp (by
    rw [hL]
    exact H.isOpen)
  have : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp (by
    rw [hL]
    exact H.isNormal')
  have hmem : ∀ σ i j, (c σ : Matrix n n K) i j ∈ L := fun σ i j =>
    (IntermediateField.mem_fixedField_iff _ _).mpr fun ν hν =>
      congrArg (fun M => M i j) (hfixv σ ν hν)
  let r : (K ≃ₐ[F] K) →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  have hres : ∀ σ σ' : K ≃ₐ[F] K, r σ = r σ' → c σ = c σ' := by
    intro σ σ' h
    have hk : σ⁻¹ * σ' ∈ (H : Subgroup (K ≃ₐ[F] K)) := by
      rw [← hL, ← L.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, h,
        inv_mul_cancel]
    have := hright σ _ hk
    rw [mul_inv_cancel_left] at this
    exact this.symm
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective K
  let lift : (L ≃ₐ[F] L) → (K ≃ₐ[F] K) := Function.surjInv hr
  have hlift : ∀ ρ, r (lift ρ) = ρ := Function.surjInv_eq hr
  let ι : L →+* K := algebraMap L K
  let M : (L ≃ₐ[F] L) → Matrix n n L := fun ρ i j => ⟨(c (lift ρ) : Matrix n n K) i j, hmem _ i j⟩
  have hM : ∀ ρ, (M ρ).map ι = c (lift ρ) := fun ρ => by
    ext i j
    rfl
  have hinj : Function.Injective (fun N : Matrix n n L => N.map ι) := fun N N' h =>
    Matrix.ext fun i j => ι.injective (congrArg (fun P => P i j) h)
  have hMdet : ∀ ρ, (M ρ).det = 1 := fun ρ => ι.injective (by
    rw [RingHom.map_det, map_one]
    change ((M ρ).map ι).det = 1
    rw [hM]
    exact (c _).2)
  have hcomm : ∀ (σ : K ≃ₐ[F] K) (N : Matrix n n L),
      (N.map (r σ)).map ι = (N.map ι).map σ := by
    intro σ N
    ext i j
    exact AlgEquiv.restrictNormal_commutes σ L (N i j)
  let g : (L ≃ₐ[F] L) → GL n L := fun ρ =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero (M ρ) (by rw [hMdet]; exact one_ne_zero)
  have hg : ∀ ρ₁ ρ₂, g (ρ₁ * ρ₂) = g ρ₁ * GeneralLinearGroup.map (ρ₁ : L →+* L) (g ρ₂) := by
    intro ρ₁ ρ₂
    apply Units.ext
    apply hinj
    change (M (ρ₁ * ρ₂)).map ι = (M ρ₁ * (M ρ₂).map ρ₁).map ι
    have h3 : ((M ρ₂).map ρ₁).map ι = (c (lift ρ₂) : Matrix n n K).map (lift ρ₁) := by
      rw [← hM, ← hcomm, hlift]
    rw [Matrix.map_mul, h3, hM, hM, ← hc, hres (lift (ρ₁ * ρ₂)) (lift ρ₁ * lift ρ₂)
      (by rw [map_mul, hlift, hlift, hlift])]
  obtain ⟨P, hPdet, hP⟩ := exists_fixed_det_one g hg hMdet
  let A : Matrix n n K := (P : Matrix n n L).map ι
  have hAdet : A.det = 1 := by
    change (ι.mapMatrix (P : Matrix n n L)).det = 1
    rw [← RingHom.map_det, hPdet, map_one]
  let a : Matrix.SpecialLinearGroup n K := ⟨A, hAdet⟩
  refine ⟨a, fun σ => ?_⟩
  have key : (c (lift (r σ)) : Matrix n n K) * A.map σ = A := by
    have h := congrArg (fun Q : GL n L => (Q : Matrix n n L).map ι) (hP (r σ))
    change (M (r σ) * (P : Matrix n n L).map (r σ)).map ι = A at h
    rw [Matrix.map_mul, hM, hcomm] at h
    exact h
  have key' : c (lift (r σ)) * Matrix.SpecialLinearGroup.map (σ : K →+* K) a = a :=
    Matrix.SpecialLinearGroup.ext _ _ fun i j => congrArg (fun N => N i j) key
  rw [← hres σ (lift (r σ)) (hlift _).symm] at key'
  calc c σ = c σ * Matrix.SpecialLinearGroup.map (σ : K →+* K) a *
        (Matrix.SpecialLinearGroup.map (σ : K →+* K) a)⁻¹ := (mul_inv_cancel_right _ _).symm
    _ = a * Matrix.SpecialLinearGroup.map (σ : K →+* K) a⁻¹ := by rw [key', map_inv]

end Infinite

end Langlands.LinearAlgebra.SpecialLinearGalois
