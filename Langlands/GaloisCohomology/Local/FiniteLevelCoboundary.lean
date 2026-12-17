import Langlands.GaloisCohomology.Local.EllipticTensorH2
import Mathlib.FieldTheory.Galois.Profinite

/-! # Finite-level 2-cocycles in twisted `K^× ⊗ X` over a nonarchimedean local field -/

open CategoryTheory groupCohomology
open scoped MonoidalCategory TensorProduct Pointwise
open Langlands.Tate (IntegralScalar)
open Langlands.ClassFieldTheory.Local (unitsRepresentation unitInclusionLinear)

universe u

namespace Langlands.GaloisCohomology.Local

section Krull

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- A locally constant function on `Gal(K/F)`, for `K/F` Galois, is invariant under right
translation by the fixing subgroup of some finite Galois subextension. -/
theorem exists_finiteGalois_rightInvariant [IsGalois F K] {Y : Type*}
    {w : (K ≃ₐ[F] K) → Y} (hw : IsLocallyConstant w) :
    ∃ L : FiniteGaloisIntermediateField F K,
      ∀ σ, ∀ n ∈ L.toIntermediateField.fixingSubgroup, w (σ * n) = w σ := by
  have hloc : ∀ σ : K ≃ₐ[F] K, ∃ L : FiniteGaloisIntermediateField F K,
      (L.toIntermediateField.fixingSubgroup : Set (K ≃ₐ[F] K)) ⊆
        {n | (w ∘ (σ * ·)) n = w σ} := by
    intro σ
    rw [← InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois]
    have ho : IsOpen {n : K ≃ₐ[F] K | (w ∘ (σ * ·)) n = w σ} :=
      (hw.comp_continuous (continuous_const.mul continuous_id)).isOpen_fiber (w σ)
    exact ho.mem_nhds (by simp)
  choose L hL using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun σ : K ≃ₐ[F] K => σ • ((L σ).toIntermediateField.fixingSubgroup : Set (K ≃ₐ[F] K)))
    (fun σ => (L σ).toIntermediateField.fixingSubgroup_isOpen.leftCoset σ)
    (fun τ _ => Set.mem_iUnion.2 ⟨τ, ⟨1, one_mem _, mul_one τ⟩⟩)
  refine ⟨t.sup L, fun τ n hn => ?_⟩
  obtain ⟨σ, hσ, m, hm, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ τ))
  have hle : (L σ).toIntermediateField ≤ (t.sup L).toIntermediateField :=
    Finset.le_sup (f := L) hσ
  have hn' : n ∈ (L σ).toIntermediateField.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le hle hn
  have h1 : w (σ * (m * n)) = w σ := hL σ (mul_mem hm hn')
  have h2 : w (σ * m) = w σ := hL σ hm
  change w (σ * m * n) = w (σ * m)
  rw [mul_assoc, h1, h2]

/-- A function on `Gal(K/F)` invariant under right translation by the fixing subgroup of a
finite-dimensional subextension is locally constant. -/
theorem isLocallyConstant_of_rightInvariant {Y : Type*} (f : (K ≃ₐ[F] K) → Y)
    (E : IntermediateField F K) [FiniteDimensional F E]
    (hf : ∀ σ, ∀ n ∈ E.fixingSubgroup, f (σ * n) = f σ) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  refine ⟨σ • (E.fixingSubgroup : Set (K ≃ₐ[F] K)), E.fixingSubgroup_isOpen.leftCoset σ,
    ⟨1, one_mem _, mul_one σ⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact hf σ n hn

/-- Two automorphisms with the same restriction to a normal subextension `E` differ by an
element of the fixing subgroup of `E`. -/
theorem inv_mul_mem_fixingSubgroup {E : IntermediateField F K} [Normal F E]
    {σ σ' : K ≃ₐ[F] K}
    (h : AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E σ') :
    σ⁻¹ * σ' ∈ E.fixingSubgroup := by
  rw [← IntermediateField.restrictNormalHom_ker E, MonoidHom.mem_ker, map_mul, map_inv, h,
    inv_mul_cancel]

end Krull

section Inclusion

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  (X : Type u) [AddCommGroup X] [Module (ULift.{u} ℤ) X]

/-- The coefficient inclusion `E^× ⊗ X → K^× ⊗ X` for an intermediate field `E`. -/
noncomputable def tensorInclusion (E : IntermediateField F K) :
    TensorProduct (ULift.{u} ℤ) (unitsRepresentation F E).V X →ₗ[ULift.{u} ℤ]
      TensorProduct (ULift.{u} ℤ) (unitsRepresentation F K).V X :=
  LinearMap.rTensor X (unitInclusionLinear E K)

variable {F K X}

theorem tensorInclusion_tmul (E : IntermediateField F K) (x : (unitsRepresentation F E).V)
    (ν : X) :
    tensorInclusion F K X E (x ⊗ₜ ν) = unitInclusionLinear E K x ⊗ₜ ν :=
  rfl

theorem unitInclusionLinear_injective (E : IntermediateField F K) :
    Function.Injective (unitInclusionLinear E K) := by
  intro x y h
  have h' : ((Additive.toMul (unitInclusionLinear E K x) : Kˣ) : K) =
      ((Additive.toMul (unitInclusionLinear E K y) : Kˣ) : K) := by rw [h]
  apply Additive.toMul.injective
  apply Units.ext
  exact (algebraMap E K).injective h'

theorem tensorInclusion_injective [Module.Flat (ULift.{u} ℤ) X] (E : IntermediateField F K) :
    Function.Injective (tensorInclusion F K X E) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ (unitInclusionLinear_injective E)

theorem range_tensorInclusion_mono {E E' : IntermediateField F K} (hle : E ≤ E') :
    LinearMap.range (tensorInclusion F K X E) ≤ LinearMap.range (tensorInclusion F K X E') := by
  rintro _ ⟨v, rfl⟩
  induction v using TensorProduct.inductionOn with
  | tmul x ν =>
    refine ⟨(show (unitsRepresentation F E').V from Additive.ofMul
      (Units.map (IntermediateField.inclusion hle).toMonoidHom
        (Additive.toMul (show Additive (↥E)ˣ from x)))) ⊗ₜ ν, ?_⟩
    rw [tensorInclusion_tmul, tensorInclusion_tmul]
    congr 1
  | add v w hv hw =>
    rw [map_add]
    exact add_mem hv hw

variable [IsGalois F K]

theorem exists_mem_range_tensorInclusion
    (v : TensorProduct (ULift.{u} ℤ) (unitsRepresentation F K).V X) :
    ∃ L : FiniteGaloisIntermediateField F K,
      v ∈ LinearMap.range (tensorInclusion F K X L.toIntermediateField) := by
  induction v using TensorProduct.inductionOn with
  | tmul x ν =>
    let x₀ : Kˣ := Additive.toMul (show Additive Kˣ from x)
    let L := FiniteGaloisIntermediateField.adjoin F {(x₀ : K)}
    have hx : (x₀ : K) ∈ L.toIntermediateField :=
      FiniteGaloisIntermediateField.subset_adjoin F _ (Set.mem_singleton _)
    have hx' : ((x₀⁻¹ : Kˣ) : K) ∈ L.toIntermediateField := by
      rw [Units.val_inv_eq_inv_val]
      exact inv_mem hx
    let y : (L.toIntermediateField)ˣ :=
      ⟨⟨_, hx⟩, ⟨_, hx'⟩, Subtype.ext (Units.mul_inv _), Subtype.ext (Units.inv_mul _)⟩
    refine ⟨L, (show (unitsRepresentation F L.toIntermediateField).V from Additive.ofMul y) ⊗ₜ ν,
      ?_⟩
    rw [tensorInclusion_tmul]
    congr 1
  | add v w hv hw =>
    obtain ⟨L₁, h₁⟩ := hv
    obtain ⟨L₂, h₂⟩ := hw
    refine ⟨L₁ ⊔ L₂, add_mem ?_ ?_⟩
    · exact range_tensorInclusion_mono (le_sup_left (a := L₁) (b := L₂)) h₁
    · exact range_tensorInclusion_mono (le_sup_right (a := L₁) (b := L₂)) h₂

end Inclusion

section Equivariance

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The unit inclusion `E^× → K^×` intertwines the action of `σ` on `K^×` with the action of
its restriction to the normal subextension `E`. -/
theorem unitInclusionLinear_restrictNormal (E : IntermediateField F K) [Normal F E]
    (σ : K ≃ₐ[F] K) (x : (unitsRepresentation F E).V) :
    unitInclusionLinear E K ((unitsRepresentation F E).ρ (AlgEquiv.restrictNormalHom E σ) x) =
      (unitsRepresentation F K).ρ σ (unitInclusionLinear E K x) := by
  apply Additive.toMul.injective
  apply Units.ext
  exact AlgEquiv.restrictNormal_commutes σ E
    ((Additive.toMul (show Additive (↥E)ˣ from x) : (↥E)ˣ) : E)

variable {X : Type u} [AddCommGroup X] [Module (ULift.{u} ℤ) X]

/-- The coefficient inclusion `E^× ⊗ X → K^× ⊗ X` is equivariant, when the action of `σ` on
the source is that of its restriction to `E` tensored with an action on `X` that agrees with
the action on the target. -/
theorem tensorInclusion_equivariant (E : IntermediateField F K) [Normal F E]
    (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X)
    (ρD : Representation (ULift.{u} ℤ) (E ≃ₐ[F] E) X)
    (hρ : ∀ σ, ρD (AlgEquiv.restrictNormalHom E σ) = ψ σ) (σ : K ≃ₐ[F] K)
    (v : (unitsRepresentation F E ⊗ Rep.of ρD).V) :
    tensorInclusion F K X E ((unitsRepresentation F E ⊗ Rep.of ρD).ρ
        (AlgEquiv.restrictNormalHom E σ) v) =
      (unitsRepresentation F K ⊗ Rep.of ψ).ρ σ (tensorInclusion F K X E v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x ν =>
    change unitInclusionLinear E K ((unitsRepresentation F E).ρ
        (AlgEquiv.restrictNormalHom E σ) x) ⊗ₜ[ULift.{u} ℤ] ρD (AlgEquiv.restrictNormalHom E σ) ν =
      (unitsRepresentation F K).ρ σ (unitInclusionLinear E K x) ⊗ₜ[ULift.{u} ℤ] ψ σ ν
    rw [unitInclusionLinear_restrictNormal, hρ]
    rfl
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]

end Equivariance

section Main

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {X : Type u} [AddCommGroup X] [Module (ULift.{u} ℤ) X]

/-- A function on pairs that is right invariant under a normal subgroup in each variable only
depends on the restrictions to a normal subextension whose fixing subgroup lies in it. -/
theorem eq_of_restrictNormal_eq {Y : Type*} {N : Subgroup (K ≃ₐ[F] K)}
    {c : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → Y}
    (hfin : ∀ σ τ, ∀ n ∈ N, c (σ * n, τ) = c (σ, τ) ∧ c (σ, τ * n) = c (σ, τ))
    (E : IntermediateField F K) [Normal F E] (hE : E.fixingSubgroup ≤ N)
    {σ σ' τ τ' : K ≃ₐ[F] K}
    (hσ : AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E σ')
    (hτ : AlgEquiv.restrictNormalHom E τ = AlgEquiv.restrictNormalHom E τ') :
    c (σ, τ) = c (σ', τ') := by
  have h1 := hE (inv_mul_mem_fixingSubgroup F K hσ)
  have h2 := hE (inv_mul_mem_fixingSubgroup F K hτ)
  calc c (σ, τ) = c (σ, τ * (τ⁻¹ * τ')) := ((hfin σ τ _ h2).2).symm
    _ = c (σ * (σ⁻¹ * σ'), τ * (τ⁻¹ * τ')) := ((hfin σ _ _ h1).1).symm
    _ = c (σ', τ') := by rw [mul_inv_cancel_left, mul_inv_cancel_left]

/-- A representation trivial on the fixing subgroup of a normal subextension `E` takes the same
value on automorphisms with the same restriction to `E`. -/
theorem eq_of_restrictNormal_eq_of_trivial (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X)
    (E : IntermediateField F K) [Normal F E] (hψ : ∀ n ∈ E.fixingSubgroup, ψ n = 1)
    {σ σ' : K ≃ₐ[F] K}
    (h : AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E σ') : ψ σ = ψ σ' := by
  have hn := hψ _ (inv_mul_mem_fixingSubgroup F K h)
  calc ψ σ = ψ σ * ψ (σ⁻¹ * σ') := by rw [hn, mul_one]
    _ = ψ σ' := by rw [← map_mul, mul_inv_cancel_left]

/-- A set-theoretic section of the restriction map `Gal(K/F) → Gal(E/F)` to a normal
subextension `E`. -/
noncomputable def restrictSection (E : IntermediateField F K) [Normal F E] [Normal F K] :
    (E ≃ₐ[F] E) → (K ≃ₐ[F] K) :=
  Function.surjInv (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := K))

theorem restrictNormalHom_restrictSection (E : IntermediateField F K) [Normal F E] [Normal F K]
    (g : E ≃ₐ[F] E) : AlgEquiv.restrictNormalHom E (restrictSection E g) = g :=
  Function.surjInv_eq _ g

/-- The representation of `Gal(E/F)` induced by a representation of `Gal(K/F)` trivial on the
fixing subgroup of the normal subextension `E`. -/
noncomputable def descendRepresentation (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X)
    (E : IntermediateField F K) [Normal F E] [Normal F K]
    (hψ : ∀ n ∈ E.fixingSubgroup, ψ n = 1) :
    Representation (ULift.{u} ℤ) (E ≃ₐ[F] E) X where
  toFun g := ψ (restrictSection E g)
  map_one' := by
    rw [← map_one ψ]
    apply eq_of_restrictNormal_eq_of_trivial ψ E hψ
    rw [restrictNormalHom_restrictSection, map_one]
  map_mul' g h := by
    rw [← map_mul ψ]
    apply eq_of_restrictNormal_eq_of_trivial ψ E hψ
    rw [restrictNormalHom_restrictSection, map_mul, restrictNormalHom_restrictSection,
      restrictNormalHom_restrictSection]

theorem descendRepresentation_restrictNormal (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X)
    (E : IntermediateField F K) [Normal F E] [Normal F K]
    (hψ : ∀ n ∈ E.fixingSubgroup, ψ n = 1) (σ : K ≃ₐ[F] K) :
    descendRepresentation ψ E hψ (AlgEquiv.restrictNormalHom E σ) = ψ σ := by
  change ψ _ = ψ σ
  apply eq_of_restrictNormal_eq_of_trivial ψ E hψ
  rw [restrictNormalHom_restrictSection]

/-- Let `ψ` be a representation of `Gal(K/F)` on a free integral module `X` without nonzero
invariants, trivial on the fixing subgroup of a finite Galois subextension `L₀`. Every
inhomogeneous 2-cocycle of `Gal(K/F)` in `K^× ⊗ X` that is right invariant in both variables
under the fixing subgroup of `L₀` is the coboundary of a 1-cochain right invariant under the
fixing subgroup of some finite Galois subextension. -/
theorem exists_coboundary_of_finiteLevel [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K] [Module.Free (ULift.{u} ℤ) X]
    (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X)
    (L₀ : FiniteGaloisIntermediateField F K)
    (hψ : ∀ n ∈ L₀.toIntermediateField.fixingSubgroup, ψ n = 1)
    (hell : ∀ x : X, (∀ σ, ψ σ x = x) → x = 0)
    (c : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → (unitsRepresentation F K ⊗ Rep.of ψ).V)
    (hc : ∀ σ τ υ, c (σ * τ, υ) + c (σ, τ) =
      (unitsRepresentation F K ⊗ Rep.of ψ).ρ σ (c (τ, υ)) + c (σ, τ * υ))
    (hfin : ∀ σ τ, ∀ n ∈ L₀.toIntermediateField.fixingSubgroup,
      c (σ * n, τ) = c (σ, τ) ∧ c (σ, τ * n) = c (σ, τ)) :
    ∃ (L : FiniteGaloisIntermediateField F K)
      (f : (K ≃ₐ[F] K) → (unitsRepresentation F K ⊗ Rep.of ψ).V),
      (∀ σ, ∀ n ∈ L.toIntermediateField.fixingSubgroup, f (σ * n) = f σ) ∧
      ∀ σ τ, c (σ, τ) = (unitsRepresentation F K ⊗ Rep.of ψ).ρ σ (f τ) - f (σ * τ) + f σ := by
  classical
  set N₀ := L₀.toIntermediateField.fixingSubgroup
  -- the cocycle takes finitely many values, each in the image of a finite level
  have hrange₁ : ∃ L₁ : FiniteGaloisIntermediateField F K, ∀ σ τ,
      c (σ, τ) ∈ LinearMap.range (tensorInclusion F K X L₁.toIntermediateField) := by
    let _ : Fintype (L₀.toIntermediateField ≃ₐ[F] L₀.toIntermediateField) := Fintype.ofFinite _
    let s₀ := restrictSection L₀.toIntermediateField
    have hL := fun p : (L₀.toIntermediateField ≃ₐ[F] L₀.toIntermediateField) ×
        (L₀.toIntermediateField ≃ₐ[F] L₀.toIntermediateField) =>
      exists_mem_range_tensorInclusion (F := F) (K := K) (X := X) (c (s₀ p.1, s₀ p.2))
    choose Lp hLp using hL
    refine ⟨Finset.univ.sup Lp, fun σ τ => ?_⟩
    let p := (AlgEquiv.restrictNormalHom L₀.toIntermediateField σ,
      AlgEquiv.restrictNormalHom L₀.toIntermediateField τ)
    have heq : c (σ, τ) = c (s₀ p.1, s₀ p.2) :=
      eq_of_restrictNormal_eq hfin L₀.toIntermediateField le_rfl
        (restrictNormalHom_restrictSection _ _).symm (restrictNormalHom_restrictSection _ _).symm
    rw [heq]
    exact range_tensorInclusion_mono (Finset.le_sup (f := Lp) (Finset.mem_univ p)) (hLp p)
  obtain ⟨L₁, hL₁⟩ := hrange₁
  let L : FiniteGaloisIntermediateField F K := L₀ ⊔ L₁
  set E := L.toIntermediateField with hEdef
  have hE₀ : L₀.toIntermediateField ≤ E := le_sup_left (a := L₀) (b := L₁)
  have hE₁ : L₁.toIntermediateField ≤ E := le_sup_right (a := L₀) (b := L₁)
  have hEN : E.fixingSubgroup ≤ N₀ := IntermediateField.fixingSubgroup_le hE₀
  have hψE : ∀ n ∈ E.fixingSubgroup, ψ n = 1 := fun n hn => hψ n (hEN hn)
  let _ : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  let res := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) E
  let s := restrictSection E
  have hs : ∀ g, res (s g) = g := restrictNormalHom_restrictSection E
  let ρD := descendRepresentation ψ E hψE
  have hρD : ∀ σ, ρD (res σ) = ψ σ := descendRepresentation_restrictNormal ψ E hψE
  let D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E) := Rep.of ρD
  have : Module.Free IntegralScalar.{u} D := inferInstanceAs (Module.Free (ULift.{u} ℤ) X)
  have hD : ∀ x : D, (∀ g, D.ρ g x = x) → x = 0 := by
    intro x hx
    refine hell x fun σ => ?_
    rw [← hρD σ]
    exact hx (res σ)
  have hH2 := unitsTensor_h2_subsingleton F E K D hD
  set ME : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E) := unitsRepresentation F E ⊗ D with hME
  let ι := tensorInclusion F K X E
  have : Module.Flat (ULift.{u} ℤ) X := inferInstance
  have hι : Function.Injective ι := tensorInclusion_injective E
  have hequiv : ∀ σ (v : ME.V),
      ι (ME.ρ (res σ) v) = (unitsRepresentation F K ⊗ Rep.of ψ).ρ σ (ι v) :=
    tensorInclusion_equivariant E ψ ρD hρD
  have hrange : ∀ σ τ, ∃ y : ME.V, ι y = c (σ, τ) := fun σ τ =>
    range_tensorInclusion_mono hE₁ (hL₁ σ τ)
  choose c'₀ hc'₀ using hrange
  let c' : (E ≃ₐ[F] E) × (E ≃ₐ[F] E) → ME.V := fun p => c'₀ (s p.1) (s p.2)
  have hc' : ∀ g h, ι (c' (g, h)) = c (s g, s h) := fun g h => hc'₀ _ _
  have hinv : ∀ {σ σ' τ τ' : K ≃ₐ[F] K}, res σ = res σ' → res τ = res τ' →
      c (σ, τ) = c (σ', τ') := fun hσ hτ =>
    eq_of_restrictNormal_eq hfin E hEN hσ hτ
  have hcoc : c' ∈ cocycles₂ ME := by
    rw [mem_cocycles₂_iff]
    intro g h j
    apply hι
    have e1 : ι (c' (g * h, j)) = c (s g * s h, s j) := by
      rw [hc']
      exact hinv (by rw [hs, map_mul, hs, hs]) rfl
    have e2 : ι (c' (g, h * j)) = c (s g, s h * s j) := by
      rw [hc']
      exact hinv rfl (by rw [hs, map_mul, hs, hs])
    have e3 : ι (ME.ρ g (c' (h, j))) =
        (unitsRepresentation F K ⊗ Rep.of ψ).ρ (s g) (c (s h, s j)) := by
      conv_lhs => rw [← hs g]
      rw [hequiv, hc']
    rw [map_add, map_add, e1, e2, e3, hc' g h]
    exact hc (s g) (s h) (s j)
  have hzero : H2π ME ⟨c', hcoc⟩ = 0 := Subsingleton.elim _ _
  rw [H2π_eq_zero_iff] at hzero
  obtain ⟨f', hf'⟩ := hzero
  have hf'' : ∀ g h, ME.ρ g (f' h) - f' (g * h) + f' g = c' (g, h) := fun g h =>
    congrFun hf' (g, h)
  refine ⟨L, fun σ => ι (f' (res σ)), fun σ n hn => ?_, fun σ τ => ?_⟩
  · have hn' : res n = 1 := by
      rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker E]
      exact hn
    simp only [map_mul, hn', mul_one]
  · rw [hinv (σ' := s (res σ)) (τ' := s (res τ)) (hs _).symm (hs _).symm,
      ← hc' (res σ) (res τ), ← hf'', map_add, map_sub, hequiv]
    beta_reduce
    rw [map_mul]

end Main

end Langlands.GaloisCohomology.Local
