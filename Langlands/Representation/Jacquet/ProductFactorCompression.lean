import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility
import Langlands.Representation.Exponents.NormalizedJacquetCompressionSpectrumProof
import Langlands.Representation.Jacquet.BlockCompressionProof
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Induction.BinaryProductTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Compression on the two factors of a representation of a product group -/

noncomputable section

namespace Langlands.Jacquet

universe uG uV uW uX

open TensorProduct

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

section Factors

variable (ρ : Representation ℂ (G × G) V) (hρ : IsSmooth ρ)

omit [IsTopologicalGroup G] in
include hρ in
/-- The first factor of a smooth representation of `G × G` is smooth. -/
theorem isSmooth_comp_inl : IsSmooth (ρ.comp (MonoidHom.inl G G)) :=
  isSmooth_comp _ (continuous_id.prodMk continuous_const) hρ

omit [IsTopologicalGroup G] in
include hρ in
/-- The second factor of a smooth representation of `G × G` is smooth. -/
theorem isSmooth_comp_inr : IsSmooth (ρ.comp (MonoidHom.inr G G)) :=
  isSmooth_comp _ (continuous_const.prodMk continuous_id) hρ

variable (H : OpenSubgroup G) (hH : IsCompact (H : Set G))

omit [IsTopologicalGroup G] in
include hH in
theorem isCompact_prod_self : IsCompact ((H.prod H : OpenSubgroup (G × G)) : Set (G × G)) :=
  hH.prod hH

omit [IsTopologicalGroup G] in
variable {ρ H} in
theorem mem_fixedVectors_inl_of_mem_prod {v : V}
    (hv : v ∈ fixedVectors ρ (H.prod H).toSubgroup) :
    v ∈ fixedVectors (ρ.comp (MonoidHom.inl G G)) H.toSubgroup := by
  intro k
  exact hv ⟨((k : G), 1), k.property, one_mem _⟩

omit [IsTopologicalGroup G] in
variable {ρ H} in
theorem mem_fixedVectors_inr_of_mem_prod {v : V}
    (hv : v ∈ fixedVectors ρ (H.prod H).toSubgroup) :
    v ∈ fixedVectors (ρ.comp (MonoidHom.inr G G)) H.toSubgroup := by
  intro k
  exact hv ⟨(1, (k : G)), one_mem _, k.property⟩

/-- On vectors fixed by the second copy of `H`, averaging over `H × H` is
averaging over the first copy of `H`. -/
theorem averageMap_prod_eq_inl (v : V) (hv : ∀ k : H, ρ (1, (k : G)) v = v) :
    Compact.averageMap ρ hρ (H.prod H) (isCompact_prod_self H hH) v =
      Compact.averageMap (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH v := by
  have ho : Compact.orbit (ρ.comp (H.prod H).toSubgroup.subtype) v =
      Compact.orbit ((ρ.comp (MonoidHom.inl G G)).comp H.toSubgroup.subtype) v := by
    ext x
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
      refine ⟨⟨a, hab.1⟩, ?_⟩
      change ρ (a, 1) v = ρ (a, b) v
      have hsplit : ((a, b) : G × G) = (a, 1) * (1, b) := by simp
      rw [hsplit, map_mul, Module.End.mul_apply, hv ⟨b, hab.2⟩]
    · rintro ⟨k, rfl⟩
      exact ⟨⟨((k : G), 1), k.property, one_mem _⟩, rfl⟩
  change Compact.orbitMean _ v = Compact.orbitMean _ v
  unfold Compact.orbitMean
  rw [ho]

/-- On vectors fixed by the first copy of `H`, averaging over `H × H` is
averaging over the second copy of `H`. -/
theorem averageMap_prod_eq_inr (v : V) (hv : ∀ k : H, ρ ((k : G), 1) v = v) :
    Compact.averageMap ρ hρ (H.prod H) (isCompact_prod_self H hH) v =
      Compact.averageMap (ρ.comp (MonoidHom.inr G G)) (isSmooth_comp_inr ρ hρ) H hH v := by
  have ho : Compact.orbit (ρ.comp (H.prod H).toSubgroup.subtype) v =
      Compact.orbit ((ρ.comp (MonoidHom.inr G G)).comp H.toSubgroup.subtype) v := by
    ext x
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
      refine ⟨⟨b, hab.2⟩, ?_⟩
      change ρ (1, b) v = ρ (a, b) v
      have hsplit : ((a, b) : G × G) = (1, b) * (a, 1) := by simp
      rw [hsplit, map_mul, Module.End.mul_apply, hv ⟨a, hab.1⟩]
    · rintro ⟨k, rfl⟩
      exact ⟨⟨(1, (k : G)), one_mem _, k.property⟩, rfl⟩
  change Compact.orbitMean _ v = Compact.orbitMean _ v
  unfold Compact.orbitMean
  rw [ho]

/-- Compression by `(b, 1)` on `H × H`-fixed vectors is compression by `b` for
the first factor. -/
theorem compressedAction_prod_inl_coe (b : G) (Y : fixedVectors ρ (H.prod H).toSubgroup) :
    (compressedAction ρ hρ (H.prod H) (isCompact_prod_self H hH) (b, 1) Y : V) =
      (compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH b
        ⟨Y, mem_fixedVectors_inl_of_mem_prod Y.property⟩ : V) := by
  rw [compressedAction_apply, compressedAction_apply]
  refine averageMap_prod_eq_inl ρ hρ H hH (ρ (b, 1) (Y : V)) ?_
  intro k
  have hfix : ρ (1, (k : G)) (Y : V) = Y := Y.property ⟨(1, (k : G)), one_mem _, k.property⟩
  rw [← Module.End.mul_apply, ← map_mul,
    show ((1, (k : G)) : G × G) * (b, 1) = (b, 1) * (1, (k : G)) by simp,
    map_mul, Module.End.mul_apply, hfix]

/-- Compression by `(1, b)` on `H × H`-fixed vectors is compression by `b` for
the second factor. -/
theorem compressedAction_prod_inr_coe (b : G) (Y : fixedVectors ρ (H.prod H).toSubgroup) :
    (compressedAction ρ hρ (H.prod H) (isCompact_prod_self H hH) (1, b) Y : V) =
      (compressedAction (ρ.comp (MonoidHom.inr G G)) (isSmooth_comp_inr ρ hρ) H hH b
        ⟨Y, mem_fixedVectors_inr_of_mem_prod Y.property⟩ : V) := by
  rw [compressedAction_apply, compressedAction_apply]
  refine averageMap_prod_eq_inr ρ hρ H hH (ρ (1, b) (Y : V)) ?_
  intro k
  have hfix : ρ ((k : G), 1) (Y : V) = Y := Y.property ⟨((k : G), 1), k.property, one_mem _⟩
  rw [← Module.End.mul_apply, ← map_mul,
    show (((k : G), 1) : G × G) * (1, b) = (1, b) * ((k : G), 1) by simp,
    map_mul, Module.End.mul_apply, hfix]

theorem compressedAction_prod_inl_pow_coe (b : G) (n : ℕ)
    (Y : fixedVectors ρ (H.prod H).toSubgroup) :
    ((compressedAction ρ hρ (H.prod H) (isCompact_prod_self H hH) (b, 1) ^ n) Y : V) =
      ((compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH b ^ n)
        ⟨Y, mem_fixedVectors_inl_of_mem_prod Y.property⟩ : V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, compressedAction_prod_inl_coe, pow_succ',
      Module.End.mul_apply]
    exact congrArg (fun y => (compressedAction (ρ.comp (MonoidHom.inl G G))
      (isSmooth_comp_inl ρ hρ) H hH b y : V)) (Subtype.ext ih)

theorem compressedAction_prod_inr_pow_coe (b : G) (n : ℕ)
    (Y : fixedVectors ρ (H.prod H).toSubgroup) :
    ((compressedAction ρ hρ (H.prod H) (isCompact_prod_self H hH) (1, b) ^ n) Y : V) =
      ((compressedAction (ρ.comp (MonoidHom.inr G G)) (isSmooth_comp_inr ρ hρ) H hH b ^ n)
        ⟨Y, mem_fixedVectors_inr_of_mem_prod Y.property⟩ : V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, compressedAction_prod_inr_coe, pow_succ',
      Module.End.mul_apply]
    exact congrArg (fun y => (compressedAction (ρ.comp (MonoidHom.inr G G))
      (isSmooth_comp_inr ρ hρ) H hH b y : V)) (Subtype.ext ih)

/-- A coefficient map turning the action of `x` into `g ↦ x.2⁻¹ * g * x.1`
converts the powers of compression in the second factor into evaluation at
inverse powers. -/
theorem coefficient_compressedAction_inr_pow {N M Nbar : Subgroup G} {b : G}
    (hb : IsIwahoriContraction H N M Nbar b) (c : V →ₗ[ℂ] G → ℂ)
    (hc : ∀ (x : G × G) (v : V) (g : G), c (ρ x v) g = c v (x.2⁻¹ * g * x.1))
    (n : ℕ) (Y : fixedVectors ρ (H.prod H).toSubgroup) :
    c ((compressedAction ρ hρ (H.prod H) (isCompact_prod_self H hH) (1, b) ^ n) Y) 1 =
      c Y (b ^ n)⁻¹ := by
  have hright : ∀ (g : G) (k : H), c Y (g * (k : G)⁻¹) = c Y g := by
    intro g k
    have hfix : ρ ((k : G)⁻¹, 1) (Y : V) = Y :=
      Y.property ⟨((k : G)⁻¹, 1), H.toSubgroup.inv_mem k.property, one_mem _⟩
    have h1 := hc ((k : G)⁻¹, 1) Y g
    rw [hfix] at h1
    simpa using h1.symm
  rw [compressedAction_prod_inr_pow_coe ρ hρ H hH,
    ← IsIwahoriContraction.compressedAction_pow (ρ := ρ.comp (MonoidHom.inr G G))
      (hρ := isSmooth_comp_inr ρ hρ) (hK := hH) (h := hb) (r := n), compressedAction_apply]
  refine map_averageMap_of_forall_eq (ρ.comp (MonoidHom.inr G G)) (isSmooth_comp_inr ρ hρ)
    H hH ((LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) 1).comp c) _ _ ?_
  intro k
  change c (ρ (1, (k : G)) (ρ (1, b ^ n) (Y : V))) 1 = c Y (b ^ n)⁻¹
  rw [hc, hc]
  simpa [mul_assoc] using hright (b ^ n)⁻¹ k

end Factors

section Eigen

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- An eigenvalue of compression survives through any family of intertwiners
that jointly separates vectors. -/
theorem hasEigenvalue_compressedAction_of_separating
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (hρ : IsSmooth ρ) (hσ : IsSmooth σ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G)
    {ι : Type uX} (f : ι → V →ₗ[ℂ] W) (hf : ∀ i h v, f i (ρ h v) = σ h (f i v))
    (hsep : ∀ v : V, v ≠ 0 → ∃ i, f i v ≠ 0)
    {μ : ℂ} (x : fixedVectors ρ K.toSubgroup) (hx : x ≠ 0)
    (heig : compressedAction ρ hρ K hK g x = μ • x) :
    (compressedAction σ hσ K hK g).HasEigenvalue μ := by
  obtain ⟨i, hi⟩ := hsep x (fun h => hx (Subtype.ext h))
  let F : ρ.IntertwiningMap σ := (f i).intertwiningMap_of_isIntertwiningMap ρ σ (hf i)
  have hnat := LinearMap.congr_fun (compressedAction_natural ρ σ hρ hσ K hK g F) x
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fixedVectorsMap F K.toSubgroup x)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · change (compressedAction σ hσ K hK g).comp (fixedVectorsMap F K.toSubgroup) x = _
    rw [← hnat, LinearMap.comp_apply, heig, map_smul]
  · intro h0
    exact hi (congrArg Subtype.val h0)

variable {V₁ : Type uV} {V₂ : Type uW} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- Contraction of the second tensor factor against a functional. -/
def firstSlice (φ : Module.Dual ℂ V₂) : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] V₁ :=
  (TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ φ

/-- Contraction of the first tensor factor against a functional. -/
def secondSlice (φ : Module.Dual ℂ V₁) : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] V₂ :=
  (TensorProduct.lid ℂ V₂).toLinearMap ∘ₗ LinearMap.rTensor V₂ φ

@[simp] theorem firstSlice_tmul (φ : Module.Dual ℂ V₂) (v : V₁) (w : V₂) :
    firstSlice φ (v ⊗ₜ w) = φ w • v := by
  simp [firstSlice]

@[simp] theorem secondSlice_tmul (φ : Module.Dual ℂ V₁) (v : V₁) (w : V₂) :
    secondSlice φ (v ⊗ₜ w) = φ v • w := by
  simp [secondSlice]

/-- The first slices separate the vectors of a tensor product over `ℂ`. -/
theorem exists_firstSlice_ne_zero (Y : V₁ ⊗[ℂ] V₂) (hY : Y ≠ 0) :
    ∃ φ : Module.Dual ℂ V₂, firstSlice φ Y ≠ 0 := by
  classical
  let 𝒞 := Module.Basis.ofVectorSpace ℂ V₂
  have hcoord : ∀ (Z : V₁ ⊗[ℂ] V₂) i, (TensorProduct.equivFinsuppOfBasisRight 𝒞 Z) i =
      firstSlice (𝒞.coord i) Z := by
    intro Z i
    induction Z using TensorProduct.inductionOn with
    | tmul v w =>
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, firstSlice_tmul]
      rfl
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  by_contra hall
  push Not at hall
  apply hY
  apply (TensorProduct.equivFinsuppOfBasisRight 𝒞).injective
  ext i
  rw [hcoord, hall, map_zero, Finsupp.zero_apply]

/-- The second slices separate the vectors of a tensor product over `ℂ`. -/
theorem exists_secondSlice_ne_zero (Y : V₁ ⊗[ℂ] V₂) (hY : Y ≠ 0) :
    ∃ φ : Module.Dual ℂ V₁, secondSlice φ Y ≠ 0 := by
  classical
  let ℬ := Module.Basis.ofVectorSpace ℂ V₁
  have hcoord : ∀ (Z : V₁ ⊗[ℂ] V₂) i, (TensorProduct.equivFinsuppOfBasisLeft ℬ Z) i =
      secondSlice (ℬ.coord i) Z := by
    intro Z i
    induction Z using TensorProduct.inductionOn with
    | tmul v w =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, secondSlice_tmul]
      rfl
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  by_contra hall
  push Not at hall
  apply hY
  apply (TensorProduct.equivFinsuppOfBasisLeft ℬ).injective
  ext i
  rw [hcoord, hall, map_zero, Finsupp.zero_apply]

end Eigen

section TensorEquiv

variable {V₁ : Type uW} {V₂ : Type uX} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (σ : Representation ℂ G V₁) (τ : Representation ℂ G V₂)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem firstSlice_external_inl (φ : Module.Dual ℂ V₂) (h : G) (Y : V₁ ⊗[ℂ] V₂) :
    firstSlice φ (Induction.BinaryTensor.external σ τ (h, 1) Y) = σ h (firstSlice φ Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul a b => simp [Induction.BinaryTensor.external_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem secondSlice_external_inr (φ : Module.Dual ℂ V₁) (h : G) (Y : V₁ ⊗[ℂ] V₂) :
    secondSlice φ (Induction.BinaryTensor.external σ τ (1, h) Y) = τ h (secondSlice φ Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul a b => simp [Induction.BinaryTensor.external_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (ρ : Representation ℂ (G × G) V) (hρ : IsSmooth ρ)
  (e : Representation.Equiv (Induction.BinaryTensor.external σ τ) ρ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem tensorEquiv_symm_apply (y : G × G) (v : V) :
    e.toLinearEquiv.symm (ρ y v) =
      Induction.BinaryTensor.external σ τ y (e.toLinearEquiv.symm v) := by
  have h := LinearMap.congr_fun (e.isIntertwining' y) (e.toLinearEquiv.symm v)
  simp only [LinearMap.comp_apply] at h
  apply e.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  have h2 : e.toLinearEquiv (e.toLinearEquiv.symm v) = v := e.toLinearEquiv.apply_symm_apply v
  change ρ y v = e.toLinearMap (Induction.BinaryTensor.external σ τ y (e.toLinearEquiv.symm v))
  rw [h]
  exact congrArg (ρ y) h2.symm

include e in
/-- An eigenvalue of first-factor compression on a representation isomorphic
to an external tensor product is an eigenvalue of compression on the first
tensor factor. -/
theorem hasEigenvalue_of_tensorEquiv_inl (hσ : IsSmooth σ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) {μ : ℂ}
    (x : fixedVectors (ρ.comp (MonoidHom.inl G G)) K.toSubgroup) (hx : x ≠ 0)
    (heig : compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) K hK g x =
      μ • x) :
    (compressedAction σ hσ K hK g).HasEigenvalue μ := by
  refine hasEigenvalue_compressedAction_of_separating (ρ.comp (MonoidHom.inl G G)) σ
    (isSmooth_comp_inl ρ hρ) hσ K hK g
    (fun φ : Module.Dual ℂ V₂ => firstSlice φ ∘ₗ e.toLinearEquiv.symm.toLinearMap)
    ?_ ?_ x hx heig
  · intro φ h v
    change firstSlice φ (e.toLinearEquiv.symm (ρ (h, 1) v)) =
      σ h (firstSlice φ (e.toLinearEquiv.symm v))
    rw [tensorEquiv_symm_apply σ τ ρ e, firstSlice_external_inl]
  · intro v hv
    exact exists_firstSlice_ne_zero _ (fun h0 => hv (e.toLinearEquiv.symm.injective
      (h0.trans (map_zero _).symm)))

include e in
/-- An eigenvalue of second-factor compression on a representation isomorphic
to an external tensor product is an eigenvalue of compression on the second
tensor factor. -/
theorem hasEigenvalue_of_tensorEquiv_inr (hτ : IsSmooth τ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) {μ : ℂ}
    (x : fixedVectors (ρ.comp (MonoidHom.inr G G)) K.toSubgroup) (hx : x ≠ 0)
    (heig : compressedAction (ρ.comp (MonoidHom.inr G G)) (isSmooth_comp_inr ρ hρ) K hK g x =
      μ • x) :
    (compressedAction τ hτ K hK g).HasEigenvalue μ := by
  refine hasEigenvalue_compressedAction_of_separating (ρ.comp (MonoidHom.inr G G)) τ
    (isSmooth_comp_inr ρ hρ) hτ K hK g
    (fun φ : Module.Dual ℂ V₁ => secondSlice φ ∘ₗ e.toLinearEquiv.symm.toLinearMap)
    ?_ ?_ x hx heig
  · intro φ h v
    change secondSlice φ (e.toLinearEquiv.symm (ρ (1, h) v)) =
      τ h (secondSlice φ (e.toLinearEquiv.symm v))
    rw [tensorEquiv_symm_apply σ τ ρ e, secondSlice_external_inr]
  · intro v hv
    exact exists_secondSlice_ne_zero _ (fun h0 => hv (e.toLinearEquiv.symm.injective
      (h0.trans (map_zero _).symm)))

end TensorEquiv

section Spectrum

/-- Bounded full-centre exponents of the normalized Jacquet module bound every
eigenvalue of compact compression by a contracting central point. -/
theorem norm_normalized_compression_eigenvalue_le
    {Γ : Type uG} [Group Γ] [TopologicalSpace Γ] [LocallyCompactSpace Γ]
    [NonarchimedeanGroup Γ] (N M Nbar : Subgroup Γ)
    (hN : IsClosed (N : Set Γ)) (hMN : M ≤ Subgroup.normalizer N)
    (hbasis : HasIwahoriContractionBasis N M Nbar)
    (A : SmoothRep.{0, uG, uV} ℂ Γ) (hA : A.IsAdmissible)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (z : Subgroup.center M)
    (h : IsIwahoriContraction K N M Nbar ((z : M) : Γ))
    (r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ χ : Subgroup.center M →* ℂˣ,
      IsCentralExponent
        ((Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A).representation χ →
      ‖(χ z : ℂ)‖ ≤ r)
    (μ : ℂ) (x : fixedVectors A.representation K.toSubgroup)
    (hx : x ≠ 0)
    (heigen : compressedAction A.representation hA.1 K hK ((z : M) : Γ) x = μ • x) :
    ‖(HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ‖ ≤ r := by
  by_cases hμ : μ = 0
  · simp [hμ, hr]
  let Q := (Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A
  have hQ : Q.IsAdmissible :=
    Aubert.General.isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction
      N M Nbar hN hMN hbasis A hA
  let σ : Representation ℂ M (Jacquet.Localization.Coinvariants A.representation N 1) :=
    Langlands.twist (HaarModulus.closedInverseHalfCharacter N hN M hMN)
      (Jacquet.Localization.action A.representation N 1 M hMN
        (Jacquet.Localization.isInvariant_one N M hMN))
  have hσ : IsAdmissible σ := hQ
  let y := Jacquet.Localization.mk A.representation N 1 (x : A)
  have hy : y ≠ 0 := by
    intro hy
    have hm := jacquet_mk_ne_zero_of_compression_eigenvector A.representation hA.1
      K hK N M Nbar hMN ((z : M) : Γ) h hμ x hx heigen
    apply hm
    have ht := congrArg (Jacquet.Localization.trivialEquiv A.representation N M hMN) hy
    simpa only [y, map_zero, Jacquet.Localization.trivialEquiv_mk] using ht
  have hmk : Jacquet.mk A.representation N (A.representation ((z : M) : Γ) (x : A)) =
      μ • Jacquet.mk A.representation N (x : A) := by
    rw [← Jacquet.action_mk A.representation N M hMN (z : M)]
    rw [← mk_compressedAction_of_iwahoriContraction A.representation hA.1 hK h hMN x]
    simp only [heigen, SetLike.val_smul, map_smul]
  have hloc :
      Jacquet.Localization.mk A.representation N 1
          (A.representation ((z : M) : Γ) (x : A)) = μ • y := by
    apply (Jacquet.Localization.trivialEquiv A.representation N M hMN).injective
    rw [map_smul]
    change Jacquet.mk A.representation N
        (A.representation ((z : M) : Γ) (x : A)) =
      μ • Jacquet.mk A.representation N (x : A)
    exact hmk
  have hyeigen : σ (z : M) y =
      ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) • y := by
    change (HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) •
      Jacquet.Localization.mk A.representation N 1
        (A.representation ((z : M) : Γ) (x : A)) = _
    rw [hloc, smul_smul]
  obtain ⟨χ, hχ, hχz⟩ := exists_centralExponent_of_generalized_eigenvector σ hσ
    z ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) 1
    hy (by
      rw [pow_one]
      change σ (z : M) y -
        ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) • y = 0
      exact sub_eq_zero.mpr hyeigen)
  simpa only [hχz] using hbound χ hχ

/-- The eigenvalue form of `norm_normalized_compression_eigenvalue_le`. -/
theorem norm_normalized_compression_hasEigenvalue_le
    {Γ : Type uG} [Group Γ] [TopologicalSpace Γ] [LocallyCompactSpace Γ]
    [NonarchimedeanGroup Γ] (N M Nbar : Subgroup Γ)
    (hN : IsClosed (N : Set Γ)) (hMN : M ≤ Subgroup.normalizer N)
    (hbasis : HasIwahoriContractionBasis N M Nbar)
    (A : SmoothRep.{0, uG, uV} ℂ Γ) (hA : A.IsAdmissible)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (z : Subgroup.center M)
    (h : IsIwahoriContraction K N M Nbar ((z : M) : Γ))
    (r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ χ : Subgroup.center M →* ℂˣ,
      IsCentralExponent
        ((Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A).representation χ →
      ‖(χ z : ℂ)‖ ≤ r)
    {μ : ℂ} (hμ : (compressedAction A.representation hA.1 K hK ((z : M) : Γ)).HasEigenvalue μ) :
    ‖(HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ‖ ≤ r := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  exact norm_normalized_compression_eigenvalue_le N M Nbar hN hMN hbasis A hA K hK z h r hr
    hbound μ x hx.2 hx.1

end Spectrum

section Finite

variable {V₁ : Type uW} {V₂ : Type uX} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (σ : Representation ℂ G V₁) (τ : Representation ℂ G V₂) (hσ : IsSmooth σ) (hτ : IsSmooth τ)
  (ρ : Representation ℂ (G × G) V) (hρ : IsSmooth ρ)
  (e : Representation.Equiv (Induction.BinaryTensor.external σ τ) ρ)
  (H : OpenSubgroup G) (hH : IsCompact (H : Set G))

omit [IsTopologicalGroup G] in
include hρ e in
theorem isSmooth_external_of_equiv : IsSmooth (Induction.BinaryTensor.external σ τ) := by
  intro Y
  obtain ⟨K, hK⟩ := hρ (e.toLinearEquiv Y)
  refine ⟨K, ?_⟩
  intro k
  change Induction.BinaryTensor.external σ τ (k : G × G) Y = Y
  have hk : ρ (k : G × G) (e.toLinearEquiv Y) = e.toLinearEquiv Y := hK k
  have h := tensorEquiv_symm_apply σ τ ρ e (k : G × G) (e.toLinearEquiv Y)
  rw [hk, LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- Averaging the first factor of an external tensor product averages the
first tensor factor. -/
theorem averageMap_external_inl (hext : IsSmooth (Induction.BinaryTensor.external σ τ)) :
    Compact.averageMap ((Induction.BinaryTensor.external σ τ).comp (MonoidHom.inl G G))
        (isSmooth_comp_inl _ hext) H hH =
      LinearMap.rTensor V₂ (Compact.averageMap σ hσ H hH) := by
  apply TensorProduct.ext'
  intro v w
  let F : σ.IntertwiningMap ((Induction.BinaryTensor.external σ τ).comp (MonoidHom.inl G G)) :=
    ((TensorProduct.mk ℂ V₁ V₂).flip w).intertwiningMap_of_isIntertwiningMap σ _ (by
      intro g u
      simp [Induction.BinaryTensor.external_tmul])
  have h := LinearMap.congr_fun
    (Compact.averageMap_commute σ _ hσ (isSmooth_comp_inl _ hext) H hH F) v
  change ((TensorProduct.mk ℂ V₁ V₂).flip w) (Compact.averageMap σ hσ H hH v) =
    Compact.averageMap _ (isSmooth_comp_inl _ hext) H hH
      (((TensorProduct.mk ℂ V₁ V₂).flip w) v) at h
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply] at h
  rw [LinearMap.rTensor_tmul]
  exact h.symm

/-- Averaging the second factor of an external tensor product averages the
second tensor factor. -/
theorem averageMap_external_inr (hext : IsSmooth (Induction.BinaryTensor.external σ τ)) :
    Compact.averageMap ((Induction.BinaryTensor.external σ τ).comp (MonoidHom.inr G G))
        (isSmooth_comp_inr _ hext) H hH =
      LinearMap.lTensor V₁ (Compact.averageMap τ hτ H hH) := by
  apply TensorProduct.ext'
  intro v w
  let F : τ.IntertwiningMap ((Induction.BinaryTensor.external σ τ).comp (MonoidHom.inr G G)) :=
    ((TensorProduct.mk ℂ V₁ V₂) v).intertwiningMap_of_isIntertwiningMap τ _ (by
      intro g u
      simp [Induction.BinaryTensor.external_tmul])
  have h := LinearMap.congr_fun
    (Compact.averageMap_commute τ _ hτ (isSmooth_comp_inr _ hext) H hH F) w
  change ((TensorProduct.mk ℂ V₁ V₂) v) (Compact.averageMap τ hτ H hH w) =
    Compact.averageMap _ (isSmooth_comp_inr _ hext) H hH
      (((TensorProduct.mk ℂ V₁ V₂) v) w) at h
  simp only [TensorProduct.mk_apply] at h
  rw [LinearMap.lTensor_tmul]
  exact h.symm

include hσ hτ hH in
/-- `H × H`-fixed vectors of an external tensor product lie in the tensor
product of the `H`-fixed vectors. -/
theorem fixedVectors_external_le_range (hext : IsSmooth (Induction.BinaryTensor.external σ τ)) :
    fixedVectors (Induction.BinaryTensor.external σ τ) (H.prod H).toSubgroup ≤
      LinearMap.range (TensorProduct.map (fixedVectors σ H.toSubgroup).subtype
        (fixedVectors τ H.toSubgroup).subtype) := by
  intro Y hY
  have h1 : LinearMap.rTensor V₂ (Compact.averageMap σ hσ H hH) Y = Y := by
    rw [← averageMap_external_inl σ τ hσ H hH hext]
    exact Compact.averageMap_id _ _ H hH Y (mem_fixedVectors_inl_of_mem_prod hY)
  have h2 : LinearMap.lTensor V₁ (Compact.averageMap τ hτ H hH) Y = Y := by
    rw [← averageMap_external_inr σ τ hτ H hH hext]
    exact Compact.averageMap_id _ _ H hH Y (mem_fixedVectors_inr_of_mem_prod hY)
  let a₁ : V₁ →ₗ[ℂ] fixedVectors σ H.toSubgroup :=
    (Compact.averageMap σ hσ H hH).codRestrict _ (Compact.averageMap_mem_fixedVectors σ hσ H hH)
  let a₂ : V₂ →ₗ[ℂ] fixedVectors τ H.toSubgroup :=
    (Compact.averageMap τ hτ H hH).codRestrict _ (Compact.averageMap_mem_fixedVectors τ hτ H hH)
  refine ⟨TensorProduct.map a₁ a₂ Y, ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  change TensorProduct.map (Compact.averageMap σ hσ H hH) (Compact.averageMap τ hτ H hH) Y = Y
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h2, h1]

/-- The vector-space map from `H × H`-fixed vectors of `ρ` to those of the
external tensor product. -/
def fixedVectorsTensorEquivMap :
    fixedVectors ρ (H.prod H).toSubgroup →ₗ[ℂ]
      fixedVectors (Induction.BinaryTensor.external σ τ) (H.prod H).toSubgroup :=
  (e.toLinearEquiv.symm.toLinearMap ∘ₗ (fixedVectors ρ (H.prod H).toSubgroup).subtype).codRestrict
    _ (by
      intro v k
      change Induction.BinaryTensor.external σ τ (k : G × G) (e.toLinearEquiv.symm v) =
        e.toLinearEquiv.symm v
      rw [← tensorEquiv_symm_apply σ τ ρ e]
      exact congrArg e.toLinearEquiv.symm (v.property k))

omit [IsTopologicalGroup G] in
theorem fixedVectorsTensorEquivMap_injective :
    Function.Injective (fixedVectorsTensorEquivMap σ τ ρ e H) := by
  intro a b hab
  apply Subtype.ext
  exact e.toLinearEquiv.symm.injective (congrArg Subtype.val hab)

include hσ hτ hρ hH e in
/-- With admissible factors, the `H × H`-fixed vectors of a representation
isomorphic to an external tensor product are finite-dimensional, of dimension
at most the product of the factor dimensions. -/
theorem finiteDimensional_fixedVectors_of_tensorEquiv
    [Module.Finite ℂ (fixedVectors σ H.toSubgroup)] [Module.Finite ℂ (fixedVectors τ H.toSubgroup)] :
    FiniteDimensional ℂ (fixedVectors ρ (H.prod H).toSubgroup) ∧
      Module.finrank ℂ (fixedVectors ρ (H.prod H).toSubgroup) ≤
        Module.finrank ℂ (fixedVectors σ H.toSubgroup) *
          Module.finrank ℂ (fixedVectors τ H.toSubgroup) := by
  have hext := isSmooth_external_of_equiv σ τ ρ hρ e
  have hle := fixedVectors_external_le_range σ τ hσ hτ H hH hext
  have hfin : FiniteDimensional ℂ
      (fixedVectors (Induction.BinaryTensor.external σ τ) (H.prod H).toSubgroup) :=
    Submodule.finiteDimensional_of_le hle
  have hinj := fixedVectorsTensorEquivMap_injective σ τ ρ e H
  refine ⟨Module.Finite.of_injective _ hinj, ?_⟩
  calc Module.finrank ℂ (fixedVectors ρ (H.prod H).toSubgroup)
      ≤ Module.finrank ℂ
          (fixedVectors (Induction.BinaryTensor.external σ τ) (H.prod H).toSubgroup) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ ≤ Module.finrank ℂ (LinearMap.range (TensorProduct.map
          (fixedVectors σ H.toSubgroup).subtype (fixedVectors τ H.toSubgroup).subtype)) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (fixedVectors σ H.toSubgroup ⊗[ℂ] fixedVectors τ H.toSubgroup) :=
        LinearMap.finrank_range_le _
    _ = _ := Module.finrank_tensorProduct

end Finite

section Restrict

variable {Γ : Type uG} [Group Γ] {Y : Type uW} [AddCommGroup Y] [Module ℂ Y]
  (ρ : Representation ℂ Γ V) (S : Subgroup Γ) (X : Representation ℂ S Y)
  (f : Representation.Equiv (ρ.comp S.subtype) X)

/-- Fixed vectors of a subgroup of `S` go to fixed vectors under an
equivalence of the restriction to `S`. -/
def fixedVectorsRestrictMap (T : Subgroup Γ) :
    fixedVectors ρ T →ₗ[ℂ] fixedVectors X (T.comap S.subtype) :=
  (f.toLinearEquiv.toLinearMap ∘ₗ (fixedVectors ρ T).subtype).codRestrict _ (by
    intro v k
    have h := LinearMap.congr_fun (f.isIntertwining' (k : S)) (v : V)
    simp only [LinearMap.comp_apply] at h
    change X (k : S) (f.toLinearMap (v : V)) = f.toLinearMap (v : V)
    rw [← h]
    exact congrArg f.toLinearMap (v.property ⟨((k : S) : Γ), k.property⟩))

theorem fixedVectorsRestrictMap_injective (T : Subgroup Γ) :
    Function.Injective (fixedVectorsRestrictMap ρ S X f T) := by
  intro a b hab
  apply Subtype.ext
  exact f.toLinearEquiv.injective (congrArg Subtype.val hab)

/-- The inverse direction of `fixedVectorsRestrictMap` for `T ≤ S`. -/
def fixedVectorsRestrictInvMap (T : Subgroup Γ) (hTS : T ≤ S) :
    fixedVectors X (T.comap S.subtype) →ₗ[ℂ] fixedVectors ρ T :=
  (f.toLinearEquiv.symm.toLinearMap ∘ₗ (fixedVectors X (T.comap S.subtype)).subtype).codRestrict
    _ (by
      intro y t
      let s : S := ⟨t, hTS t.property⟩
      have h := LinearMap.congr_fun (f.isIntertwining' s) (f.toLinearEquiv.symm y)
      simp only [LinearMap.comp_apply] at h
      have hy : X s (y : Y) = y := y.property ⟨s, t.property⟩
      change ρ (t : Γ) (f.toLinearEquiv.symm y) = f.toLinearEquiv.symm y
      apply f.toLinearEquiv.injective
      rw [LinearEquiv.apply_symm_apply]
      change f.toLinearMap ((ρ.comp S.subtype) s (f.toLinearEquiv.symm y)) = y
      rw [h]
      change X s (f.toLinearEquiv (f.toLinearEquiv.symm y)) = y
      rw [LinearEquiv.apply_symm_apply, hy])

theorem fixedVectorsRestrictInvMap_injective (T : Subgroup Γ) (hTS : T ≤ S) :
    Function.Injective (fixedVectorsRestrictInvMap ρ S X f T hTS) := by
  intro a b hab
  apply Subtype.ext
  exact f.toLinearEquiv.symm.injective (congrArg Subtype.val hab)

end Restrict

end Langlands.Jacquet
