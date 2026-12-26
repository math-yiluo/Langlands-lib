import Langlands.Endoscopy.Weighted.DiagramWeylRealization
import Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof
import Langlands.Endoscopy.Weighted.FacetInitialExpansionProof
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Reductive.RankOneWeylCriterionProof
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.SteinbergFactorGaloisTransport
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.GoodCharacteristicProof
import Mathlib.GroupTheory.CosetCover
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.KrullTopology

/-! # Realizing a Weyl cocycle by a torus transporter: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.DiagramWeylRealizationProof

open GroupScheme

set_option backward.isDefEq.respectTransparency false

/-! ### Linear algebra over infinite fields and field embeddings -/

/-- Finitely many nonzero linear maps on a vector space over an infinite field have a common
nonvanishing point. -/
theorem exists_forall_ne_zero {k E M J : Type*} [Field k] [Infinite k] [AddCommGroup E]
    [Module k E] [AddCommGroup M] [Module k M] [Finite J] (L : J → E →ₗ[k] M)
    (hL : ∀ i, L i ≠ 0) : ∃ a, ∀ i, L i a ≠ 0 := by
  classical
  let := Fintype.ofFinite J
  let s : Finset (Submodule k E) := Finset.univ.image fun i => LinearMap.ker (L i)
  have hs : ⊤ ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact hL i (LinearMap.ker_eq_top.mp hi)
  have hne := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨a, ha⟩ : ∃ a, a ∉ ⋃ p ∈ s, (p : Set E) := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_of_forall h)
  refine ⟨a, fun i hi => ha ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i),
    LinearMap.mem_ker.mpr hi⟩

/-- Every embedding of an intermediate field of a normal extension extends to an
automorphism. -/
theorem exists_algEquiv_extend {F K : Type*} [Field F] [Field K] [Algebra F K] [Normal F K]
    (E : IntermediateField F K) (φ : E →ₐ[F] K) : ∃ σ : K ≃ₐ[F] K, ∀ e : E, σ e = φ e := by
  let ψ := φ.liftNormal K
  refine ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), fun e => ?_⟩
  exact φ.liftNormal_commutes K e

/-- Conjugation by an element whose conjugation preserves a subgroup detects membership. -/
theorem conj_mem_iff {M : Type*} [Group M] {T : Subgroup M} {n : M}
    (hn : T.map (MulAut.conj n).toMonoidHom = T) (t : M) : n * t * n⁻¹ ∈ T ↔ t ∈ T := by
  constructor
  · intro h
    rw [← hn] at h
    obtain ⟨s, hs, hst⟩ := Subgroup.mem_map.mp h
    have hst' : n * s * n⁻¹ = n * t * n⁻¹ := hst
    rw [mul_left_inj, mul_right_inj] at hst'
    exact hst' ▸ hs
  · intro h
    rw [← hn]
    exact Subgroup.mem_map.mpr ⟨t, h, rfl⟩

/-! ### Affine points and Lie algebras -/

section Points

variable {S : Scheme} {T : CommGroupScheme S} {G : GroupScheme S}

/-- A commutative group closed in an affine group is affine. -/
theorem isAffineHom_of_isClosedSubgroup [IsAffineHom G.X.hom] (i : T.toGrp ⟶ G)
    (hi : IsClosedSubgroup i) : IsAffineHom T.X.hom := by
  have : IsClosedImmersion i.hom.hom.left := hi
  rw [← Over.w i.hom.hom]
  infer_instance

/-- A commutative group closed in a group locally of finite type is locally of finite type. -/
theorem locallyOfFiniteType_of_isClosedSubgroup [LocallyOfFiniteType G.X.hom]
    (i : T.toGrp ⟶ G) (hi : IsClosedSubgroup i) : LocallyOfFiniteType T.X.hom := by
  have : IsClosedImmersion i.hom.hom.left := hi
  rw [← Over.w i.hom.hom]
  infer_instance

end Points

section Normalizer

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {R : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom R.X.hom]

/-- Rational points of the base change are points with coefficients in `K`. -/
abbrev pointsEquiv (M : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) ≃*
      M.affinePoints (CommAlgCat.of F K) :=
  GaloisPointComparison.baseChangeCoeffEquiv F K M

theorem pointsEquiv_comp {M N : GroupScheme (Spec (CommRingCat.of F))} (f : M ⟶ N)
    (z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj M)) :
    pointsEquiv N (z ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map f).hom.hom) =
      pointsEquiv M z ≫ f.hom.hom :=
  GaloisPointComparison.baseChangeCoeffEquiv_map F K f z

/-- The constant point attached to a rational point of the base change. -/
theorem constantPoint_eq (M : GroupScheme (Spec (CommRingCat.of F)))
    (z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj M)) :
    Lie.affineBaseChangeEquiv F K M (DualNumber K)
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj M).constantPoint z
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K (DualNumber K))))) =
      Lie.constant M (pointsEquiv M z) := by
  have h : ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).constantPoint z
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K (DualNumber K)))) =
      CartesianMonoidalCategory.toUnit
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K (DualNumber K)))) ≫ z := by
    unfold GroupScheme.constantPoint
    congr 1
  rw [h, Lie.affineBaseChangeEquiv_constantPoint, Lie.constant]
  congr 2

variable [IsAlgClosed K]

/-- A geometric point normalizing the points of a maximal torus preserves the Lie algebra of
the torus. -/
theorem adjoint_mem_range_of_normalizes (hG : IsConnectedReductive G) (r : R.toGrp ⟶ G)
    (hr : IsMaximalTorus r)
    (hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj R).toGrp)
    (n : G.affinePoints (CommAlgCat.of F K))
    (hn : (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range.map
      (MulAut.conj n).toMonoidHom = (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range)
    (x : Additive (lieKernel R.toGrp K)) :
    adjoint G K n (Lie.targetMapLinear r K x) ∈ LinearMap.range (Lie.targetMapLinear r K) := by
  classical
  let GK := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
  let RK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj R
  let rK : RK.toGrp ⟶ GK := (GroupScheme.baseChange (algebraBaseMap F K)).map r
  have : Smooth G.X.hom := hG.smooth
  have hGK : IsConnectedReductive GK := connectedReductiveFieldExtensionStatement F K G hG
  have hrK : IsMaximalTorus rK := (maximalTorusBaseChange F K G R r hr.1 hr.2.1).mp hr
  have : IsAffineHom GK.X.hom := hGK.isAffineHom
  have : Mono r.hom.hom := hr.2.1.mono_overHom
  let T := (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range
  have key : ∀ z : rationalPoints RK.toGrp,
      pointsEquiv G (z ≫ rK.hom.hom) = affinePointsTarget R.toGrp r _ (pointsEquiv R.toGrp z) :=
    fun z => pointsEquiv_comp r z
  have hmem : ∀ y : rationalPoints GK,
      y ∈ (SubgroupFunctor.range rK).carrier (Over.mk (𝟙 _)) ↔ pointsEquiv G y ∈ T := by
    intro y
    rw [SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      rw [key]
      exact ⟨_, rfl⟩
    · rintro ⟨s, hs⟩
      refine ⟨(pointsEquiv R.toGrp).symm s, (pointsEquiv G).injective ?_⟩
      rw [key, MulEquiv.apply_symm_apply, hs]
  let n' := (pointsEquiv G).symm n
  have hnorm : n' ∈ Subgroup.normalizer
      ((SubgroupFunctor.range rK).carrier (Over.mk (𝟙 _)) : Set (rationalPoints GK)) := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    rw [hmem, hmem, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, conj_mem_iff hn]
  rw [← (normalizerPointsInfiniteField K GK hGK RK rK ⟨hsplit, hrK.2.1⟩).1] at hnorm
  obtain ⟨φ, hφ⟩ := (mem_normalizerPoints rK).mp hnorm
  let V := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K (DualNumber K)))
  let ξ := (Lie.kernelBaseChangeEquiv F K R.toGrp K).symm x.toMul
  have hc := congrArg (Lie.affineBaseChangeEquiv F K G (DualNumber K)) (hφ.conj_comp V ξ.val)
  rw [map_mul, map_mul, map_inv, Lie.affineBaseChangeEquiv_target,
    Lie.affineBaseChangeEquiv_target, constantPoint_eq, MulEquiv.apply_symm_apply] at hc
  have hξ : Lie.affineBaseChangeEquiv F K R.toGrp (DualNumber K) ξ.val = x.toMul.val := by
    rw [← Lie.kernelBaseChangeEquiv_val, MulEquiv.apply_symm_apply]
  rw [hξ] at hc
  apply RankOneWeylCriterion.mem_range_targetMapLinear r
  rw [adjoint_val]
  exact SubgroupFunctor.mem_range.mpr ⟨_, hc.symm⟩

end Normalizer

/-! ### The twisted Galois action on the Lie algebra -/

section Twist

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The `σ`-semilinear map `X ↦ Ad(g) (σ X)` on the Lie algebra with coefficients in `K`. -/
def twist (g : G.affinePoints (CommAlgCat.of F K)) (σ : K ≃ₐ[F] K) :
    Additive (lieKernel G K) →ₛₗ[σ.toAlgHom.toRingHom] Additive (lieKernel G K) :=
  (adjoint G K g).comp (lieKernelMapLinear G σ.toAlgHom)

theorem twist_apply (g : G.affinePoints (CommAlgCat.of F K)) (σ : K ≃ₐ[F] K)
    (x : Additive (lieKernel G K)) :
    twist g σ x = adjoint G K g (lieKernelMapLinear G σ.toAlgHom x) := rfl

theorem twist_twist (g h : G.affinePoints (CommAlgCat.of F K)) (σ τ : K ≃ₐ[F] K)
    (x : Additive (lieKernel G K)) :
    twist g σ (twist h τ x) = twist (g * σ • h) (σ * τ) x := by
  rw [twist_apply, twist_apply, twist_apply, adjoint_naturality, map_mul, Module.End.mul_apply]
  have h1 : lieKernelMapLinear G σ.toAlgHom (lieKernelMapLinear G τ.toAlgHom x) =
      lieKernelMapLinear G (σ * τ).toAlgHom x :=
    (congrArg Additive.ofMul (lieKernelMap_comp G τ.toAlgHom σ.toAlgHom x.toMul)).symm
  rw [h1]
  rfl

theorem twist_one (σ : K ≃ₐ[F] K) (x : Additive (lieKernel G K)) :
    twist (1 : G.affinePoints (CommAlgCat.of F K)) σ x = lieKernelMapLinear G σ.toAlgHom x := by
  rw [twist_apply, map_one, Module.End.one_apply]

variable {R : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom R.X.hom]
  (r : R.toGrp ⟶ G)

/-- Points of a commutative group act trivially on its Lie algebra. -/
theorem adjoint_comm (s : affinePoints R.toGrp (CommAlgCat.of F K))
    (x : Additive (lieKernel R.toGrp K)) : adjoint R.toGrp K s x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, mul_comm, inv_mul_cancel_left]

/-- Points of a commutative subgroup act trivially on its Lie algebra inside `G`. -/
theorem adjoint_torus (s : affinePoints R.toGrp (CommAlgCat.of F K))
    (x : Additive (lieKernel R.toGrp K)) :
    adjoint G K (s ≫ r.hom.hom) (Lie.targetMapLinear r K x) = Lie.targetMapLinear r K x := by
  rw [← lieKernelHomLinear_adjoint, adjoint_comm]

theorem twist_mul_torus (g : G.affinePoints (CommAlgCat.of F K)) (σ : K ≃ₐ[F] K)
    (s : affinePoints R.toGrp (CommAlgCat.of F K)) (x : Additive (lieKernel R.toGrp K)) :
    twist (g * (s ≫ r.hom.hom)) σ (Lie.targetMapLinear r K x) =
      twist g σ (Lie.targetMapLinear r K x) := by
  rw [twist_apply, twist_apply, map_mul, Module.End.mul_apply,
    lieKernelMapLinear_targetMapLinear, adjoint_torus]

/-- The twisted action of a cocycle modulo the torus is multiplicative on the Lie algebra of
the torus. -/
theorem twist_cocycle (n : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K))
    (hcoc : ∀ σ τ, (n (σ * τ))⁻¹ * (n σ * (σ • n τ)) ∈
      (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range)
    (σ τ : K ≃ₐ[F] K) (x : Additive (lieKernel R.toGrp K)) :
    twist (n σ) σ (twist (n τ) τ (Lie.targetMapLinear r K x)) =
      twist (n (σ * τ)) (σ * τ) (Lie.targetMapLinear r K x) := by
  obtain ⟨s, hs⟩ := MonoidHom.mem_range.mp (hcoc σ τ)
  rw [twist_twist, ← mul_inv_cancel_left (n (σ * τ)) (n σ * σ • n τ), ← hs]
  exact twist_mul_torus r _ _ s x

end Twist

/-! ### Rational vectors and averaging over embeddings -/

section Averaging

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A locally constant function on the Galois group is constant on the fixing subgroup of a
finite subextension. -/
theorem exists_fixingSubgroup {X : Type*} (n : (K ≃ₐ[F] K) → X) (hn : IsLocallyConstant n) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ u ∈ E.fixingSubgroup, n u = n 1 := by
  have h : {u | n u = n 1} ∈ nhds (1 : K ≃ₐ[F] K) := (hn.isOpen_fiber (n 1)).mem_nhds rfl
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff F K _).mp h
  exact ⟨E, hE, fun u hu => hsub hu⟩

/-- Galois automorphisms fix the vectors coming from the base field. -/
theorem lieKernelMapLinear_ofId_fixed {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] (σ : K ≃ₐ[F] K) (ξ : Additive (lieKernel M F)) :
    lieKernelMapLinear M σ.toAlgHom (lieKernelMapLinear M (Algebra.ofId F K) ξ) =
      lieKernelMapLinear M (Algebra.ofId F K) ξ := by
  have h := congrArg Additive.ofMul (lieKernelMap_comp M (Algebra.ofId F K) σ.toAlgHom ξ.toMul)
  rw [Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId F K)) (Algebra.ofId F K)] at h
  exact h.symm

/-- Finitely many nonzero linear forms on the Lie algebra with coefficients in `K` do not
vanish at some vector coming from the base field. -/
theorem exists_rational_ne_zero [Infinite F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom] {J : Type} [Finite J]
    (L : J → Additive (lieKernel M K) →ₗ[K] K) (hL : ∀ j, L j ≠ 0) :
    ∃ ξ : Additive (lieKernel M F), ∀ j, L j (lieKernelMapLinear M (Algebra.ofId F K) ξ) ≠ 0 := by
  let ℓ : J → Additive (lieKernel M F) →ₗ[F] K := fun j =>
    { toFun := fun ξ => L j (lieKernelMapLinear M (Algebra.ofId F K) ξ)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        rw [map_smulₛₗ, map_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]
        rfl }
  have hℓ : ∀ j, ℓ j ≠ 0 := by
    intro j h
    apply hL j
    have h0 : ∀ z, L j (Lie.kernelScalarExtension M K z) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rw [LinearEquiv.map_zero, LinearMap.map_zero]
      | tmul c ξ =>
        rw [Lie.kernelScalarExtension_tmul, map_smul, smul_eq_mul]
        have h1 := LinearMap.congr_fun h ξ
        change L j (lieKernelMapLinear M (Algebra.ofId F K) ξ) = 0 at h1
        rw [h1, mul_zero]
      | add a b ha hb => rw [LinearEquiv.map_add, LinearMap.map_add, ha, hb, add_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (Lie.kernelScalarExtension M K).surjective x
    rw [LinearMap.zero_apply]
    exact h0 z
  exact exists_forall_ne_zero ℓ hℓ

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {R : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom R.X.hom]

/-- Averaging a rational vector over the embeddings of a finite subextension produces a
vector of the Lie algebra of the torus fixed by the twisted Galois action and avoiding finitely
many hyperplanes. -/
theorem exists_twist_fixed [Infinite F] [IsAlgClosed K] [Normal F K]
    (hG : IsConnectedReductive G) (r : R.toGrp ⟶ G) (hr : IsMaximalTorus r)
    (hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj R).toGrp)
    (n : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K)) (hloc : IsLocallyConstant n)
    (hn : ∀ σ, (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range.map
      (MulAut.conj (n σ)).toMonoidHom = (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range)
    (hcoc : ∀ σ τ, (n (σ * τ))⁻¹ * (n σ * (σ • n τ)) ∈
      (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range)
    {J : Type} [Finite J] (L : J → Additive (lieKernel R.toGrp K) →ₗ[K] K)
    (ξ₀ : Additive (lieKernel R.toGrp K))
    (hξ₀ : ∀ σ : K ≃ₐ[F] K, lieKernelMapLinear R.toGrp σ.toAlgHom ξ₀ = ξ₀)
    (hL : ∀ j, L j ξ₀ ≠ 0) :
    ∃ y, (∀ j, L j y ≠ 0) ∧
      ∀ σ, twist (n σ) σ (Lie.targetMapLinear r K y) = Lie.targetMapLinear r K y := by
  classical
  have : Mono r.hom.hom := hr.2.1.mono_overHom
  have hinj := Lie.targetMapLinear_injective r K
  obtain ⟨E, hE, hEn⟩ := exists_fixingSubgroup n hloc
  have h1 : n 1 ∈ (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range := by
    have h := hcoc 1 1
    rwa [mul_one, one_smul, inv_mul_cancel_left] at h
  obtain ⟨s₁, hs₁⟩ := MonoidHom.mem_range.mp h1
  let ψ : (K ≃ₐ[F] K) → Additive (lieKernel G K) :=
    fun σ => twist (n σ) σ (Lie.targetMapLinear r K ξ₀)
  have hψu : ∀ u ∈ E.fixingSubgroup, ψ u = Lie.targetMapLinear r K ξ₀ := by
    intro u hu
    change twist (n u) u _ = _
    rw [hEn u hu, ← hs₁, ← one_mul (affinePointsTarget R.toGrp r _ s₁)]
    refine (twist_mul_torus r 1 u s₁ ξ₀).trans ?_
    rw [twist_one, lieKernelMapLinear_targetMapLinear, hξ₀]
  have hψmul : ∀ τ σ, twist (n τ) τ (ψ σ) = ψ (τ * σ) := fun τ σ =>
    twist_cocycle r n hcoc τ σ ξ₀
  have hψext : ∀ σ σ' : K ≃ₐ[F] K, (∀ e : E, σ e = σ' e) → ψ σ = ψ σ' := by
    intro σ σ' h
    have hu : σ'⁻¹ * σ ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [AlgEquiv.mul_apply, show σ x = σ' x from h ⟨x, hx⟩]
      exact σ'.symm_apply_apply x
    rw [← mul_inv_cancel_left σ' σ, ← hψmul σ' (σ'⁻¹ * σ), hψu _ hu]
  have hmem : ∀ σ, ψ σ ∈ LinearMap.range (Lie.targetMapLinear r K) := by
    intro σ
    change twist (n σ) σ _ ∈ _
    rw [twist_apply, lieKernelMapLinear_targetMapLinear]
    exact adjoint_mem_range_of_normalizes hG r hr hsplit (n σ) (hn σ) _
  choose y hy using fun σ => LinearMap.mem_range.mp (hmem σ)
  have := hE
  choose σf hσf using fun φ : E →ₐ[F] K => exists_algEquiv_extend E φ
  let Y : E → Additive (lieKernel R.toGrp K) := fun a => ∑ φ : E →ₐ[F] K, φ a • y (σf φ)
  have hY : ∀ a, Lie.targetMapLinear r K (Y a) = ∑ φ : E →ₐ[F] K, φ a • ψ (σf φ) := by
    intro a
    simp only [Y, map_sum, map_smul, hy]
  have hfix : ∀ τ a, twist (n τ) τ (Lie.targetMapLinear r K (Y a)) =
      Lie.targetMapLinear r K (Y a) := by
    intro τ a
    rw [hY, map_sum]
    simp only [map_smulₛₗ, hψmul]
    let eτ : (E →ₐ[F] K) ≃ (E →ₐ[F] K) :=
      { toFun := fun φ => (τ : K →ₐ[F] K).comp φ
        invFun := fun φ => (τ.symm : K →ₐ[F] K).comp φ
        left_inv := fun φ => by ext; simp
        right_inv := fun φ => by ext; simp }
    refine Fintype.sum_equiv eτ _ _ fun φ => ?_
    have h2 : ψ (τ * σf φ) = ψ (σf (eτ φ)) := hψext _ _ fun e => by
      rw [AlgEquiv.mul_apply, hσf, hσf]
      rfl
    rw [h2]
    rfl
  have hy₀ : y (σf (IsScalarTower.toAlgHom F E K)) = ξ₀ := by
    apply hinj
    rw [hy, hψext _ 1 (fun e => by rw [hσf]; rfl), hψu 1 (one_mem _)]
  let M : J → E →ₗ[F] K := fun j => ∑ φ : E →ₐ[F] K, L j (y (σf φ)) • φ.toLinearMap
  have hM : ∀ j a, M j a = L j (Y a) := by
    intro j a
    simp only [M, Y]
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  have hM0 : ∀ j, M j ≠ 0 := by
    intro j h
    have h3 := (Fintype.linearIndependent_iff.mp (linearIndependent_toLinearMap F E K))
      (fun φ => L j (y (σf φ))) h (IsScalarTower.toAlgHom F E K)
    rw [hy₀] at h3
    exact hL j h3
  obtain ⟨a, ha⟩ := exists_forall_ne_zero M hM0
  exact ⟨Y a, fun j => by rw [← hM]; exact ha j, fun τ => hfix τ a⟩

end Averaging

end Langlands.Endoscopy.Weighted.DiagramWeylRealizationProof

namespace Langlands.Endoscopy.Weighted

open GroupScheme DiagramWeylRealizationProof

set_option backward.isDefEq.respectTransparency false

/-! ### The transporter -/

section Realization

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local instance baseChangeAffine {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 2000000 in
/-- A locally constant family of normalizers of a maximal torus of a quasi-split group in
characteristic zero, satisfying the cocycle law modulo the torus, is realized modulo the torus
by one geometric transporter. -/
theorem diagramWeylRealization : DiagramWeylRealizationStatement := by
  intro F K _ _ _ _ _ G hq R r hr A Γ T n hloc hn hcoc
  classical
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Infinite F := inferInstance
  have hG := hq.isConnectedReductive
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom R.X.hom := isAffineHom_of_isClosedSubgroup r hr.2.1
  have : LocallyOfFiniteType R.X.hom := locallyOfFiniteType_of_isClosedSubgroup r hr.2.1
  have : Mono r.hom.hom := hr.2.1.mono_overHom
  have hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj R).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure R hr.1
  let d := GaloisPinningData.ofSplittingField hG R r hr K hsplit
  let p := d.toSplitPinning
  have : IsAffineHom p.torus.X.hom := by
    change IsAffineHom (Limits.pullback.snd R.X.hom (algebraBaseMap F K))
    infer_instance
  let e : Additive (lieKernel p.torus.toGrp K) ≃ₗ[K] Additive (lieKernel R.toGrp K) :=
    Lie.kernelBaseChangeLinearEquiv F K R.toGrp K
  -- The root differentials, as linear forms on the Lie algebra of the torus.
  let L : p.rootIndex → Additive (lieKernel R.toGrp K) →ₗ[K] K := fun i =>
    (Facet.InitialExpansion.differential (p.rootDatum.root i)).comp e.symm.toLinearMap
  have hL : ∀ i, L i ≠ 0 := by
    intro i h
    have h2 := LinearMap.congr_fun h
      (e (Additive.ofMul (Lie.cocharacterTangent (p.rootDatum.coroot i))))
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply] at h2
    change (Lie.characterValue (p.rootDatum.root i)
      (Lie.cocharacterTangent (p.rootDatum.coroot i)).val : DualNumber K).snd = 0 at h2
    rw [Lie.characterValue_cocharacterTangent_snd, ← p.isRootDatum.1] at h2
    change (p.rootDatum.pairing i i : K) = 0 at h2
    rw [p.rootDatum.pairing_same, Int.cast_ofNat] at h2
    exact two_ne_zero h2
  obtain ⟨ξ, hξ⟩ := exists_rational_ne_zero (M := R.toGrp) L hL
  obtain ⟨y, hyL, hyfix⟩ := exists_twist_fixed hG r hr hsplit n hloc hn hcoc L
    (lieKernelMapLinear R.toGrp (Algebra.ofId F K) ξ)
    (fun σ => lieKernelMapLinear_ofId_fixed σ ξ) hξ
  -- The regular toral vector and its image in the Lie algebra of `G`.
  let t : lieKernel p.torus.toGrp K := (e.symm y).toMul
  have hy : e (Additive.ofMul t) = y := e.apply_symm_apply y
  have hreg : ∀ i, (Lie.characterValue (d.rootDatum.root i) t.val : DualNumber K).snd ≠ 0 :=
    fun i => hyL i
  let X := Lie.targetMapLinear r K y
  have hX : Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
      (Lie.targetMap d.toSplitPinning.inclusion K t)) = X :=
    (congrArg Additive.ofMul (Lie.kernelBaseChangeEquiv_target r t)).trans
      (congrArg (Lie.targetMapLinear r K) hy)
  obtain ⟨Y, g, hg⟩ := Langlands.Endoscopy.Weighted.quasiSplitRegularLieOrbitRational hq d t hreg
    (fun σ => ⟨n σ, (congrArg (fun Z => adjoint G K (n σ) (lieKernelMapLinear G σ.toAlgHom Z))
      hX).trans ((hyfix σ).trans hX.symm)⟩)
  rw [hX] at hg
  -- The full centralizer of `X` is the torus.
  obtain ⟨E', hE', -⟩ := Ngo.toralTangent K p.torus p.isSplitTorus
  have hx := hE' K t
  have hu : IsUnit ((E' K t) (Ngo.rootDiscriminant K p.rootDatum).val) := by
    let := Fintype.ofFinite p.rootIndex
    rw [Ngo.rootDiscriminant_val, map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    rw [hx]
    exact hreg i
  have : Finite d.rootDatum.weylGroup := Ngo.finite_weylGroup _
  have : IsAffineHom d.torus.X.hom := (inferInstance : IsAffineHom R.X.hom)
  have hw : IsUnit (Nat.card d.rootDatum.weylGroup : K) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hfull := GeometricLie.full_of_pinning d (GeometricLie.weylUnitCentralizer _ _) hw t
    (E' K t) hx hu
  change GeometricLie.FullToralCentralizer K r
    (Lie.targetMapLinear r K (e (Additive.ofMul t))).toMul at hfull
  rw [hy] at hfull
  refine ⟨g, fun σ => ?_⟩
  have h1 : adjoint G K g⁻¹ X = lieKernelMapLinear G (Algebra.ofId F K) Y := by
    rw [← hg]
    change (adjoint G K g⁻¹ * adjoint G K g) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have h2 : adjoint G K (σ • g) (lieKernelMapLinear G (Algebra.ofId F K) Y) =
      lieKernelMapLinear G σ.toAlgHom X := by
    rw [← hg, adjoint_naturality, lieKernelMapLinear_ofId_fixed]
    rfl
  have hv : adjoint G K (n σ * (σ • g) * g⁻¹) X = X := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
    exact hyfix σ
  obtain ⟨s, hs⟩ := GeometricLie.exists_torus_point_of_full r X hfull _ hv
  have hvT : n σ * (σ • g) * g⁻¹ ∈ T := MonoidHom.mem_range.mpr ⟨s, hs⟩
  refine (conj_mem_iff (hn σ) _).mp ?_
  have key : n σ * ((n σ)⁻¹ * (g * (σ • g)⁻¹)) * (n σ)⁻¹ = (n σ * (σ • g) * g⁻¹)⁻¹ := by
    group
  rw [key]
  exact inv_mem hvT

end Realization

end Langlands.Endoscopy.Weighted
