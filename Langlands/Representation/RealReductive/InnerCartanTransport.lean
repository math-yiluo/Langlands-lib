import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.CartanWeightTransport
import Langlands.Representation.RealReductive.RealCartanCayleyCentralCharacter
import Langlands.Representation.RealReductive.AdjointEndNormed
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Algebra.ComplexMatrixExponentialGeneration

/-! # Transport of Cartan parameters by inner automorphisms -/
noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j

section

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open scoped Matrix.Norms.Operator in
private theorem exists_intertwiner_expAd (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : L) :
    ∃ U : V ≃ₗ[ℂ] V, ∀ y v, d (expAd L x y) (U v) = U (d y v) := by
  let := AdjointEnd.normedRing V
  let := AdjointEnd.normedAlgebra V
  let B := Module.End ℂ V
  obtain ⟨u, hu⟩ := isUnit_exp_of_moduleTopology B (d x)
  let b := Module.finBasis ℂ B
  have h : LinearMap.mulLeftRight ℂ (u.val, u.inv) = expAd B (d x) := by
    apply (LinearMap.toMatrix b b).injective
    rw [toMatrix_expAd, show LieAlgebra.ad ℂ B (d x) =
      LinearMap.mulLeft ℂ (d x) - LinearMap.mulRight ℂ (d x) by ext y; rfl]
    have hp : ([d x].map NormedSpace.exp).prod = u.val := by
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hu.symm
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      toMatrix_conjugation_eq_prod_exp b u [d x] hp
  have hc := expAd_comp_of_lie d.toLinearMap (fun x y => d.map_lie x y) x
  change (expAd B (d x)).comp d.toLinearMap = _ at hc
  rw [← h] at hc
  refine ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u, fun y v => ?_⟩
  have he : u.val * d y * u.inv = d (expAd L x y) := LinearMap.congr_fun hc y
  change d (expAd L x y) (u.val v) = u.val (d y v)
  rw [← he, ← Module.End.mul_apply, mul_assoc, u.inv_val, mul_one]
  rfl

/-- In a finite dimensional Lie module each inner automorphism is
implemented by an invertible linear map. -/
theorem exists_intertwiner_of_inner (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) {a : (Module.End ℂ L)ˣ}
    (ha : a ∈ innerAutomorphismGroup L) :
    ∃ U : V ≃ₗ[ℂ] V, ∀ y v, d (a.val y) (U v) = U (d y v) := by
  unfold innerAutomorphismGroup at ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨x, hx⟩ := ha
    rw [hx]
    exact exists_intertwiner_expAd d x
  | one => exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨U, hU⟩ := ha
    obtain ⟨T, hT⟩ := hb
    refine ⟨T.trans U, fun y v => ?_⟩
    change d (a.val (b.val y)) (U (T v)) = U (T (d y v))
    rw [hU, hT]
  | inv a _ ha =>
    obtain ⟨U, hU⟩ := ha
    refine ⟨U.symm, fun y v => U.injective ?_⟩
    rw [← hU, U.apply_symm_apply, U.apply_symm_apply]
    change d ((a.val * a.inv) y) v = _
    rw [a.val_inv, Module.End.one_apply]

end

private theorem parameterCharacter_natural {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
    {H : LieSubalgebra ℂ L} {K : LieSubalgebra ℂ M} (e : L ≃ₗ⁅ℂ⁆ M)
    (hmap : H.map e.toLieHom = K) (hH : IsSplitCartan H) (hK : IsSplitCartan K)
    (ν : H →ₗ[ℂ] ℂ) (μ : K →ₗ[ℂ] ℂ) (hν : ∀ x, μ (e.ofSubalgebras H K hmap x) = ν x)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    highestWeightParameterCharacter hK μ (center (enveloping e) z) =
      highestWeightParameterCharacter hH ν z := by
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  obtain ⟨C⟩ := hK.nonempty_weightBasis
  obtain ⟨X, hX⟩ := B.exists_isRealRegular
  obtain ⟨Y, hY⟩ := C.exists_isRealRegular
  let f := e.ofSubalgebras H K hmap
  have he : ν.comp f.symm.toLinearEquiv.toLinearMap = μ := by
    ext y
    change ν (f.symm y) = μ y
    rw [← hν, show e.ofSubalgebras H K hmap = f by rfl, f.apply_symm_apply]
  rw [highestWeightParameterCharacter_eq_verma hK hY C,
    highestWeightParameterCharacter_eq_verma hH hX B, ← he]
  exact B.shiftedVermaCentralCharacter_mapLieEquiv e hmap C hH hK hX hY ν z

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv

set_option maxHeartbeats 600000 in
theorem cartanSliceParameterCharacter_eq_complex (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (ν : 𝔱 →ₗ[ℝ] ℂ) : R.cartanSliceParameterCharacter h𝔱 (R.cartanSliceForm 𝔱 ν) =
      highestWeightParameterCharacter (R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱)
        (R.complexCartanForm ν) := by
  apply AlgHom.ext
  intro z
  exact parameterCharacter_natural e𝔤 rfl
    (R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱)
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) _ _ (R.cartanSliceForm_apply_transport 𝔱 ν) z

variable {𝔠 : LieSubalgebra ℝ R.lieAlgebra}
local notation "K" => R.complexCartanSubalgebra 𝔠

/-- Extend a parameter to the complex Cartan, pull it back and restrict to the real form. -/
def cartanFormPullback (f : H ≃ₗ⁅ℂ⁆ K) : (𝔠 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ) where
  toFun ν := ((R.complexCartanForm ν).comp f.toLinearEquiv.toLinearMap).restrictScalars ℝ |>.comp
    ((complexifiedLieSubalgebraEquiv 𝔱).toLinearEquiv.toLinearMap.restrictScalars ℝ |>.comp
      (TensorProduct.mk ℝ ℂ 𝔱 1))
  map_add' ν μ := by
    ext X
    exact LinearMap.congr_fun (map_add R.complexCartanLinearExtension ν μ) (f (R.complexCartanOne X))
  map_smul' c ν := by
    ext X
    exact LinearMap.congr_fun (map_smul R.complexCartanLinearExtension c ν) (f (R.complexCartanOne X))

theorem complexCartanForm_pullback (f : H ≃ₗ⁅ℂ⁆ K) (ν : 𝔠 →ₗ[ℝ] ℂ) :
    R.complexCartanForm (R.cartanFormPullback f ν) =
      (R.complexCartanForm ν).comp f.toLinearEquiv.toLinearMap := by
  apply R.complexCartan_ext
  intro X
  rw [R.complexCartanForm_one]
  rfl

variable {𝔟 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔟 →ₗ[ℝ] ℂ)}
  {V : Type i} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option maxHeartbeats 850000 in
/-- Extend transport along an inner automorphism taking the new Cartan to
the previous one and fixing the enveloping center. -/
theorem isCartanWeightTransport_pullback (h𝔟 : R.IsCompactCartan 𝔟) (hΔ : R.IsPositiveSystem 𝔟 Δ)
    (h𝔠 : R.IsCartanSubalgebra 𝔠) (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {τ : (𝔟 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔠 →ₗ[ℝ] ℂ)}
    (ht : R.IsCartanWeightTransport h𝔟 hΔ h𝔠 d τ)
    (e : L ≃ₗ⁅ℂ⁆ L) (hmap : (H).map e.toLieHom = K)
    (he : LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv ∈ innerAutomorphismGroup L)
    (hz : ∀ z : R.envelopingCenter, center (enveloping e) z = z) :
    R.IsCartanWeightTransport h𝔟 hΔ h𝔱 d
      ((R.cartanFormPullback (e.ofSubalgebras H K hmap)).comp τ) := by
  let f := e.ofSubalgebras H K hmap
  obtain ⟨hc, U, hU⟩ := ht
  constructor
  · intro ν
    rw [← hc, R.cartanSliceParameterCharacter_eq_complex h𝔱,
      R.cartanSliceParameterCharacter_eq_complex h𝔠, LinearMap.comp_apply, R.complexCartanForm_pullback]
    apply AlgHom.ext
    intro z
    have h := parameterCharacter_natural e hmap
      (R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱)
      (R.isSplitCartan_complexified splitCartanOfReductive 𝔠 h𝔠)
      ((R.complexCartanForm (τ ν)).comp f.toLinearEquiv.toLinearMap)
      (R.complexCartanForm (τ ν)) (fun _ => rfl) z
    let χ := highestWeightParameterCharacter (R.isSplitCartan_complexified splitCartanOfReductive 𝔠 h𝔠) (R.complexCartanForm (τ ν))
    exact h.symm.trans (congrArg χ (hz z))
  · obtain ⟨T, hT⟩ := exists_intertwiner_of_inner d he
    refine ⟨U.trans T.symm, fun ν x hx => ?_⟩
    have hm := hU ν x hx
    rw [R.compactCartanWeightSpace_eq_lieHomWeightSpace, mem_lieHomWeightSpace] at hm ⊢
    intro y
    apply T.injective
    change T (d (y : L) (T.symm (U x))) = T (_ • T.symm (U x))
    rw [← hT, T.apply_symm_apply, map_smul, LinearMap.comp_apply, R.complexCartanForm_pullback]
    rw [T.apply_symm_apply]
    exact hm (f y)

/-- Transport from the Cartan obtained by the inverse Cayley transform
back to the Cartan with the real root. -/
theorem isCartanWeightTransport_inverseCayley (h𝔟 : R.IsCompactCartan 𝔟)
    (hΔ : R.IsPositiveSystem 𝔟 Δ) (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple 𝔱 α) {d : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {τ : (𝔟 →ₗ[ℝ] ℂ) →ₗ[ℂ] (P.inverseCayleyCartan h𝔱 →ₗ[ℝ] ℂ)}
    (ht : R.IsCartanWeightTransport h𝔟 hΔ (P.isCartanSubalgebra_inverseCayleyCartan h𝔱) d τ) :
    R.IsCartanWeightTransport h𝔟 hΔ h𝔱 d
      ((R.cartanFormPullback (P.inverseCayleyComplexEquiv h𝔱)).comp τ) := by
  let X := (Real.pi / 2 : ℂ) • P.rotationGenerator
  exact R.isCartanWeightTransport_pullback h𝔟 hΔ _ h𝔱 ht (R.complexExpAdjoint X)
    (P.inverseCayleyCartan_complexification h𝔱).symm (Subgroup.subset_closure ⟨X, rfl⟩)
    (R.complexExpAdjoint_enveloping_apply_center X)

theorem complexCartanSubalgebra_map_adjoint {k : G} (hk : R.conjSubalgebra k 𝔱 = 𝔠) :
    (H).map (R.complexAdjoint k).toLieHom = K := by
  change 𝔱.complexification.map (R.complexAdjoint k).toLieHom = 𝔠.complexification
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, z, rfl⟩ := (𝔱.mem_complexification_iff x).mp hx
    refine (𝔠.mem_complexification_iff _).mpr ⟨R.cartanConjLieEquiv hk y,
      R.cartanConjLieEquiv hk z, ?_⟩
    simp only [map_add, R.coe_cartanConjLieEquiv]
    rfl
  · intro x hx
    obtain ⟨y, z, rfl⟩ := (𝔠.mem_complexification_iff x).mp hx
    obtain ⟨y, rfl⟩ := (R.cartanConjLieEquiv hk).surjective y
    obtain ⟨z, rfl⟩ := (R.cartanConjLieEquiv hk).surjective z
    refine ⟨_, (𝔱.mem_complexification_iff _).mpr ⟨y, z, rfl⟩, ?_⟩
    change R.complexAdjoint k _ = _
    rw [map_add, R.complexAdjoint_tmul, R.complexAdjoint_tmul]
    change _ = (1 : ℂ) ⊗ₜ[ℝ] (R.cartanConjLieEquiv hk y : R.lieAlgebra) +
      Complex.I ⊗ₜ[ℝ] (R.cartanConjLieEquiv hk z : R.lieAlgebra)
    rw [R.coe_cartanConjLieEquiv, R.coe_cartanConjLieEquiv]

/-- Conjugacy of compact Cartans supplies the initial transport for a
descent in the split rank. -/
theorem exists_cartanWeightTransport_of_compact (hR : R.IsInnerType)
    (h𝔟 : R.IsCompactCartan 𝔟) (hΔ : R.IsPositiveSystem 𝔟 Δ) (h𝔱 : R.IsCompactCartan 𝔱)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) : ∃ τ, R.IsCartanWeightTransport h𝔟 hΔ h𝔱.1 d τ := by
  obtain ⟨k, hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan h𝔱 h𝔟
  refine ⟨_, R.isCartanWeightTransport_pullback h𝔟 hΔ h𝔟.1 h𝔱.1
    (R.isCartanWeightTransport_id h𝔟 hΔ d) (R.complexAdjoint k)
    (R.complexCartanSubalgebra_map_adjoint hk) (hR k) ?_⟩
  intro z
  apply Subtype.ext
  exact innerTypeEnvelopingCenter A G R hR k z.val z.property

end RealReductiveGroup
end Langlands.RealReductive
