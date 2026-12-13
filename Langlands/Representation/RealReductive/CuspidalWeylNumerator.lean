import Langlands.Representation.RealReductive.CuspidalWeylProducts
import Langlands.Representation.RealReductive.CompactCartanWeylDifference
import Langlands.Representation.RealReductive.CompactCartanTranslationData
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
open private weyl_forms_mul weyl_forms_one from Langlands.Representation.RealReductive.CompactCartanWeylDifference
namespace CuspidalWeyl
attribute [local instance 100] LieRing.ofAssociativeRing
open Classical
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "B" => R.compactCartanSubgroup 𝔱
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (B)
local notation "W" => R.compactWeylGroup 𝔱

private theorem transport_congr (ht : R.IsCompactCartan 𝔱) {n m : N}
    (he : (QuotientGroup.mk n : W) = QuotientGroup.mk m) :
    R.cartanRootTransport (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n) =
    R.cartanRootTransport (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht m) := by
  have hk : (QuotientGroup.mk (n⁻¹ * m) : W) = 1 := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, he, inv_mul_cancel]
  funext ν
  have h := weyl_forms_mul R ht n (n⁻¹ * m) ν
  rw [weyl_forms_one R ht _ hk, mul_inv_cancel_left] at h
  have hw (k : N) : R.cartanRootTransport (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht k) ν =
      R.cartanConjForms (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht k) ν :=
    R.weylAct_eq_cartanConjForms ((compactCartanCharacterData R 𝔱 ht).2.1 _ (k⁻¹).2) _ ν
  exact (hw n).trans (h.symm.trans (hw m).symm)

theorem rho_image {g : G} (hg : R.conjSubalgebra g 𝔱 = 𝔱) (P : Finset V) (X : 𝔱) :
    rho (↑(P.image (R.cartanRootTransport hg)) : Set V) X =
      rho (P : Set V) (cartanAdjointInv hg X) := by
  rw [R.rho_coe_finset_eq_rhoFunctional, R.rho_coe_finset_eq_rhoFunctional]
  simp only [rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_image (cartanRootTransport_injective hg).injOn, cartanRootTransport_apply]

/-- The numerator data descend from normalizer representatives to the Weyl group. -/
theorem numerator [ConnectedSpace G] (h : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    {Q : Finset V} (hQ : R.IsCartanPositiveSystem 𝔱 Q)
    {lam : V} (hi : R.IsAnalyticallyIntegral 𝔱 (lam - rho (Q : Set V))) :
    ∃ (ξ : W → (B →* ℂˣ)) (d : W → ℂ), (∀ w, Continuous (ξ w)) ∧
      ∀ (n : N) (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
        (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
        R.IsCharacterDifferential 𝔱 (ξ (QuotientGroup.mk n))
          (R.weylAct 𝔱 n hn' lam - rho (Q : Set V)) ∧
        d (QuotientGroup.mk n) =
          ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) := by
  let T (n : N) := R.cartanRootTransport (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n)
  obtain ⟨η,hη,hη'⟩ := hi
  have hc : ConnectedSpace R.zeroGroup := (R.fullSliceEquiv h).toHomeomorph.connectedSpace_iff.mpr inferInstance
  have hex (n : N) : R.IsAnalyticallyIntegral 𝔱 (T n lam - rho (Q : Set V)) := by
    let hg := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n
    apply change_integral ht (R.isCartanPositiveSystem_image_transport hg hQ) hQ
    have hn' := (compactCartanCharacterData R 𝔱 ht).2.1 _ (show (n⁻¹ : N).val ∈ N from (n⁻¹).2)
    refine ⟨η.comp (R.compactWeylConjugation 𝔱 (QuotientGroup.mk n)⁻¹).toMonoidHom, hη.comp (R.continuous_compactWeylConjugation 𝔱 (QuotientGroup.mk n)⁻¹), ?_⟩
    intro X t hx
    rw [LinearMap.sub_apply, rho_image]
    exact IsCharacterDifferential.comp_compactWeylConjugation_inv R 𝔱 hη' n hn' X t hx
  choose χ hχ hd using hex
  choose rep hrep using (show ∀ w : W, ∃ n : N, QuotientGroup.mk n = w from
    fun w => QuotientGroup.mk_surjective w)
  refine ⟨fun w => χ (rep w), fun w => (-1) ^ (Q.image (T (rep w)) \ Q).card,
    fun w => hχ _, ?_⟩
  intro n hn hn'
  have he : T (rep (QuotientGroup.mk n)) = T n := transport_congr ht (hrep _)
  constructor
  · have hd' := hd (rep (QuotientGroup.mk n))
    rw [he] at hd'
    exact hd'
  · dsimp only
    rw [he]
    exact (R.det_adjoint_restrict_eq_neg_one_pow hc ht.isThetaStableCartan hQ
      ((R.fullSliceEquiv h).symm n) hn).symm

/-- The two changes of positive system cancel the determinant in one Weyl summand. -/
theorem term [ConnectedSpace G] (h : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    {P Q : Finset V} (hP : R.IsCartanPositiveSystem 𝔱 P) (hQ : R.IsCartanPositiveSystem 𝔱 Q)
    {lam : V} {χ : B →* ℂˣ} (hχ : R.IsCharacterDifferential 𝔱 χ (lam - rho (P : Set V)))
    (n : N) (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
    (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱)
    {ξ : B →* ℂˣ} (hξ : R.IsCharacterDifferential 𝔱 ξ (R.weylAct 𝔱 n hn' lam - rho (Q : Set V)))
    {d : ℂ} (hd : d = ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ))
    (X : 𝔱) (t u : B) (hx : (t : G) = R.exp X)
    (hu : (u : G) = R.exp (cartanAdjointInv (conjSubalgebra_eq_of_mapsTo hn) X)) :
    factor Q X * (d * (ξ t : ℂ)) = (-1 : ℂ) ^ (P \ Q).card *
      (factor P (cartanAdjointInv (conjSubalgebra_eq_of_mapsTo hn) X) * (χ u : ℂ)) := by
  let hg := conjSubalgebra_eq_of_mapsTo hn
  let S := P.image (R.cartanRootTransport hg)
  have hS : R.IsCartanPositiveSystem 𝔱 S := R.isCartanPositiveSystem_image_transport hg hP
  have hc : ConnectedSpace R.zeroGroup := (R.fullSliceEquiv h).toHomeomorph.connectedSpace_iff.mpr inferInstance
  have hd' : d = (-1) ^ (S \ P).card := hd.trans
    (R.det_adjoint_restrict_eq_neg_one_pow hc ht.isThetaStableCartan hP ((R.fullSliceEquiv h).symm n) hn)
  have hsq : d * d = 1 := by rw [hd', ← mul_pow]; simp
  have hf : factor P (cartanAdjointInv hg X) = factor S X := by
    unfold factor S
    rw [Finset.prod_image (cartanRootTransport_injective hg).injOn]
    rfl
  have hm : (ξ t : ℂ) = Complex.exp ((rho (P : Set V) - rho (Q : Set V)) X) *
      Complex.exp ((rho (S : Set V) - rho (P : Set V)) X) * (χ u : ℂ) := by
    rw [hξ X t hx, hχ _ u hu, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [LinearMap.sub_apply, S, rho_image]
    change lam (cartanAdjointInv hg X) - _ = _
    abel
  have hf' := factor_change hP hS X
  rw [← hd'] at hf'
  rw [hm, hf]
  calc
    _ = d * (Complex.exp ((rho (S : Set V) - rho (P : Set V)) X) *
        (Complex.exp ((rho (P : Set V) - rho (Q : Set V)) X) * factor Q X)) * (χ u : ℂ) := by ring
    _ = _ := by
      have he := factor_change hQ hP X
      rw [he, mul_left_comm _ ((-1 : ℂ) ^ (P \ Q).card), hf']
      linear_combination ((-1 : ℂ) ^ (P \ Q).card * factor S X * (χ u : ℂ)) * hsq

end CuspidalWeyl
end Langlands.RealReductive.RealReductiveGroup
