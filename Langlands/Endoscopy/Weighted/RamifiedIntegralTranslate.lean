import Langlands.Endoscopy.Weighted.InertiaTransportLimit
import Langlands.Endoscopy.Weighted.UnramifiedOrbitDescent
import Langlands.Endoscopy.Weighted.UnramifiedTowerSupport
import Langlands.GroupScheme.Dynamic.UnipotentExponent

/-! # Rational integral translates from geometric positions with integral defects -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie RationalLie
open LocalModel Ngo
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 13000

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "O" => extensionIntegers F (SeparableClosure F)

namespace GeometricLie
variable {M : IntegralModel ↥𝒪[F] F G} {Q : RamifiedRootStage F} {g : Points (SeparableClosure F) G}

/-- The left integral coset of a geometric point is Galois invariant.
Its inertia orbit has size at most two and the inertia defects have odd order. -/
structure OddInertiaPosition (M : IntegralModel ↥𝒪[F] F G) (Q : RamifiedRootStage F)
    (g : Points Ω G) : Prop where
  kernel : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ • g = g
  defect : ∀ σ : Gal(Ω/F), g * (σ • g)⁻¹ ∈ modelPoints M
  odd : ∀ σ ∈ separableInertia F, ∃ n : ℕ, Odd n ∧ (g * (σ • g)⁻¹) ^ n = 1

theorem OddInertiaPosition.correct (h : OddInertiaPosition M Q g) :
    ∃ c ∈ modelPoints M, ∀ σ ∈ separableInertia F, σ • (c * g) = c * g := by
  obtain ⟨τ, hτ, hn⟩ := Q.moved
  obtain ⟨n, ⟨m, hm⟩, he⟩ := h.odd _ hτ
  let d := g * (τ • g)⁻¹
  have h2 : (d ^ m) ^ 2 = d⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_mul, ← pow_succ, mul_comm m, ← hm]
    exact he
  refine ⟨d ^ m, Subgroup.pow_mem _ (h.defect τ) _, fun σ hσ => ?_⟩
  rw [smul_mul']
  rcases Q.translates h.kernel hτ hn hσ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hd : σ • d = d := by simp only [d, smul_mul', smul_inv', h₁, h₂]
    rw [smul_pow', hd, h₁]
  · have hd : σ • d = d⁻¹ := by
      unfold d
      rw [smul_mul', smul_inv', h₁, h₂, mul_inv_rev, inv_inv]
    rw [smul_pow', hd, inv_pow, h₁, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← pow_two, h2]
    simp only [d, mul_inv_rev, inv_inv, inv_mul_cancel_right]

variable [IsAffineHom G.X.hom]

theorem smul_mem_geometricLattice_of_model (hM : M.IsSmooth) {k : Points Ω G}
    (hk : k ∈ modelPoints M) {y : Additive (lieKernel G Ω)} (hy : y ∈ geometricLattice M) :
    k • y ∈ geometricLattice M := by
  obtain ⟨k, rfl⟩ := (overField Ω G).surjective k
  obtain ⟨z, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv F Ω G Ω).surjective y
  rw [overField_mem_modelPoints_iff] at hk
  change adjoint G Ω (Lie.affineBaseChangeEquiv F Ω G Ω (AffineWeil.sectionsCoeffEquiv Ω _ k))
    (Lie.kernelBaseChangeLinearEquiv F Ω G Ω z) ∈ _
  rw [← Lie.kernelBaseChangeLinearEquiv_adjoint]
  rw [mem_geometricLattice_iff_baseChange M O hM Facet.integers_iff, extendedLie,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hy ⊢
  have hh := (M.baseChange (O) Ω).adjoint_mem_lieLattice hk hy
  rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply] at hh
  exact hh

private local instance affineL : IsAffineHom (baseChanged F (L) G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

theorem OddInertiaPosition.exists_integral [LocallyOfFiniteType G.X.hom] (h : OddInertiaPosition M Q g)
    (hM : IsReductive M.group) (y : Space G)
    (hy : g • (GeometricLie.extend Ω G y).val ∈ geometricLattice M) :
    ∃ a : rationalPoints G, a • y ∈ lattice M := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c, hc, hf⟩ := h.correct
  have hd (σ : Gal(Ω/F)) : c * g * (σ • (c * g))⁻¹ ∈ modelPoints M := by
    rw [smul_mul', mul_inv_rev, ← mul_assoc, mul_assoc c]
    exact mul_mem (mul_mem hc (h.defect σ)) (inv_mem (smul_mem_modelPoints M hc σ))
  obtain ⟨k, hk, hu⟩ := exists_unramified_integral_defects M hf hd
  apply exists_integral_of_defect M hM y k _ hu
  rw [← towerImage_unramified_iff M hM.smooth, towerImage_smul, hk, mul_smul]
  exact smul_mem_geometricLattice_of_model hM.smooth hc hy

end GeometricLie

namespace KostantChart
variable {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] {P : SplitPinning H}
    {z : RegularCartan P} {Γ B X : Type*} [Group Γ] [Group B] [MulDistribMulAction Γ B]
    [MulAction Γ X] [MulAction B X] (D : KostantChart Γ B X z)

/-- All positive radical defects have odd order in odd characteristic. -/
theorem odd_of_radical (p : ℕ) [Fact p.Prime] [CharP k p] (hp : Odd p)
    {a : B} (ha : a ∈ D.radical) (σ : Γ) : ∃ n : ℕ, Odd n ∧ (a * (σ • a)⁻¹) ^ n = 1 := by
  obtain ⟨m, hm⟩ := Dynamic.exists_pow_eq_one_of_mem_unipotent (G := H) p
  refine ⟨p ^ m, hp.pow, D.group.injective ?_⟩
  rw [map_pow, map_one, map_mul, map_inv]
  exact hm P.positiveGm _ _ ((kostantUPlus P).mul_mem ha (inv_mem (D.plus σ a ha)))

end KostantChart
end Langlands.Endoscopy.Weighted
