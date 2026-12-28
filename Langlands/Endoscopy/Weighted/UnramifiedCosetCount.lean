import Langlands.Endoscopy.Weighted.BaseIntegralSupport
import Langlands.Endoscopy.Weighted.UnramifiedOrbitDescent
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension

/-! # Computing base counts by twisted fixed cosets over the inertia fixed field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {Λ I : Type*} [Group Λ]

/-- The translations seen after extension and a change of base point by `d`. -/
def transportedTranslations {G H : Type*} [Group G] [Group H] (φ : G →* H) (d : H)
    (t : Λ →* G) : Λ →* H :=
  (MulAut.conj d).toMonoidHom.comp (φ.comp t)

theorem CosetRepresentatives.descend {G H : Type*} [Group G] [Group H]
    {φ : G →* H} {d : H} {t : Λ →* G} {K : Subgroup G} {U : Subgroup H}
    {s : Set G} {s' : Set H} {x : I → H}
    (h : CosetRepresentatives (transportedTranslations φ d t) U s' x)
    (hu : ∀ a, φ a ∈ U ↔ a ∈ K)
    (hs : ∀ w, w ∈ s' ↔ ∃ g ∈ s, ∃ k ∈ U, w = d * φ g * k) :
    ∃ y : I → G, CosetRepresentatives t K s y := by
  choose y hy k hk he using fun i => (hs _).mp (h.mem i)
  refine ⟨y, hy, ?_, ?_⟩
  · intro g hg
    have hd : d * φ g ∈ s' := (hs _).mpr ⟨g, hg, 1, one_mem _, (mul_one _).symm⟩
    obtain ⟨i, l, a, ha, heq⟩ := h.cover _ hd
    change d * φ g = d * φ (t l) * d⁻¹ * x i * a at heq
    rw [he i] at heq
    have eq : φ g = φ (t l * y i) * (k i * a) := by
      apply mul_left_cancel (a := d)
      rw [heq, map_mul]
      group
    refine ⟨i, l, (t l * y i)⁻¹ * g, (hu _).mp ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [map_mul, map_inv, eq, inv_mul_cancel_left]
    exact mul_mem (hk i) ha
  · intro i j l a ha eq
    refine h.separate i j l ((k i)⁻¹ * φ a * k j)
      (mul_mem (mul_mem (inv_mem (hk i)) ((hu _).mpr ha)) (hk j)) ?_
    change x j = d * φ (t l) * d⁻¹ * x i * _
    rw [he j, he i, eq, map_mul, map_mul]
    group

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G)
local notation "G₀" => baseChanged F (L) G
local notation "U" => M.baseChangeUnramified.integralPoints
local notation "ι" => rationalExtend F (L) G
private local instance affine : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

/-- The defect acting on the left of the Galois translate of a position. -/
def positionDefect (d : rationalPoints G₀) (σ : (L) ≃ₐ[F] (L)) : rationalPoints G₀ :=
  d * (rationalConjugate F (L) G σ d)⁻¹

/-- Integral positions in the affine Springer fibre of `z` whose right
cosets are fixed by the Galois action twisted by `δ`. -/
def fixedPositions (z : Space G₀) (δ : ((L) ≃ₐ[F] (L)) → rationalPoints G₀) :
    Set (rationalPoints G₀) :=
  {w | w⁻¹ • z ∈ unramifiedLattice M ∧
    ∀ σ, w⁻¹ * δ σ * rationalConjugate F (L) G σ w ∈ U}

variable [LocallyOfFiniteType G.X.hom]

theorem mem_fixedPositions_iff (hM : IsReductive M.group) (x : Space G)
    (d w : rationalPoints G₀) :
    w ∈ fixedPositions M (d • extend (L) x) (positionDefect d) ↔
      ∃ g : rationalPoints G, g⁻¹ • x ∈ lattice M ∧ ∃ k ∈ U, w = d * ι g * k := by
  have hd (σ : (L) ≃ₐ[F] (L)) :
      w⁻¹ * positionDefect d σ * rationalConjugate F (L) G σ w =
        (d⁻¹ * w)⁻¹ * rationalConjugate F (L) G σ (d⁻¹ * w) := by
    rw [positionDefect, map_mul, map_inv]
    group
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨k, hk, g, hg⟩ := M.exists_mem_baseChangeUnramified_integralPoints_mul_mem_range
      hM.smooth (UnramifiedUnitLangProof.connectedSpace_specialFibre M hM) (d⁻¹ * w)
      (fun σ => (hd σ) ▸ hw σ)
    refine ⟨g, (extend_mem_unramifiedLattice_iff M _).mp ?_, k⁻¹, inv_mem hk, ?_⟩
    · rw [extend_action, map_inv, hg, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul]
      exact smul_mem_unramifiedLattice M (inv_mem hk) hx
    · rw [hg]
      group
  · rintro ⟨g, hg, k, hk, rfl⟩
    constructor
    · rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul,
        ← map_inv, ← extend_action]
      exact smul_mem_unramifiedLattice M (inv_mem hk) ((extend_mem_unramifiedLattice_iff M _).mpr hg)
    · intro σ
      rw [hd, ← mul_assoc, inv_mul_cancel_left, map_mul, rationalConjugate_rationalExtend,
        mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact mul_mem (inv_mem hk)
        ((M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ k).mpr hk)

end RationalLie

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : U.Normalized) (b : RegularParameter π ρ S)
    (c : LeviClasses (U.y b)) (A : C.ToralModel)

/-- The endpoint chosen by the rational class parametrization in the base Levi. -/
abbrev baseEndpoint : Space C.M :=
  GeometricLie.endpoint (SeparableClosure F) C.M (U.y b) ((U.orbit b).A.repr c)
local notation "y₀" => U.baseEndpoint b c

theorem mem_baseSupport_iff_fixedPositions (d : rationalPoints (baseChanged F (L) C.M)) :
    c ∈ U.baseSupport h b ↔
      (fixedPositions A.levi (d • RationalLie.extend (L) (y₀)) (positionDefect d)).Nonempty := by
  rw [U.mem_baseSupport_iff h b c A.levi A.inclusion A.closed]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨d * rationalExtend F (L) C.M g,
      (mem_fixedPositions_iff A.levi A.reductive (y₀) d _).mpr ?_⟩
    exact ⟨g, hg, 1, one_mem _, (mul_one _).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨g, hg, -⟩ := (mem_fixedPositions_iff A.levi A.reductive (y₀) d w).mp hw
    exact ⟨g, hg⟩

theorem baseCosetCount_eq_card_fixedPositions (d : rationalPoints (baseChanged F (L) C.M))
    (R : U.StabilizerTorus b c)
    {x : I → rationalPoints (baseChanged F (L) C.M)}
    (hx : CosetRepresentatives (transportedTranslations (rationalExtend F (L) C.M) d R.translations)
      A.levi.baseChangeUnramified.integralPoints
      (fixedPositions A.levi (d • RationalLie.extend (L) (y₀)) (positionDefect d)) x) :
    U.baseCosetCount h b c = (ENat.card I : ℝ≥0∞) := by
  obtain ⟨y, hy⟩ := hx.descend (s := {g : rationalPoints C.M | g⁻¹ • (y₀) ∈ lattice A.levi})
    A.levi.mem_integralPoints_rationalExtend_iff_unramified
    (mem_fixedPositions_iff A.levi A.reductive (y₀) d)
  exact U.baseCosetCount_eq_card h b c A.levi A.inclusion A.closed R hy

end LocalLieFamily
end Langlands.Endoscopy.Weighted
