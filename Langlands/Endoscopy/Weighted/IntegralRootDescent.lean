import Langlands.Endoscopy.Weighted.LinkedRootDescent
import Langlands.Endoscopy.Weighted.LatticeStabilizerIntegral
import Langlands.Endoscopy.Weighted.GeometricToralIntegral
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof

/-! # Integral descent and Levi characters for a geometric root homomorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Matrix Plancherel
open Langlands.GroupScheme.SplitExistence RationalLie GeometricLie Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace GeometricLie
variable {F : Type u} [Field F]

theorem sectionMap_map (E : Type u) [Field E] [Algebra F E]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) (g : rationalPoints G) :
    sectionMap E H (rationalPoints.map f g) = sectionMap E G g ≫ f.hom.hom := by
  simp only [sectionMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AffineWeil.sectionsCoeffEquiv_target, GaloisPoint.extend, affinePointMap_apply, Category.assoc]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

/-- The integral parameters act by automorphisms of the geometric Lie lattice. -/
def IntegralDirection (B : IntegralModel ↥𝒪[F] F G) (f : K → Points K G) : Prop :=
  ∀ t : K, 0 ≤ ν t → ∀ X : Additive (lieKernel G K),
    f t • X ∈ LocalModel.geometricLattice B ↔ X ∈ LocalModel.geometricLattice B

theorem IntegralDirection.integral [LocallyOfFiniteType G.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} {f : K → Points K G} (h : IntegralDirection B f)
    (hG : IsConnectedReductive G) (hB : B.IsSmooth)
    (hS : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj B.group))
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {g : rationalPoints G}
    (hg : g ∈ (Dynamic.unipotent χ).rationalPoints) {s : K} (hs : ν s = 0)
    {t : F} (ht : t ∈ 𝒪[F]) (he : sectionMap K G g = f (s * algebraMap F K t)) :
    g ∈ B.integralPoints := by
  refine (RationalLie.mem_integralPoints_iff hG B hS hB g).2 ⟨?_, fun X => ?_⟩
  · have hz : rationalCharacterValuation G g = 1 := by
      apply Multiplicative.toAdd.injective
      apply AddMonoidHom.ext
      intro ψ
      rw [rationalCharacterValuation_apply, rationalCharacterEval_eq_one_of_mem_unipotent _ χ hg,
        map_one]
      rfl
    simp [valuationHeight, hz]
  · have hv : 0 ≤ ν (s * algebraMap F K t) := by
      rw [AddValuation.map_mul, hs, zero_add]
      exact ToralIntegral.value_nonneg_of_integer (F := F) ⟨t, ht⟩
    rw [← LocalModel.extend_mem_geometricLattice_iff B hB,
      ← LocalModel.extend_mem_geometricLattice_iff B hB X, extend_smul]
    change sectionMap K G g • _ ∈ _ ↔ _
    rw [he]
    exact h _ hv _

end GeometricLie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {a b : Fin (C.parabolics.n + 1)} {i : D.I}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
local notation "𝔾" => CommGroupScheme.toGrp (Gm (Spec (CommRingCat.of F)))

namespace LocalLevi

/-- On diagonal matrices with rational parameter the geometric map factors
through the Levi and evaluates its characters by the specified coroot. -/
def CorootDiagonal (C : LocalLevi π ρ S) (i : D.I)
    (P : SpecialLinearGroup (Fin 2) K →* Points K C.G) : Prop :=
  ∀ t : Fˣ, ∃ n : Points K C.M,
    n ≫ C.i.hom.hom = P (sl2Diag (Units.map (algebraMap F K).toMonoidHom t)) ∧
    ∀ χ : rationalCharacters C.M, n ≫ χ.toMul.hom.hom = sectionMap K 𝔾
      ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm
        (t ^ D.datum.toLinearMap (LeviHeight.restrict C.P C.L χ) (D.datum.coroot i)))

theorem CorootDiagonal.descend {P : SpecialLinearGroup (Fin 2) K →* Points K C.G}
    (h : C.CorootDiagonal i P) {p : SpecialLinearGroup (Fin 2) F →* rationalPoints C.G}
    {s : Kˣ} (hp : ∀ g, sectionMap K C.G (p g) = P (scaleSL2 F s g)) (t : Fˣ) :
    ∃ m : rationalPoints C.M, p (sl2Diag t) = rationalPoints.map C.i m ∧
      ∀ χ : rationalCharacters C.M, rationalCharacterEval χ m =
        t ^ D.datum.toLinearMap (LeviHeight.restrict C.P C.L χ) (D.datum.coroot i) := by
  have : Mono C.i.hom.hom := ((C.centralizer_iff _).mpr (C.chart_zeros 0)).1
  obtain ⟨n, hn, he⟩ := h t
  have h₁ : n ≫ C.i.hom.hom = sectionMap K C.G (p (sl2Diag t)) := by
    rw [hp, scaleSL2_diag, hn]
  obtain ⟨m, hm⟩ := mem_range_of_extend_eq C.i _ n h₁
  refine ⟨m, hm.symm, fun χ => ?_⟩
  have h₂ : sectionMap K C.M m = n := by
    apply (cancel_mono C.i.hom.hom).mp
    rw [← sectionMap_map, hm, h₁]
  rw [rationalCharacterEval_apply, ← MulEquiv.eq_symm_apply]
  apply (show Function.Injective (sectionMap K 𝔾) from sectionMap_injective)
  change sectionMap K 𝔾 (rationalPoints.map χ.toMul m) = _
  rw [sectionMap_map, h₂, he]

/-- Geometric root data at a rational Lie vector. Both directions refer to
the same homomorphism and use opposite values of the same rational slope. -/
structure GeometricRoot (C : LocalLevi π ρ S) (a b : Fin (C.parabolics.n + 1)) (i : D.I)
    (z : Space C.G) where
  map : SpecialLinearGroup (Fin 2) K →* Points K C.G
  x : Additive (lieKernel C.G K)
  y : Additive (lieKernel C.G K)
  linked : LinkedLines C.B x y
  d : F
  order : 1 ≤ ν (algebraMap F K d)
  upper : RadicalDirection (C.torusMap (C.chartVector a)) z x d fun t => map (sl2Upper t)
  lower : RadicalDirection (C.torusMap (C.chartVector b)) z y (-d) fun t => map (sl2Lower t)
  upperIntegral : IntegralDirection C.B fun t => map (sl2Upper t)
  lowerIntegral : IntegralDirection C.B fun t => map (sl2Lower t)
  diag : C.CorootDiagonal i map

theorem GeometricRoot.exists_rootHom {z : Space C.G} (R : C.GeometricRoot a b i z)
    (h₂ : (2 : K) ≠ 0)
    (ha : StabilizerInLevi K (C.torusMap (C.chartVector a)) z)
    (hb : StabilizerInLevi K (C.torusMap (C.chartVector b)) z) :
    ∃ P : C.RootHom a b i, P.TransverseAction z := by
  obtain ⟨s, p, hs, hp, hu, hl⟩ := R.linked.descend C.smooth h₂ R.map ha hb R.upper R.lower
  have hsi : ν (↑s⁻¹ : K) = 0 := by
    have h := congrArg ν s.inv_mul
    rw [AddValuation.map_mul, hs, add_zero, AddValuation.map_one] at h
    exact h
  let P : C.RootHom a b i :=
    { map := p
      upper := hu
      lower := hl
      upper_mem := fun t ht => R.upperIntegral.integral C.redG C.smooth C.special (hu t) hs ht
        (by rw [hp, scaleSL2_upper])
      lower_mem := fun t ht => R.lowerIntegral.integral C.redG C.smooth C.special (hl t) hsi ht
        (by rw [hp, scaleSL2_lower])
      diag := R.diag.descend hp }
  refine ⟨P, P.transverse_of_geometric ⟨R.x, R.linked.prim,
    (s : K) * algebraMap F K R.d, ?_, fun t => ?_⟩⟩
  · rw [AddValuation.map_mul, hs, zero_add]
    exact R.order
  · change (extend K C.G ((p (sl2Upper t))⁻¹ • z)).val = (extend K C.G z).val + _
    rw [extend_smul]
    change sectionMap K C.G (p (sl2Upper t))⁻¹ • _ = _
    rw [map_inv, hp, scaleSL2_upper, (R.upper _).2, mul_assoc, mul_left_comm]

end LocalLevi
end Langlands.Endoscopy.Weighted
