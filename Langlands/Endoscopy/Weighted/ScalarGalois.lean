import Langlands.Endoscopy.Weighted.ScalarRepresentatives
import Langlands.Endoscopy.Weighted.ScalarConjugation
import Langlands.GroupScheme.IntegralModel.LieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.ResidueCoefficientComparison
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GaloisCohomology.Local.Arithmetic.Uniqueness

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisPointComparison Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 120000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace RationalLie

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "GK" => baseChanged F K G

local instance : IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
  infer_instance

/-- Scalar extension of a rational Lie point in the canonical base change. -/
def extend (K : Type u) [Field K] [Algebra F K] (y : Space G) : Space (baseChanged F K G) :=
  Additive.ofMul (Lie.kernelFieldExtension (K := K) G y.toMul)

omit [IsAffineHom G.X.hom] in
private theorem coeff (g : rationalPoints GK) :
    Lie.affineBaseChangeEquiv F K G K (AffineWeil.sectionsCoeffEquiv K GK g) =
      baseChangeCoeffEquiv F K G g := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]

/-- Galois conjugation intertwines rational adjoint actions on the upper Lie algebra. -/
theorem conjugate_smul (σ : K ≃ₐ[F] K) (g : rationalPoints GK) (x : Space GK) :
    Lie.baseChangeGaloisEquiv F K G σ (g • x) =
      rationalConjugate F K G σ g • Lie.baseChangeGaloisEquiv F K G σ x := by
  change Lie.baseChangeGaloisEquiv F K G σ (adjoint GK K (AffineWeil.sectionsCoeffEquiv K GK g) x) =
    adjoint GK K (AffineWeil.sectionsCoeffEquiv K GK (rationalConjugate F K G σ g)) _
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_adjoint, adjoint_naturality,
    Lie.kernelBaseChangeLinearEquiv_adjoint, Lie.baseChangeGaloisEquiv_apply,
    LinearEquiv.apply_symm_apply, coeff, coeff, baseChangeCoeffEquiv_rationalConjugate]
  rfl

theorem conjugate_extend (σ : K ≃ₐ[F] K) (y : Space G) :
    Lie.baseChangeGaloisEquiv F K G σ (extend K y) = extend K y := by
  have he : extend K y = (Lie.kernelBaseChangeLinearEquiv F K G K).symm
      (lieKernelMapLinear G (Algebra.ofId F K) y) := rfl
  rw [he, Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.lieKernelMapLinear_base]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeExtension F K] [FiniteDimensional F K]

theorem ord_conjugate (σ : K ≃ₐ[F] K) (x : K) : FML.ord K (σ x) = FML.ord K x := by
  apply le_antisymm <;>
    rw [FML.ord_le_ord_iff, Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation K),
      GaloisCohomology.Local.valuation_algEquiv_apply F K]

/-- The restriction of a field automorphism to the valuation ring. -/
def onIntegers (σ : K ≃ₐ[F] K) : ↥𝒪[K] ≃ₐ[↥𝒪[F]] ↥𝒪[K] where
  toFun x := ⟨σ x, by rw [← FML.ord_nonneg_iff_mem_integer, ord_conjugate,
    FML.ord_nonneg_iff_mem_integer]; exact x.property⟩
  invFun x := ⟨σ.symm x, by rw [← FML.ord_nonneg_iff_mem_integer, ord_conjugate,
    FML.ord_nonneg_iff_mem_integer]; exact x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)
  commutes' x := Subtype.ext (σ.commutes x.val)

variable (B : IntegralModel ↥𝒪[F] F G)

omit [IsAffineHom G.X.hom] in
theorem conjugate_integral (σ : K ≃ₐ[F] K) {g : rationalPoints GK}
    (hg : g ∈ (B.baseChange ↥𝒪[K] K).integralPoints) :
    rationalConjugate F K G σ g ∈ (B.baseChange ↥𝒪[K] K).integralPoints := by
  obtain ⟨s, rfl⟩ := hg
  exact ⟨_, B.integralPointMap_coefficientConjugateSection ↥𝒪[K] K (onIntegers σ) σ rfl s⟩

theorem conjugate_lattice (σ : K ≃ₐ[F] K) {x : Space GK}
    (hx : x ∈ lattice (B.baseChange ↥𝒪[K] K)) :
    Lie.baseChangeGaloisEquiv F K G σ x ∈ lattice (B.baseChange ↥𝒪[K] K) := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨B.coefficientConjugateLie ↥𝒪[K] K (onIntegers σ) y, ?_⟩
  rw [B.lieMap_coefficientConjugateLie ↥𝒪[K] K (onIntegers σ) σ rfl, hy,
    LinearEquiv.apply_symm_apply]

private theorem smul_mem (σ : K ≃ₐ[F] K) (g : rationalPoints GK) (y : Space G)
    (h : g • extend K y ∈ lattice (B.baseChange ↥𝒪[K] K)) :
    rationalConjugate F K G σ g • extend K y ∈ lattice (B.baseChange ↥𝒪[K] K) := by
  simpa only [conjugate_smul, conjugate_extend] using conjugate_lattice B σ h

theorem conjugate_smul_mem_iff (σ : K ≃ₐ[F] K) (g : rationalPoints GK) (y : Space G) :
    rationalConjugate F K G σ g • extend K y ∈ lattice (B.baseChange ↥𝒪[K] K) ↔
      g • extend K y ∈ lattice (B.baseChange ↥𝒪[K] K) := by
  refine ⟨fun h => ?_, smul_mem B σ g y⟩
  simpa only [← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one]
    using smul_mem B σ⁻¹ _ y h

end RationalLie

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeExtension F K] [FiniteDimensional F K]

namespace LeviExtension

variable {G M : GroupScheme (Spec (CommRingCat.of F))}
    {G' M' : GroupScheme (Spec (CommRingCat.of K))} {i : M ⟶ G} {j : M' ⟶ G'}
    {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[K] K G'}
    (E : LeviExtension i j) (d : (B.baseChange ↥𝒪[K] K).Iso B' E.ambient)

local notation "GK" => baseChanged F K G
local notation "eG" => rationalPoints.map E.ambient.hom

include d in
theorem conjugate_upperIntegralPoints (σ : K ≃ₐ[F] K) (x : rationalPoints GK)
    (hx : x ∈ E.upperIntegralPoints B') :
    rationalConjugate F K G σ x ∈ E.upperIntegralPoints B' := by
  have h : rationalPoints.map E.ambient.inv (eG x) ∈ (B.baseChange ↥𝒪[K] K).integralPoints :=
    d.symm.toHom.map_mem_integralPoints hx
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id] at h
  exact d.toHom.map_mem_integralPoints (RationalLie.conjugate_integral B σ h)

variable [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]
local instance : IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
  infer_instance

include d in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [FiniteDimensional F K] in
private theorem smul_lattice (g : rationalPoints GK) (y : RationalLie.Space G) :
    eG g • E.lie y ∈ RationalLie.lattice B' ↔
      g • RationalLie.extend K y ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K) := by
  have he : eG g • E.lie y =
      Lie.targetMapLinear E.ambient.hom K (g • RationalLie.extend K y) := by
    change adjoint G' K (AffineWeil.sectionsCoeffEquiv K G' (eG g)) _ = _
    rw [AffineWeil.sectionsCoeffEquiv_target]
    exact (SplitExistence.targetMapLinear_adjoint _ _ _ _).symm
  rw [he]
  let x := g • RationalLie.extend K y
  constructor
  · intro hx
    rw [← Lie.targetMapLinear_hom_inv E.ambient K (g • RationalLie.extend K y)]
    exact d.symm.toHom.map_lieLattice_le
      ⟨(GenericLie.equiv ↥𝒪[K] G').symm (Lie.targetMapLinear E.ambient.hom K x), hx, rfl⟩
  · intro hx
    exact d.toHom.map_lieLattice_le ⟨(GenericLie.equiv ↥𝒪[K] GK).symm x, hx, rfl⟩

include d in
theorem conjugate_smul_lattice (σ : K ≃ₐ[F] K) (g : rationalPoints GK) (y : RationalLie.Space G) :
    eG (rationalConjugate F K G σ g) • E.lie y ∈ RationalLie.lattice B' ↔
      eG g • E.lie y ∈ RationalLie.lattice B' := by
  rw [E.smul_lattice d, E.smul_lattice d, RationalLie.conjugate_smul_mem_iff]

end LeviExtension

namespace TorusAlignment

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {E : LeviExtension C.i C'.i} (A : TorusAlignment C C' E)
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)
    (d : (C.B.baseChange ↥𝒪[K] K).Iso C'.B E.ambient)
    (a : RegularParameter π ρ S) (a' : RegularParameter π' ρ S)
    (c : LeviClasses (U.y a)) (c' : LeviClasses (U'.y a')) (n : rationalPoints C'.M)

local notation "eG" => rationalPoints.map E.ambient.hom
local notation "m" => rationalPoints.map C'.i n

include A d in
/-- With an upper representative translated by a rational Levi element, the
weighted unit is invariant under Galois conjugation in the corresponding coordinates. -/
theorem weightedUnit_galois
    (hp : (show RationalLie.Space C'.G from (U'.family.data a').point c') =
      m • E.lie ((U.family.data a).point c))
    (σ : K ≃ₐ[F] K) (g : rationalPoints (baseChanged F K C.G)) :
    (U'.family.data a').weightedUnit c' (Quotient.mk _ (m * eG (rationalConjugate F K C.G σ g))) =
      (U'.family.data a').weightedUnit c' (Quotient.mk _ (m * eG g)) := by
  unfold LieSumData.weightedUnit
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [U'.weight_levi_mul, U'.weight_levi_mul]
    exact A.weight_conjugate U U' σ (RationalLie.ord_conjugate σ)
      (E.conjugate_upperIntegralPoints d σ) a' c' g
  · let y : RationalLie.Space C.G := (U.family.data a).point c
    let y' : RationalLie.Space C'.G := (U'.family.data a').point c'
    change y' = m • E.lie y at hp
    change (RationalLie.lattice C'.B).indicator (fun _ => (1 : ℝ))
        ((m * eG (rationalConjugate F K C.G σ g))⁻¹ • y') =
      (RationalLie.lattice C'.B).indicator (fun _ => (1 : ℝ)) ((m * eG g)⁻¹ • y')
    classical
    simp only [hp, mul_inv_rev, mul_smul, inv_smul_smul]
    simp only [← map_inv, Set.indicator_apply, E.conjugate_smul_lattice d]

end TorusAlignment
end Langlands.Endoscopy.Weighted
