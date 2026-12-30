import Langlands.Endoscopy.Weighted.FacetToralApartment
import Langlands.Endoscopy.Weighted.FacetTameSplitPoint
import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof
import Langlands.Geometry.Building.TameDescent.GaloisActionProof
import Langlands.Geometry.Building.TameDescent.TameBuildingDescentProof

/-! # Rational toral descent via the depth-zero lattice over a tame extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open Langlands.Geometry.Building Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

namespace ToralDescent

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (M : Chart S P)
  {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra F l] (j : l →ₐ[F] SeparableClosure F)
  (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid) (hU : 𝔅.SatisfiesUnramifiedDescent)

local notation "Ω" => SeparableClosure F

/-- View a generic Lie vector over the splitting field in the geometric Lie algebra. -/
def geometric (Z : GenericLie 𝒪[l] (baseChanged F l M.G)) : Additive (lieKernel M.G Ω) :=
  lieKernelMapLinear M.G j (Lie.kernelBaseChangeLinearEquiv F l M.G l
    (GenericLie.equiv 𝒪[l] (baseChanged F l M.G) Z))

/-- Extension of a rational section, in the coefficient coordinates for the original group. -/
theorem rational_point (l : Type u) [Field l] [Algebra F l] (g : rationalPoints M.G) :
    Lie.affineBaseChangeEquiv F l M.G l (AffineWeil.sectionsCoeffEquiv l (baseChanged F l M.G)
        (rationalExtend F l M.G g)) =
      Lie.affineMap M.G (Algebra.ofId F l) (AffineWeil.sectionsCoeffEquiv F M.G g) := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left]
  refine (rationalExtend_fst F l M.G g).trans ?_
  change algebraBaseMap F l ≫ g.left =
    algebraBaseMap F l ≫ (AffineWeil.sectionsCoeffEquiv F M.G g).left
  rw [AffineWeil.sectionsCoeffEquiv_left]

omit [TopologicalSpace l] [IsNonarchimedeanLocalField l] in
/-- Rational adjoint actions commute with the geometric comparison. -/
theorem geometric_adjoint (g : rationalPoints M.G) (Z : GenericLie 𝒪[l] (baseChanged F l M.G)) :
    geometric M j (GenericLie.adjoint 𝒪[l] (rationalExtend F l M.G g) Z) =
      M.geometricAdjoint g (geometric M j Z) := by
  unfold geometric
  rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_adjoint, rational_point M l, adjoint_naturality,
    ← Lie.affineMap_comp,
    show j.comp (Algebra.ofId F l) = Algebra.ofId F Ω from Subsingleton.elim _ _]
  rfl

/-- The Moy–Prasad lattice at depth zero in the reduced building over `l`. -/
def atZero (y : 𝔅.baseChangeBuilding F l M.G M.redG) :
    Submodule 𝒪[l] (GenericLie 𝒪[l] (baseChanged F l M.G)) :=
  let hG := isConnectedReductive_baseChanged F l M.G M.redG
  let hP := (hV l (baseChanged F l M.G) hG).affineRootSystem.apartmentAxioms
  (kpLieFiltration (𝔅.datum l (baseChanged F l M.G) hG) hP).lieFiltrationOnBuilding
    (kpAdjointCompatible 𝔅 hV hU l _ hG hP) y 0

/-- Move a depth-zero vector by a point over the splitting field. -/
theorem adjoint_mem (g : rationalPoints (baseChanged F l M.G))
    {y : 𝔅.baseChangeBuilding F l M.G M.redG} {Z : GenericLie 𝒪[l] (baseChanged F l M.G)}
    (hZ : Z ∈ atZero M 𝔅 hV hU y) :
    GenericLie.adjoint 𝒪[l] g Z ∈ atZero M 𝔅 hV hU (g • y) := by
  dsimp only [atZero] at hZ ⊢
  rw [← ParahoricBuildingData.LieFiltrationData.map_adjoint_lieFiltrationOnBuilding]
  exact Submodule.mem_map.mpr ⟨Z, hZ, rfl⟩

/-- Integral cocharacters suffice to test all integral geometric toral vectors. -/
theorem integral_span (v : ToralPoint D ℚ) (T : Module.End Ω (Additive (lieKernel M.G Ω)))
    (ht : ∀ cochar : D.X →ₗ[ℤ] ℤ,
      M.splitBound v 0 (T (M.expand ((Algebra.linearMap ℤ Ω).comp cochar, 0))))
    (X : ToralPoint D Ω)
    (hX : ∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F Ω (X χ)) :
    M.splitBound v 0 (T (M.expand (X, 0))) := by
  classical
  let b := Module.finBasis ℤ D.X
  have hsum : X = ∑ i, X (b i) • (Algebra.linearMap ℤ Ω).comp (b.coord i) := by
    refine b.ext fun j => ?_
    simp [Finsupp.single_apply]
  have hpair : (X, (0 : S → Ω)) =
      ∑ i, X (b i) • ((Algebra.linearMap ℤ Ω).comp (b.coord i), (0 : S → Ω)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst]
      exact hsum
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
  rw [hpair, map_sum, map_sum]
  refine FixesRational.splitBound_sum M v _ fun i _ => ?_
  rw [map_smul, map_smul]
  refine FixesRational.splitBound_smul M v (d := 0) _ ?_ (ht (b.coord i))
  simpa using hX (b i)

end ToralDescent

open ToralDescent

/-- A Galois-stable geometric translate presented over the tame field admits
a fixed point in a finite tame splitting field whose depth-zero Lie lattice
maps into the given geometric depth-zero bound. -/
def FacetTameOrbitLatticeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {M : Chart S P} {W : Words U} {t : Transport S k},
    M.NormalizedBy W → M.Realizes t →
  ∀ (v : ToralPoint D ℚ), TamePoint (ringChar k) v →
  ∀ (a : GeometricLie.Points (SeparableClosure F) M.G),
    let L := fun (d : ℚ) (Y : Additive (lieKernel M.G (SeparableClosure F))) =>
      M.splitBound v d (adjoint M.G (SeparableClosure F) a Y)
    (∀ (σ : Gal(SeparableClosure F/F)) d Y, L d (σ • Y) ↔ L d Y) →
    M.HasTamePresentation L →
  ∀ (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid) (hU : 𝔅.SatisfiesUnramifiedDescent),
    ∃ (l : Type u) (_ : Field l) (_ : ValuativeRel l) (_ : TopologicalSpace l)
      (_ : IsNonarchimedeanLocalField l) (_ : Algebra F l) (_ : FiniteDimensional F l)
      (_ : IsGalois F l) (e : ℕ) (j : l →ₐ[F] SeparableClosure F),
      IsValuationExtension F l ∧ IsRamificationIndex F l e ∧ ¬ ringChar 𝓀[F] ∣ e ∧
      M.RationalOver j ∧
      ∀ (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l M.G M.redG)),
        𝔅.IsGaloisBuildingAction F l M.G M.redG ρ →
        ∃ y : 𝔅.baseChangeBuilding F l M.G M.redG, (∀ σ, ρ σ y = y) ∧
          ∀ Z ∈ atZero M 𝔅 hV hU y, L 0 (geometric M j Z)

/-- In the image of the ground-field apartment, a rational conjugate of the
integral cocharacter lattice of a chart containing a maximal split torus lies
in the depth-zero Lie lattice over the splitting field. -/
def FacetTameToralLatticeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {M : Chart S P} {W : Words U} {t : Transport S k},
    M.NormalizedBy W → M.Realizes t → M.MaxApartment →
  ∀ (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid) (hU : 𝔅.SatisfiesUnramifiedDescent)
    (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
    (e : ℕ) (j : l →ₐ[F] SeparableClosure F),
    IsValuationExtension F l → IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
    M.RationalOver j →
  ∀ (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l M.G M.redG)),
    𝔅.IsGaloisBuildingAction F l M.G M.redG ρ →
  ∀ (emb : 𝔅.building F M.G M.redG → 𝔅.baseChangeBuilding F l M.G M.redG),
    𝔅.IsTameDescentEmbedding F l M.G M.redG e ρ emb →
  ∀ x : (𝔅.buildingData F M.G M.redG).Apartment,
    ∃ m : rationalPoints M.G, ∀ cochar : D.X →ₗ[ℤ] ℤ,
      ∃ Z ∈ atZero M 𝔅 hV hU (emb ((𝔅.buildingData F M.G M.redG).apartmentMap x)),
        geometric M j Z = M.geometricAdjoint m⁻¹
          (M.expand ((Algebra.linearMap ℤ (SeparableClosure F)).comp cochar, 0))

/-- The two depth-zero comparisons give rational toral descent. -/
def FacetToralDescentKPStatement : Prop :=
  FacetTameOrbitLatticeStatement.{i,x,y,r,u} → FacetTameToralLatticeStatement.{i,x,y,r,u} →
    FacetToralDescentStatement.{i,x,y,r,u}

/-- Descend the fixed point, express it in a rationally translated apartment,
and transport the depth-zero vectors by the translating element. -/
theorem facetToralDescentKP : FacetToralDescentKPStatement.{i,x,y,r,u} := by
  intro hO hT D S U k _ _ N hp hr F _ _ _ _ A B P M W t hn ht hM v hv a L hgal hpres
  obtain ⟨𝔅, hV, hU⟩ := bruhatTitsCompletionCertificate.{u}
  obtain ⟨l, _, _, _, _, _, _, _, e, j, hval, he, he', hsplit, horbit⟩ :=
    hO hp hr hn ht v hv a hgal hpres 𝔅 hV hU
  obtain ⟨ρ, hρ⟩ := galoisBuildingAction 𝔅 hV F l hval M.G M.redG
  obtain ⟨y, hy, hzero⟩ := horbit ρ hρ
  obtain ⟨emb, hemb⟩ := tameBuildingDescent 𝔅 hV hU F l hval e he he' M.G M.redG ρ hρ
  obtain ⟨yF, rfl⟩ : y ∈ Set.range emb := by
    rw [hemb.range_eq]
    exact hy
  obtain ⟨g, x, rfl⟩ := (𝔅.buildingData F M.G M.redG).exists_smul_apartmentMap yF
  obtain ⟨m, hm⟩ := hT hp hr hn ht hM 𝔅 hV hU l e j hval he he' hsplit ρ hρ emb hemb x
  refine ⟨m * g⁻¹, integral_span M v
    ((adjoint M.G (SeparableClosure F) a).comp (M.geometricAdjoint (m * g⁻¹)⁻¹)) ?_⟩
  intro cochar
  obtain ⟨Z, hZ, hz⟩ := hm cochar
  rw [hemb.equivariant] at hzero
  have h := hzero _ (adjoint_mem M 𝔅 hV hU (rationalExtend F l M.G g) hZ)
  rw [geometric_adjoint, hz] at h
  rw [LinearMap.comp_apply, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  exact h

end Langlands.Endoscopy.Weighted.Facet
