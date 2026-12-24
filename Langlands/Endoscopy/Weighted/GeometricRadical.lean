import Langlands.Endoscopy.Weighted.RadicalCosets
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof
import Langlands.GroupScheme.SplitExistence.ChevalleyData
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate

/-! # Galois descent of the radical from its Lie orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite
open Langlands.GroupScheme.SplitExistence RationalLie Nonstandard GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace GeometricLie
variable {F : Type u} [Field F] {K : Type u} [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]

/-- The geometric stabilizer at the rational Lie point lies in the indicated Levi. -/
def StabilizerInLevi (K : Type u) [Field K] [Algebra F K] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (z : Space G) : Prop :=
  ∀ g : Points K G, g • (extend K G z).val = (extend K G z).val →
    g ∈ (Dynamic.centralizer χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))

/-- A geometric radical element whose inverse adjoint action gives a Galois fixed point. -/
def RadicalStep (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (z : Space G) (g : Points K G) : Prop :=
  g ∈ (Dynamic.unipotent χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) ∧ ∀ σ : K ≃ₐ[F] K,
    σ • (g⁻¹ • (extend K G z).val) = g⁻¹ • (extend K G z).val

variable {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {z : Space G}

omit [IsAffine G.X.left] in
theorem StabilizerInLevi.of_le (h : Lie.elementCentralizer G z.toMul ≤ Dynamic.centralizer χ) :
    StabilizerInLevi K χ z := by
  intro g hg
  apply h _
  exact (Lie.mem_elementCentralizer_adjoint_iff G z.toMul g).mpr hg

omit [IsAffine G.X.left] in
theorem StabilizerInLevi.conjugate (h : StabilizerInLevi K χ z) {m : rationalPoints G}
    (hm : m ∈ (Dynamic.centralizer χ).rationalPoints) : StabilizerInLevi K χ (m⁻¹ • z) := by
  let y := GaloisPoint.extend F K G (AffineWeil.sectionsCoeffEquiv F G m)
  have hy : y ∈ (Dynamic.centralizer χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) := by
    exact (Dynamic.centralizer χ).comp_mem ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (Algebra.ofId F K)).op) ((Dynamic.centralizer χ).comp_mem
        (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso F).hom hm)
  intro g hg
  rw [extend_smul, map_inv, map_inv] at hg
  have h' := h (y * g * y⁻¹) (by
    rw [mul_smul, mul_smul, hg, smul_inv_smul])
  exact ((Dynamic.centralizer χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))).mul_mem_cancel_left hy |>.mp
    (by simpa only [mul_assoc, inv_mul_cancel, mul_one] using mul_mem h' hy)

theorem RadicalStep.fixed {g : Points K G} (h : RadicalStep χ z g)
    (hs : StabilizerInLevi K χ z) : g ∈ GaloisPoint.fixedSubgroup F K G := by
  intro σ
  let g' := GaloisPoint.conjugate F K G σ g
  have hg' : g' ∈ (Dynamic.unipotent χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) :=
    (Dynamic.unipotent χ).comp_mem ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom σ.toAlgHom).op) h.1
  have hσ := h.2 σ
  rw [smul_distrib_smul, smul_inv', (extend K G z).property σ] at hσ
  have hc : g' * g⁻¹ ∈ (Dynamic.centralizer χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) := by
    apply hs
    rw [mul_smul, ← hσ]
    exact smul_inv_smul g' _
  exact mul_inv_eq_one.mp (Dynamic.eq_one_of_mem_unipotent_of_mem_centralizer χ
    (mul_mem hg' (inv_mem h.1)) hc)

variable [IsGalois F K]

/-- Scalar extension on actual rational sections. -/
def sectionMap (K : Type u) [Field K] [Algebra F K] (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints G →* Points K G :=
  (GaloisPoint.extend F K G).comp (AffineWeil.sectionsCoeffEquiv F G).toMonoidHom

omit [IsAffineHom G.X.hom] [IsGalois F K] in
theorem sectionMap_injective : Function.Injective (sectionMap (F := F) K G) :=
  (GaloisPoint.extend_injective F K G).comp (AffineWeil.sectionsCoeffEquiv F G).injective

theorem mem_unipotent_of_section {g : rationalPoints G}
    (h : sectionMap K G g ∈ (Dynamic.unipotent χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))) :
    g ∈ (Dynamic.unipotent χ).rationalPoints := by
  let i := Dynamic.Affine.unipotentHom χ
  have hr := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have : Mono i.hom.hom := hr.1
  have := LeviDescentActual.unipotentScheme_isAffineHom χ
  have : IsAffine (Dynamic.Affine.unipotentScheme χ).X.left := isAffine_of_isAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom
  rw [← hr.2] at h ⊢
  obtain ⟨n, hn⟩ := SubgroupFunctor.mem_range.mp h
  exact mem_range_of_extend_eq i g n hn

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsGalois F K] in
private theorem fixed_of_generators (P : Matrix.SpecialLinearGroup (Fin 2) F →* Points K G)
    (hu : ∀ t, P (sl2Upper t) ∈ GaloisPoint.fixedSubgroup F K G)
    (hl : ∀ t, P (sl2Lower t) ∈ GaloisPoint.fixedSubgroup F K G)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) : P g ∈ GaloisPoint.fixedSubgroup F K G := by
  refine Matrix.SL2.transvection_induction (fun x => P x ∈ GaloisPoint.fixedSubgroup F K G) ?_ ?_ g
  · intro i j hij t
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · convert hu t using 2
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection,
        Matrix.transvection, sl2Upper]
    · convert hl t using 2
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection,
        Matrix.transvection, sl2Lower]
    · exact (hij rfl).elim
  · intro x y hx hy
    rw [map_mul]
    exact mul_mem hx hy

theorem descend_root_hom {ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (P : Matrix.SpecialLinearGroup (Fin 2) F →* Points K G)
    (hs : StabilizerInLevi K χ z) (hs' : StabilizerInLevi K ψ z)
    (hu : ∀ t, RadicalStep χ z (P (sl2Upper t))) (hl : ∀ t, RadicalStep ψ z (P (sl2Lower t))) :
    ∃ p : Matrix.SpecialLinearGroup (Fin 2) F →* rationalPoints G,
      (∀ g, sectionMap K G (p g) = P g) ∧
      (∀ t, p (sl2Upper t) ∈ (Dynamic.unipotent χ).rationalPoints) ∧
      (∀ t, p (sl2Lower t) ∈ (Dynamic.unipotent ψ).rationalPoints) := by
  let f := P.codRestrict (GaloisPoint.fixedSubgroup F K G)
    (fixed_of_generators P (fun t => (hu t).fixed hs) (fun t => (hl t).fixed hs'))
  let p := (AffineWeil.sectionsCoeffEquiv F G).symm.toMonoidHom.comp
    ((GaloisPoint.algebraicFixedEquiv F K G).symm.toMonoidHom.comp f)
  have hp (g) : sectionMap K G (p g) = P g := by
    simp only [p, sectionMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    exact GaloisPoint.extend_algebraicDescend F K G (f g)
  exact ⟨p, hp, fun t => mem_unipotent_of_section (K := K) (by rw [hp]; exact (hu t).1),
    fun t => mem_unipotent_of_section (K := K) (by rw [hp]; exact (hl t).1)⟩

end GeometricLie

open LeviLatticeActual
attribute [local instance] affine_cell affine_cell_source finiteType_cell
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem RationalLie.ToralCell.stabilizerInLevi (K : Type u) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {B : IntegralModel ↥𝒪[F] F G}
    {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ B.group}
    {x : Space (B.cellLevi χ)} (A : ToralCell B χ x) :
    StabilizerInLevi K (B.genericCocharacter χ) (leviLie B χ x) := by
  obtain ⟨T, j, _, hr⟩ := A.toral
  have he : LinearMap.range (leviLie B χ).toLinearMap = weightSpace (B.genericCocharacter χ) 0 := by
    rw [leviLie, range_cellLeviHom, Gm.powerHom_apply, zero_smul]
  have hν := (Lie.range_le_elementCentralizer_iff_weightSpace_zero
    (B.genericCocharacter χ) (leviLie B χ x).toMul).mpr (he ▸ LinearMap.mem_range_self _ x)
  have ht := range_le_torusCentralizer_of_factor _ j _ (hr.factorHom_comp _ hν)
  rw [hr.2, torusCentralizer_gm_eq_dynamicCentralizer] at ht
  exact StabilizerInLevi.of_le ht

variable {Γ : Type v}
    [Group Γ] [Finite Γ] {D : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}

theorem LocalLieFamily.stabilizerInLevi (U : LocalLieFamily C e) (h : C.Integral)
    (a : Fin (C.parabolics.n + 1)) (b : RegularParameter π ρ S)
    (c : LeviClasses (U.y b)) (m : rationalPoints C.M) :
    StabilizerInLevi (SeparableClosure F) (C.torusMap (C.chartVector a))
      ((rationalAdjoint C.G).smul (rationalPoints.map C.i m)⁻¹ ((U.family.data b).point c)) := by
  have hs := (U.facePoint_cell h (C.chartVector a) (C.chart_zeros a).ge b c).stabilizerInLevi
    (SeparableClosure F)
  rw [U.facePoint_image, C.generic_modelVector] at hs
  apply hs.conjugate
  rw [← ((C.centralizer_iff _).mpr (C.chart_zeros a)).2]
  exact ⟨m, rfl⟩

end Langlands.Endoscopy.Weighted
