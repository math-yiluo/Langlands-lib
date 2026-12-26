import Langlands.Endoscopy.Weighted.FiniteToralDiagonal
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof
import Langlands.GroupScheme.ComponentGaloisContinuityProof

/-! # Rational transport with a split torus centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.GaloisPointComparison GeometricLie RationalLie PrimeDescent
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

namespace RationalLie
variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The whole scheme centralizer is represented by a split torus. -/
def SplitCentralizer (x : Space G) : Prop :=
  ∃ (T : GroupScheme (Spec (CommRingCat.of F))) (j : T ⟶ G),
    IsSplitTorus T ∧ (Lie.elementCentralizer G x.toMul).IsRepresentedBy j

variable [LocallyOfFiniteType G.X.hom]

/-- Geometric conjugacy descends when the source has split torus centralizer. -/
theorem SplitCentralizer.descend {x y : Space G} (h : SplitCentralizer x)
    (g : Points K G) (hg : g • (GeometricLie.extend K G x).val = (GeometricLie.extend K G y).val) :
    ∃ a : rationalPoints G, a • x = y := by
  obtain ⟨T, j, hs, hr⟩ := h
  let : Mono j.hom.hom := hr.1
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine T.X.left := by
    let : IsAffineHom T.X.hom := hs.isAffineHom
    exact isAffine_of_isAffineHom T.X.hom
  let i := T.affinePointsTarget j (CommAlgCat.of F K)
  have hi : Function.Injective i := fun _ _ he => (cancel_mono j.hom.hom).mp he
  have heq (σ : K ≃ₐ[F] K) (a : Points K T) :
      i (GaloisPoint.conjugate F K T σ a) = GaloisPoint.conjugate F K G σ (i a) := by
    simp only [i, GaloisPoint.conjugate, affinePointMap_apply, affinePointsTarget_apply,
      Category.assoc]
  have hstab (u : Points K G) : u ∈ i.range ↔
      u • (GeometricLie.extend K G x).val = (GeometricLie.extend K G x).val := by
    change u ∈ (SubgroupFunctor.range j).carrier _ ↔ _
    rw [hr.2]
    exact Lie.mem_elementCentralizer_adjoint_iff G x.toMul u
  have hdef (σ : K ≃ₐ[F] K) : g⁻¹ * GaloisPoint.conjugate F K G σ g ∈ i.range := by
    apply (hstab _).mpr
    change (g⁻¹ * (σ • g)) • _ = _
    rw [mul_smul, inv_smul_eq_iff, hg]
    simpa only [smul_distrib_smul, (GeometricLie.extend K G x).property σ,
      (GeometricLie.extend K G y).property σ] using congrArg (σ • ·) hg
  choose c hc using fun σ => MonoidHom.mem_range.mp (hdef σ)
  have hmul (σ τ : K ≃ₐ[F] K) : c (σ * τ) = c σ * GaloisPoint.conjugate F K T σ (c τ) := by
    apply hi
    rw [map_mul, heq, hc, hc, hc, GaloisPoint.conjugate_mul, map_mul, map_inv]
    group
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : PUnit.{u+1} => GaloisPoint.coordinates F G K g)
  have htriv (σ : K ≃ₐ[F] K) (hσ : σ ∈ E.fixingSubgroup) : c σ = 1 := by
    have hσg : GaloisPoint.conjugate F K G σ g = g := by
      apply (GaloisPoint.coordinates F G K).injective
      ext a
      rw [GaloisPoint.coordinates_conjugate]
      exact DFunLike.congr_fun (hfix σ hσ PUnit.unit) a
    exact hi (by rw [hc, hσg, inv_mul_cancel, map_one])
  obtain ⟨t, ht⟩ := TorusH1.split_coboundary_of_finite T hs c hmul ⟨E, hE, htriv⟩
  have hfixed : g * (i t)⁻¹ ∈ GaloisPoint.fixedSubgroup F K G := by
    intro σ
    have e := hc σ
    rw [ht, map_mul, map_inv, heq, eq_inv_mul_iff_mul_eq] at e
    rw [map_mul, map_inv, ← e]
    group
  obtain ⟨a, ha⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K G _).mpr hfixed
  refine ⟨(AffineWeil.sectionsCoeffEquiv F G).symm a, ?_⟩
  apply Lie.lieKernelMapLinear_base_injective F K G
  change (GeometricLie.extend K G (_ • x)).val = (GeometricLie.extend K G y).val
  rw [GeometricLie.extend_smul, MulEquiv.apply_symm_apply, ha, mul_smul,
    (hstab _).mp (i.range.inv_mem (show i t ∈ i.range from ⟨t, rfl⟩)), hg]
end RationalLie

namespace LocalLevi
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {Z : ToralPoint D (SeparableClosure F)}
    {x y : Space C.M}
local notation "Ω" => SeparableClosure F
private local instance affine {K : Type u} [Field K] [Algebra F K] :
    IsAffineHom (baseChanged F K C.M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F K)))
private local instance finiteType {K : Type u} [Field K] [Algebra F K] :
    LocallyOfFiniteType (baseChanged F K C.M).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd C.M.X.hom (baseMap F K)))

private theorem diagonalizer_of_geometric {E : Type u} [Field E] [Algebra F E]
    [Algebra E Ω] [IsScalarTower F E Ω] [IsGalois E Ω]
    (hs : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj C.P.torus.toGrp))
    (g : rationalPoints (baseChanged F E C.M)) (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hr : ToralRegular Z) (hy : GeometricConjugate x y) :
    ∃ w : rationalPoints (baseChanged F E C.M), C.Diagonalizes y Z (towerPoint Ω C.M w) := by
  obtain ⟨a, ha⟩ := hy
  let M := baseChanged F E C.M
  let z : Space (baseChanged F E C.M) := g • RationalLie.extend E x
  have hc : SplitCentralizer z := ⟨_,
    (GroupScheme.baseChange (algebraBaseMap F E)).map C.P.inclusion, hs, hg.centralizer hr⟩
  let f := Lie.affineBaseChangeEquiv F E C.M Ω
  let m := towerPoint Ω C.M g
  let b := f.symm (a * m⁻¹)
  have h : b • (GeometricLie.extend Ω M z).val =
      (GeometricLie.extend Ω M (RationalLie.extend E y)).val := by
    apply (Lie.kernelBaseChangeLinearEquiv F E C.M Ω).injective
    change Lie.kernelBaseChangeLinearEquiv F E C.M Ω (adjoint M Ω b _) = _
    have h1 := towerPoint_smul (F := F) (E := E) (K := Ω) 1 y
    rw [one_smul, map_one, one_smul] at h1
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, towerPoint_smul g x, h1]
    change f b • (m • (GeometricLie.extend Ω C.M x).val) = _
    rw [show f b = a * m⁻¹ from f.apply_symm_apply _, mul_smul, inv_smul_smul, ha]
  obtain ⟨w, hw⟩ := hc.descend b h
  refine ⟨w⁻¹, diagonalizes_iff.mpr ?_⟩
  change towerPoint Ω C.M w⁻¹ • (GeometricLie.extend Ω C.M y).val = _
  rw [← towerPoint_smul, ← hw, inv_smul_smul]
  exact (towerPoint_smul (K := Ω) g x).trans (diagonalizes_iff.mp hg)

/-- One splitting stage works throughout the geometric orbit. -/
theorem FiniteDiagonalization.of_geometric (hd : C.FiniteDiagonalization x Z)
    (hr : ToralRegular Z) (hy : GeometricConjugate x y) : C.FiniteDiagonalization y Z := by
  obtain ⟨P, hs, g, hg⟩ := hd
  exact ⟨P, hs, diagonalizer_of_geometric hs g hg hr hy⟩

end LocalLevi
end Langlands.Endoscopy.Weighted
