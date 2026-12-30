import Langlands.Endoscopy.Weighted.FacetSplitFixer
import Langlands.Endoscopy.Weighted.FacetSplitWeightPart
import Langlands.Endoscopy.Weighted.FacetSplitLatticeApartment
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Geometry.Building.TameDescent.TameBuildingDescentProof
import Langlands.Geometry.Building.TameDescent.GaloisActionProof
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof

/-! # Aligning the fixer by descent of a split point and its grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open ParahoricBuildingData.LieFiltrationData SplitApartment
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section Alignment

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {v : ToralPoint D ℚ} {H : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.toGrp.X.hom] {a : H.toGrp ⟶ C.G}
  {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra F l] {j : l →ₐ[F] SeparableClosure F}
  {𝔅 : KPBuildingAssignment.{u}} {e : ℕ}
  {ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l C.G C.redG)}
  {emb : 𝔅.building F C.G C.redG → 𝔅.baseChangeBuilding F l C.G C.redG}

local notation "B₀" => (𝔅.datum F C.G C.redG)
local notation "B₁" => (𝔅.datum l (baseChanged F l C.G) (isConnectedReductive_baseChanged F l C.G C.redG))

variable {hPl : (𝔅.datum l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG)).base.SatisfiesApartmentAxioms}
  {hL : (kpLieFiltration (𝔅.datum l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG)) hPl).IsAdjointCompatible}

/-- An apartment cocharacter grades all rational-depth lattices at the
split point. Multiplication by the ramification index permutes rational depths. -/
private theorem graded_of_splitBound
    (he : e ≠ 0) {y : 𝔅.baseChangeBuilding F l C.G C.redG}
    (hlat : C.SplitLatticesAt v j e hL y)
    {ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hw : C.InApartment ψ w) {n : ℕ} (c : Lie.FiniteCoordinates (baseChanged F l C.G) n) :
    Graded c (Dynamic.baseChangeCocharacter (baseMap F l) ψ) hL y := by
  intro q m Z hZ
  have hq : (q : ℝ) = (e : ℝ) * (((q / e : ℚ)) : ℝ) := by
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he
    push_cast
    field_simp
  unfold Chart.SplitLatticesAt at hlat
  rw [hq, ← hlat] at hZ ⊢
  exact hw.splitBound_weightPart_alongEmbedding j (Lie.finiteCoordinates C.G) c m hZ

/-- Align the descended point with the indicated maximal split torus.
The ground-field point is tested through the filtration at its image. -/
private theorem exists_aligned_of_splitBound
    (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points (SeparableClosure F) H.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (hP : (B₀).base.SatisfiesApartmentAxioms)
    (hsep : ∀ y z, (∀ q : ℚ, (kpLieFiltration B₁ hPl).lieFiltrationOnBuilding hL y q =
      (kpLieFiltration B₁ hPl).lieFiltrationOnBuilding hL z q) → y = z)
    (he : e ≠ 0)
    (hemb : 𝔅.IsTameDescentEmbedding F l C.G C.redG e ρ emb)
    (z : 𝔅.building F C.G C.redG)
    (hlat : C.SplitLatticesAt v j e hL (emb z)) :
    ∃ (g : rationalPoints C.G) (x : (B₀).base.Apartment) (b : H ≅ (B₀).base.S),
      CommGroupScheme.groupHom b.hom ≫ (B₀).base.i ≫ (C.G.innerIso g).hom = a ∧
        g • (B₀).base.apartmentMap x = z := by
  have : Smooth C.G.X.hom := C.redG.smooth
  have : ConnectedSpace C.G.X.left := C.redG.connectedSpace
  have : Smooth (baseChanged F l C.G).X.hom :=
    (isConnectedReductive_baseChanged F l C.G C.redG).smooth
  obtain ⟨g, f, hf⟩ := smoothMaximalSplitTorusConjugacy F C.G _ _ (B₀).base.i a
    (B₀).base.isMaximalSplitTorus ha
  let b := CommGroupScheme.isoOfGroupIso f
  have hb : (B₀).base.i ≫ (C.G.innerIso g).hom = CommGroupScheme.groupHom b.hom ≫ a := hf
  obtain ⟨ν, hν⟩ := (B₀).base.isMaximalSplitTorus.1.1.exists_genericCocharacter (B₀).base.i
  let ψ := CommGroupScheme.groupHom ν ≫ (B₀).base.i
  have hw : C.InApartment (ψ ≫ (C.G.innerIso g).hom)
      (((latticePairing H).flip (ν ≫ b.hom)).comp (C.restrict ha hs)) := by
    unfold ψ
    rw [Category.assoc, hb, ← Category.assoc]
    exact C.inApartment_restrict ha hs (ν ≫ b.hom)
  let c := Lie.finiteCoordinates (baseChanged F l C.G)
  have hz : Graded c (Dynamic.baseChangeCocharacter (baseMap F l) ψ) hL (emb (g⁻¹ • z)) := by
    rw [hemb.equivariant, map_inv, ← graded_smul_iff (rationalExtend F l C.G g), smul_inv_smul]
    have h := graded_of_splitBound he hlat hw c
    rw [Dynamic.baseChangeCocharacter_comp, baseChange_innerIso_hom,
      ← rationalExtend_eq_baseChangeBasePoint] at h
    exact h
  obtain ⟨x, hx⟩ := exists_apartmentMap_of_graded_emb hemb hP hsep hν _ hz
  refine ⟨g, x, b.symm, ?_, by rw [hx, smul_inv_smul]⟩
  change f.inv ≫ (B₀).base.i ≫ (C.G.innerIso g).hom = a
  rw [hf, Iso.inv_hom_id_assoc]

end Alignment

/-- The full chart fixer is the bounded stabilizer of a point in an
apartment for any prescribed maximal split torus in the chart torus. -/
theorem exists_aligned_fixer_of_splitLattices
    (hT : KPLieGaloisTransportStatement.{u})
    (hS : FacetTameSplitFullLatticeStatement.{i,x,y,r,u})
    (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid)
    (hU : ∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent)
    {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {W : Words I}
    {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ} {C : Chart R P}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (ht : C.Realizes t) (hv : t.Position v)
    {H : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.toGrp.X.hom]
    {a : H.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points (SeparableClosure F) H.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) :
    let Bd := 𝔅.datum F C.G C.redG
    ∃ (g : rationalPoints C.G) (x : Bd.base.Apartment) (b : H ≅ Bd.base.S),
      CommGroupScheme.groupHom b.hom ≫ Bd.base.i ≫ (C.G.innerIso g).hom = a ∧
        C.KPFixerAt Bd v x g := by
  obtain ⟨l, _, _, _, _, _, _, _, e, j, hval, he, hte, hrat⟩ := facetTameSplitField ht
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hte (dvd_zero _)
  obtain ⟨ρ, hρ⟩ := galoisBuildingAction 𝔅 hV F l hval C.G C.redG
  obtain ⟨emb, hemb⟩ := tameBuildingDescent 𝔅 hV hU F l hval e he hte C.G C.redG ρ hρ
  let Gl := baseChanged F l C.G
  have hGl : IsConnectedReductive Gl := isConnectedReductive_baseChanged F l C.G C.redG
  have hP := (hV F C.G C.redG).affineRootSystem.apartmentAxioms
  have hPl := (hV l Gl hGl).affineRootSystem.apartmentAxioms
  have hLl := kpAdjointCompatible 𝔅 hV hU l Gl hGl hPl
  have hc := kpLatticePoint 𝔅 hV hU l Gl hGl hPl hLl
  obtain ⟨y, hfixed, hy⟩ := facetTameSplitFixedPoint_of_fullLattice hT hS
    𝔅 hV hU hp hr hw ht hv l e j hval he hte hrat ρ hρ hPl hLl
  have hfix : y ∈ Set.range emb := by
    rw [hemb.range_eq]
    exact hfixed
  obtain ⟨y₀, hy₀⟩ := hfix
  rw [← hy₀] at hy
  change C.SplitLatticesAt v j e hLl (emb y₀) at hy
  obtain ⟨g, x, b, hb, hx⟩ :=
    exists_aligned_of_splitBound ha hs hP hc he0 hemb y₀ hy
  refine ⟨g, x, b, hb, ?_⟩
  intro r
  rw [hx]
  exact Chart.fixes_iff_of_splitLattices j 𝔅 hV hU hp hr hw ht hv he0 hemb hy r

end Langlands.Endoscopy.Weighted.Facet
