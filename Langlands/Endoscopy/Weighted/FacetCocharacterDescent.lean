import Langlands.GroupScheme.CocharacterAffineTransport
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterWeights

/-! # Descent of apartment cocharacters by their values on units -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CocharacterDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "kF" => Spec (CommRingCat.of F)
local notation "kK" => Spec (CommRingCat.of K)
local notation "bF" => algebraBaseMap F K
local notation "GK" => Functor.obj (GroupScheme.baseChange bF) G

/-- The value of a geometric cocharacter in the group over the original
field, with the source unit expressed as an affine point. -/
def value (χ : (Gm kK).toGrp ⟶ GK) (u : Kˣ) : Lie.AffinePoints G K :=
  Lie.affineBaseChangeEquiv F K G K
    ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm u ≫ χ.hom.hom)

theorem value_eq (χ : (Gm kK).toGrp ⟶ GK) (u : Kˣ) :
    value χ u = G.affineCocharacterValue χ u := by
  let x := (Gm.affinePointsEquiv (𝟙 kK)).symm u
  have he : AffineWeil.sectionsCoeffEquiv K (Gm kK).toGrp x =
      (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm u := by
    apply (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).injective
    rw [MulEquiv.apply_symm_apply]
    have hx := Gm.affinePointsEquiv_naturality_of_left (𝟙 (CommRingCat.of K))
      (ringTestSelfIso K).hom (by rw [Spec.map_id]; rfl) x
    refine hx.trans ?_
    dsimp only [x]
    rw [MulEquiv.apply_symm_apply]
    rfl
  apply Over.OverMorphism.ext
  rw [value, Lie.affineBaseChangeEquiv_left, ← he, Over.comp_left,
    AffineWeil.sectionsCoeffEquiv_left, affineCocharacterValue_left]

theorem value_baseChange (ν : (Gm kF).toGrp ⟶ G) (u : Kˣ) :
    value ((Gm.baseChangeIso bF).inv ≫ (GroupScheme.baseChange bF).map ν) u =
      (Gm.algebraPointsEquiv (R := CommRingCat.of F) K).symm u ≫ ν.hom.hom := by
  rw [value, Grp.comp_hom_hom, ← Category.assoc, Lie.affineBaseChangeEquiv_target]
  congr 1
  apply (Gm.algebraPointsEquiv (R := CommRingCat.of F) K).injective
  rw [MulEquiv.apply_symm_apply]
  let x := (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm u
  let q := Units.mapEquiv
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  change q (Gm.pointsEquiv kF _ ((Lie.affineBaseTestIso F K K).inv ≫
    baseChangePointsEquiv bF (Gm kF).toGrp _ (x ≫ (Gm.baseChangeIso bF).inv.hom.hom))) = _
  rw [Gm.pointsEquiv_naturality, ← Gm.baseChangeUnitsEquiv_apply,
    Gm.baseChangeUnitsEquiv_baseChangeIso_inv]
  simp [Lie.affineBaseTestIso]
  exact (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).apply_symm_apply u

variable [IsAffineHom G.X.hom]

theorem ext_value [Infinite K] {χ ψ : (Gm kK).toGrp ⟶ GK}
    (h : ∀ u : Kˣ, value χ u = value ψ u) : χ = ψ := by
  have : IsAffineHom (GK).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom bF)
    infer_instance
  have : IsAffine (GK).X.left := isAffine_of_isAffineHom (GK).X.hom
  apply Grp.hom_ext
  apply isSplitTorus_gm.hom_ext_kpoints
  intro x
  apply (baseChangeBasePointsEquiv bF G).injective
  have he := h (Gm.affinePointsEquiv (𝟙 kK) x)
  rw [value_eq, value_eq, affineCocharacterValue, affineCocharacterValue,
    MulEquiv.symm_apply_apply] at he
  exact he

private theorem gm_comparison (σ : K ≃ₐ[F] K) :
    let a := galoisBaseMap F K σ
    let ha := galoisBaseMap_over F K σ
    (GroupScheme.baseChange a).map (Gm.baseChangeIso bF).hom ≫ (Gm.baseChangeIso a).hom =
      (descentBaseChangeIso bF a ha (Gm kF).toGrp).hom ≫ (Gm.baseChangeIso bF).hom := by
  let c : rationalCharacters (Gm kF).toGrp := Additive.ofMul (𝟙 _)
  have hc := rationalCharacters.transportCharacter_baseChange bF (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) c
  rw [rationalCharacters.baseChange_toMul] at hc
  change transportCharacter bF (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      (Gm kF).toGrp ((GroupScheme.baseChange bF).map (𝟙 _) ≫ (Gm.baseChangeIso bF).hom) =
    (GroupScheme.baseChange bF).map (𝟙 _) ≫ (Gm.baseChangeIso bF).hom at hc
  simp only [(GroupScheme.baseChange bF).map_id, Category.id_comp] at hc
  rwa [transportCharacter, Iso.inv_comp_eq] at hc

/-- Galois equivariance on extension-field units suffices for descent to a
rational cocharacter with the given values. -/
theorem exists_of_equivariant [Infinite K] [IsGalois F K] (χ : (Gm kK).toGrp ⟶ GK)
    (hχ : ∀ (σ : K ≃ₐ[F] K) (u : Kˣ),
      G.affinePointAut σ (value χ (Units.map σ.symm.toMonoidHom u)) = value χ u) :
    ∃ ν : (Gm kF).toGrp ⟶ G, ∀ u : Kˣ,
      (Gm.algebraPointsEquiv (R := CommRingCat.of F) K).symm u ≫ ν.hom.hom = value χ u := by
  let M := (Gm kF).toGrp
  have : IsAffineHom M.X.hom := isSplitTorus_gm.isAffineHom
  let f : (GroupScheme.baseChange bF).obj M ⟶ GK := (Gm.baseChangeIso bF).hom ≫ χ
  obtain ⟨ν, hν⟩ := Descent.GaloisHom.exists_hom (k := F) (L := K) f (fun σ => by
    let a := galoisBaseMap F K σ
    let ha := galoisBaseMap_over F K σ
    have he : transportCocharacter bF a ha G χ = χ := by
      apply ext_value
      intro u
      rw [value_eq, value_eq]
      exact (G.affineCocharacterValue_transport σ χ ha u).trans
        (by simpa only [value_eq] using hχ σ u)
    rw [transportCocharacter, Iso.inv_comp_eq] at he
    dsimp only [f]
    rw [Functor.map_comp, Category.assoc, he, ← Category.assoc, gm_comparison σ, Category.assoc])
  refine ⟨ν, fun u => ?_⟩
  rw [← value_baseChange ν u, hν]
  dsimp only [f]
  rw [Iso.inv_hom_id_assoc]

end Langlands.Endoscopy.Weighted.Facet.CocharacterDescent
