import Langlands.GroupScheme.Absolute.DynamicParabolicRecognition
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusProof
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting

/-! # Comparing optimal cocharacters in a common maximal torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.GroupScheme

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)

/-- Every cocharacter can be conjugated into a maximal split torus of the
ambient group that factors through its dynamic parabolic. The conjugating
point is in the dynamic parabolic. -/
theorem exists_conjugate_cocharacter_in_parabolic_torus [IsAffine G.X.left]
    (hG : IsConnectedReductive G)
    (χ : (Gm S).toGrp ⟶ G)
    {T : CommGroupScheme S} {i : T.toGrp ⟶ G} (hi : IsMaximalSplitTorus i)
    (f : T.toGrp ⟶ Dynamic.Affine.parabolicScheme χ)
    (hf : f ≫ Dynamic.Affine.parabolicHom χ = i) :
    ∃ p ∈ (Dynamic.parabolic χ).carrier Point, ∃ ν : cocharacterLattice T,
      χ ≫ (G.innerIso p).hom = CommGroupScheme.groupHom ν ≫ i := by
  let P := Dynamic.Affine.parabolicScheme χ
  let j : P ⟶ G := Dynamic.Affine.parabolicHom χ
  have hP : (Dynamic.parabolic χ).IsRepresentedBy j := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hjc : IsClosedSubgroup j := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : Smooth P.X.hom := (dynamicSmooth k G χ P j).1 hP
  let : ConnectedSpace P.X.left := ((dynamicConnected k G χ P j).2 inferInstance).1 hP
  let : IsClosedImmersion j.hom.hom.left := hjc
  let : IsAffineHom P.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have hif : IsMaximalSplitTorus (f ≫ j) := by
    change IsMaximalSplitTorus (f ≫ Dynamic.Affine.parabolicHom χ)
    rwa [hf]
  have hfmax : IsMaximalSplitTorus f := IsMaximalSplitTorus.of_comp hjc hif
  let χP := hP.factorHom χ (Dynamic.range_le_parabolic χ)
  obtain ⟨p, ν, hν⟩ := exists_innerIso_comp_eq_cocharacter
    smoothMaximalSplitTorusConjugacy hfmax χP
  refine ⟨p ≫ j.hom.hom, ?_, ν, ?_⟩
  · rw [← hP.2]
    exact ⟨p, rfl⟩
  · have hχP : χP ≫ j = χ := hP.factorHom_comp χ (Dynamic.range_le_parabolic χ)
    calc
      χ ≫ (G.innerIso (p ≫ j.hom.hom)).hom =
          χP ≫ j ≫ (G.innerIso (p ≫ j.hom.hom)).hom := by rw [← Category.assoc, hχP]
      _ = (χP ≫ (P.innerIso p).hom) ≫ j := by rw [comp_innerIso_hom_comp, Category.assoc]
      _ = CommGroupScheme.groupHom ν ≫ i := by rw [hν, Category.assoc, hf]

/-- A set of cocharacters stable under conjugation by their own dynamic
parabolics has a common parabolic if its members lying in each maximal
torus have the same parabolic. -/
theorem parabolic_eq_of_common_torus_comparison [IsSepClosed k]
    (hG : IsConnectedReductive G) (Ω : Set ((Gm S).toGrp ⟶ G))
    (hstable : ∀ χ ∈ Ω, ∀ p ∈ (Dynamic.parabolic χ).carrier Point,
      χ ≫ (G.innerIso p).hom ∈ Ω)
    (hT : ∀ {T : CommGroupScheme S} (i : T.toGrp ⟶ G), IsMaximalTorus i →
      ∀ ν μ : cocharacterLattice T,
        CommGroupScheme.groupHom ν ≫ i ∈ Ω → CommGroupScheme.groupHom μ ≫ i ∈ Ω →
        Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i) =
          Dynamic.parabolic (CommGroupScheme.groupHom μ ≫ i))
    {χ ψ : (Gm S).toGrp ⟶ G} (hχ : χ ∈ Ω) (hψ : ψ ∈ Ω) :
    Dynamic.parabolic χ = Dynamic.parabolic ψ := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hpar (ζ : (Gm S).toGrp ⟶ G) :
      IsParabolicSubgroup (Dynamic.Affine.parabolicHom ζ) :=
    isParabolicSubgroup_of_range_eq_dynamicParabolic hG _
      (Dynamic.Affine.isClosedSubgroup_parabolicHom ζ) ζ
      (Dynamic.Affine.isRepresentedBy_parabolicHom ζ).2
  obtain ⟨T, i, f, f', hi, hf, hf'⟩ := parabolicIntersectionTorus k G hG
    (Dynamic.Affine.parabolicScheme χ) (Dynamic.Affine.parabolicScheme ψ)
    (Dynamic.Affine.parabolicHom χ) (Dynamic.Affine.parabolicHom ψ) (hpar χ) (hpar ψ)
  have hi' := hi.isMaximalSplitTorus (toriAreSplit_of_isSepClosed k T.toGrp hi.1)
  obtain ⟨p, hp, ν, hν⟩ := exists_conjugate_cocharacter_in_parabolic_torus hG χ hi' f hf
  obtain ⟨p', hp', μ, hμ⟩ := exists_conjugate_cocharacter_in_parabolic_torus hG ψ hi' f' hf'
  have hνΩ : CommGroupScheme.groupHom ν ≫ i ∈ Ω := hν ▸ hstable χ hχ p hp
  have hμΩ : CommGroupScheme.groupHom μ ≫ i ∈ Ω := hμ ▸ hstable ψ hψ p' hp'
  calc
    Dynamic.parabolic χ = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i) := by
      rw [← hν, DynamicLeviConjugacy.parabolic_comp_innerIso_eq χ hp]
    _ = Dynamic.parabolic (CommGroupScheme.groupHom μ ≫ i) :=
      hT i hi ν μ hνΩ hμΩ
    _ = Dynamic.parabolic ψ := by
      rw [← hμ, DynamicLeviConjugacy.parabolic_comp_innerIso_eq ψ hp']

end Langlands.GroupScheme
