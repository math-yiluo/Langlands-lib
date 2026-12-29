import Langlands.Endoscopy.Weighted.PairPositions
import Langlands.Endoscopy.Weighted.SingleRootDefect
import Langlands.Endoscopy.Weighted.GeometricIntegralPoint
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof
import Langlands.GroupScheme.Rational.TorusConjugatorGaloisCocycle

/-! # The normalizer action of the diagonalization defect -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open GroupScheme.GaloisPointComparison GroupScheme.StarActionIndependence
open Ngo Ngo.Nonstandard LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie Classical
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 13000

variable {F : Type u} [Field F]
local notation "Ω" => SeparableClosure F
local notation "B" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace GeometricLie
variable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ M}
    (P : GaloisPinningData F (SeparableClosure F) M)
    {m : Points (SeparableClosure F) M}

open private GeometricLie.overField_eq from Langlands.Endoscopy.Weighted.GeometricIntegralPoint

omit [IsAffineHom M.X.hom] in
private theorem section_conj {E : Type u} [Field E] [Algebra F E] (σ : Gal(E/F)) (m : Points E M) :
    sectionOver E (m * (σ • m)⁻¹) = sectionOver E m * (sectionOver E (σ • m))⁻¹ := by
  change (overField E M).symm _ = (overField E M).symm m *
    ((overField E M).symm (σ • m))⁻¹
  rw [map_mul, map_inv]

omit [IsAffineHom M.X.hom] in
private theorem gal_eq {E : Type u} [Field E] [Algebra F E]
    (σ : Gal(E/F)) (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F E)).obj M))
    {t : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F E)).obj M)}
    (h : t = rationalConjugate F E M σ g) :
    t = baseChangeBasePoint (galoisBaseMap F E σ)
      ((GroupScheme.baseChange (algebraBaseMap F E)).obj M) g ≫
      (descentBaseChangeIso (algebraBaseMap F E) (galoisBaseMap F E σ) (galoisBaseMap_over F E σ) M).hom.hom.hom :=
  h.trans (rationalConjugate_eq_baseChange_descent F E (G := M) σ g)

omit [IsAffineHom M.X.hom] in
private theorem section_gal {E : Type u} [Field E] [Algebra F E] (σ : Gal(E/F)) (m : Points E M) :
    sectionOver E (σ • m) = baseChangeBasePoint (galoisBaseMap F E σ)
      ((GroupScheme.baseChange (algebraBaseMap F E)).obj M) (sectionOver E m) ≫
      (descentBaseChangeIso (algebraBaseMap F E) (galoisBaseMap F E σ)
        (galoisBaseMap_over F E σ) M).hom.hom.hom := by
  refine gal_eq (M := M) σ (sectionOver E m) ?_
  change (overField E M).symm _ = rationalConjugate F E M σ ((overField E M).symm m)
  apply (baseChangeCoeffEquiv F E M).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, ← GeometricLie.overField_eq, ← GeometricLie.overField_eq,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl

section Descent
variable {Y X : Scheme.{u}} (b : X ⟶ Y) (a : X ⟶ X) (ha : a ≫ b = b)
    {U V : CommGroupScheme Y} {G : GroupScheme Y} (i : U.toGrp ⟶ G) (k : V.toGrp ⟶ G)
local notation "BC" => GroupScheme.baseChange b
local notation "CC" => CommGroupScheme.baseChange b

private theorem chart_defect {c : (CC).obj V ≅ (CC).obj U}
    {g n : Over.mk (𝟙 X) ⟶ ((BC).obj G).X}
    (hg : IsConjugatingPoint (C := (CC).obj V) (C' := (CC).obj U)
      ((BC).map k) ((BC).map i) g c)
    (hn : n = baseChangeBasePoint a ((BC).obj G) g ≫
      (descentBaseChangeIso b a ha G).hom.hom.hom) :
    ∃ d : (CC).obj U ≅ (CC).obj V,
      IsConjugatingPoint (C := (CC).obj U) (C' := (CC).obj V)
        ((BC).map i) ((BC).map k) n⁻¹ d ∧
      ∀ χ : characterLattice ((CC).obj U),
        d.inv ≫ characterLattice.transport b a ha U χ =
          characterLattice.transport b a ha V (c.hom ≫ χ) := by
  refine ⟨_, (hg.baseChange_descent_of_eq b a ha k i hn).inv, fun χ => ?_⟩
  have he := descentTransport_inv_comp (T := U) (T' := V) b a ha c.symm χ
  simpa only [Iso.symm_inv, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc] using he

private theorem chart_normalizes {c : (CC).obj V ≅ (CC).obj U}
    {g n t : Over.mk (𝟙 X) ⟶ ((BC).obj G).X}
    (hg : IsConjugatingPoint (C := (CC).obj V) (C' := (CC).obj U)
      ((BC).map k) ((BC).map i) g c)
    (hn : n = baseChangeBasePoint a ((BC).obj G) g ≫
      (descentBaseChangeIso b a ha G).hom.hom.hom) (ht : t = g * n⁻¹) :
    ∃ τ : (CC).obj U ≅ (CC).obj U,
      IsConjugatingPoint (C := (CC).obj U) (C' := (CC).obj U)
        ((BC).map i) ((BC).map i) t τ ∧
      ∀ χ : characterLattice ((CC).obj U), characterLattice.transport b a ha V (c.hom ≫ χ) =
        c.hom ≫ τ.inv ≫ characterLattice.transport b a ha U χ := by
  obtain ⟨d, hd, hχ⟩ := chart_defect b a ha i k hg hn
  refine ⟨_, (hd.mul hg).of_point_eq ht, fun χ => ?_⟩
  rw [Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc, hχ]

end Descent

section Extension
variable {E : Type u} [Field E] [Algebra F E]
local notation "CE" => CommGroupScheme.baseChange (algebraBaseMap F E)
local notation "BE" => GroupScheme.baseChange (algebraBaseMap F E)

omit [IsAffineHom M.X.hom] in
private theorem point_conj_generic
    {U : CommGroupScheme (Spec (CommRingCat.of F))} {i : U.toGrp ⟶ M} {m : Points E M}
    {c : (CE).obj T ≅ (CE).obj U}
    (hc : ConjugatesTori E j i m c) (σ : Gal(E/F)) :
    ∃ τ : (CE).obj U ≅ (CE).obj U,
      IsConjugatingPoint (C := (CE).obj U) (C' := (CE).obj U)
        ((BE).map i) ((BE).map i) (sectionOver E (m * (σ • m)⁻¹)) τ ∧
      ∀ χ : characterLattice ((CE).obj U),
        characterLattice.galoisRepresentation F E T σ (c.hom ≫ χ) =
          c.hom ≫ τ.inv ≫ characterLattice.galoisRepresentation F E U σ χ := by
  have hg : IsConjugatingPoint (C := (CE).obj T) (C' := (CE).obj U)
      ((BE).map j) ((BE).map i) (sectionOver E m) c := Eq.symm hc
  exact chart_normalizes (algebraBaseMap F E) (galoisBaseMap F E σ)
    (galoisBaseMap_over F E σ) i j hg
    (section_gal σ m) (section_conj σ m)

end Extension

theorem ConjugatesTori.defect {c : (CB).obj T ≅ (CB).obj P.torus}
    (hc : ConjugatesTori Ω j P.inclusion m c) (σ : Gal(Ω/F)) :
    ∃ τ : (CB).obj P.torus ≅ (CB).obj P.torus,
      IsConjugatingPoint (C := (CB).obj P.torus) (C' := (CB).obj P.torus)
        ((B).map P.inclusion) ((B).map P.inclusion) (sectionOver Ω (m * (σ • m)⁻¹)) τ ∧
      ∀ χ : geometricCharacters P.torus,
        characterLattice.galoisRepresentation F Ω T σ (c.hom ≫ χ) =
          c.hom ≫ τ.inv ≫ characterLattice.galoisRepresentation F Ω P.torus σ χ :=
  point_conj_generic (E := Ω) (M := M) (U := P.torus) (i := P.inclusion) hc σ

end GeometricLie

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {Z : ToralPoint D (SeparableClosure F)}
local notation "pin" => C.P.toSplitPinning

namespace LocalLevi

/-- Normalizer and Weyl action attached to a single Galois element at a diagonalizer. -/
structure DefectAction (C : LocalLevi π ρ S) (Z : ToralPoint D (SeparableClosure F))
    (m : Points Ω C.M) (σ : Gal(Ω/F)) where
  iso : C.P.toSplitPinning.torus ≅ C.P.toSplitPinning.torus
  normalizes : IsNormalizingPoint C.P.toSplitPinning.inclusion
    (sectionOver Ω (m * (σ • m)⁻¹)) iso
  weyl : C.P.toSplitPinning.rootDatum.weylGroup
  weight : ∀ χ, weyl.val.weightMap χ = iso.inv ≫ χ
  value : ∀ x, Z (C.L.weight.symm (iso.inv ≫
    characterLattice.galoisRepresentation F Ω C.P.torus σ (C.L.weight x))) = σ (Z x)

theorem Diagonalizes.defectAction {x : RationalLie.Space C.M} {m : Points Ω C.M}
    (h : C.Diagonalizes x Z m) (hreg : ToralRegular Z) (σ : Gal(Ω/F)) :
    Nonempty (C.DefectAction Z m σ) := by
  obtain ⟨T, j, -, -, c, hc, hv⟩ := h.chart hreg
  obtain ⟨τ, hn', he⟩ := ConjugatesTori.defect C.P hc σ
  have hn := isNormalizingPoint_of_isConjugatingPoint C.P hn'
  obtain ⟨w, hw, hwχ⟩ := exists_weyl_of_isNormalizingPoint pin hn
  refine ⟨⟨τ, hn, ⟨w, hw⟩, hwχ, fun y => ?_⟩⟩
  let e := C.L.weight.trans (chartPullback c)
  have hey : latticeAction e σ y = C.L.weight.symm
      (τ.inv ≫ characterLattice.galoisRepresentation F Ω C.P.torus σ (C.L.weight y)) := by
    apply e.injective
    change e (e.symm (characterLattice.galoisRepresentation F Ω T σ (e y))) = _
    rw [LinearEquiv.apply_symm_apply]
    change characterLattice.galoisRepresentation F Ω T σ (c.hom ≫ C.L.weight y) =
      c.hom ≫ C.L.weight (C.L.weight.symm _)
    rw [LinearEquiv.apply_symm_apply, he]
  rw [← hey]
  exact (hv σ).2 y

namespace DefectAction
variable {m : Points (SeparableClosure F) C.M} {σ : Gal(SeparableClosure F/F)}
    (W : C.DefectAction Z m σ)

theorem root_weight (a : (pin).rootIndex) : W.iso.inv ≫
    characterLattice.galoisRepresentation F Ω C.P.torus σ ((pin).rootDatum.root a) =
      (pin).rootDatum.root (C.correctedPermutation σ W.weyl a) := by
  rw [← W.weight, ← galoisAction_weightMap_apply C.P, (C.P.galoisAction σ).root_weightMap_apply,
    W.weyl.val.root_weightMap_apply]
  rfl

theorem root_value (a : (pin).rootIndex) :
    Z (D.datum.root (C.L.index (C.correctedPermutation σ W.weyl a)).val) =
      σ (Z (D.datum.root (C.L.index a).val)) := by
  have h := W.value (D.datum.root (C.L.index a).val)
  rw [C.L.root, W.root_weight, ← C.L.root, LinearEquiv.symm_apply_apply] at h
  exact h

open private LocalLevi.opposite_value from Langlands.Endoscopy.Weighted.SingleRootDefect

theorem exceptional_image {z : RegularCartan (pin)} {a : (pin).rootIndex} {x : Ω}
    (he : z.x = C.L.coordinates Z) (ha : C.PositiveException z x a) :
    C.correctedPermutation σ W.weyl a =
      if σ (z.value a : Ω) = (z.value a : Ω) then a else (pin).rootDatum.reflectionPerm a a := by
  let j := C.correctedPermutation σ W.weyl a
  have hv (l : (pin).rootIndex) : (z.value l : Ω) = Z (D.datum.root (C.L.index l)) := by
    change z.x (toralLinear Ω ((pin).rootDatum.root l)) = _
    rw [he, ← C.L.root, C.L.coordinates_apply]
  have hj : (z.value j : Ω) = σ (z.value a : Ω) := by
    rw [hv, hv, W.root_value]
  have hpair : j = a ∨ j = (pin).rootDatum.reflectionPerm a a := by
    by_contra! hn
    have hu := ha.unit j hn.1 hn.2
    rw [hj, LocalField.algebraicExtensionAddValuation_invariant] at hu
    exact ha.exceptional hu
  rcases hpair with h | h
  · rw [h] at hj
    exact h.trans (ite_eq_left hj.symm).symm
  · rw [h, LocalLevi.opposite_value he] at hj
    refine h.trans (ite_eq_right ?_).symm
    intro hf
    rw [hf] at hj
    exact (mul_ne_zero (PinnedOrbit.two_ne_zero C.weylM a) (z.value a).ne_zero)
      (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hj)

end DefectAction
end LocalLevi
end Langlands.Endoscopy.Weighted
