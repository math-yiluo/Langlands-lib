import Langlands.Endoscopy.Weighted.FacetNormalizerTransfer
import Langlands.Endoscopy.Weighted.FacetOriginModel
import Langlands.Endoscopy.Weighted.FacetApartmentRestriction
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetSplitFlat
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Torus.SplitCocharacterGeneration

/-! # Detecting the split torus normalizer on invariant directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "GmF" => Gm (Spec (CommRingCat.of F))

/-- Conjugation takes each transport-invariant integral direction in the chart
apartment to another, with the parameter of the cocharacter unchanged. -/
def ConjugatesDirections (C : Chart R P) (t : Transport R k) (g : rationalPoints C.G) : Prop :=
  ∀ l : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l (t.weight τ χ) = l χ) →
    ∃ l' : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l' (t.weight τ χ) = l' χ) ∧
      ∀ (s : Kˣ) (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K),
        (∀ χ, Lie.characterValue (C.L.weight χ) a = s ^ l χ) →
        (∀ χ, Lie.characterValue (C.L.weight χ) b = s ^ l' χ) →
        geometricPoint C.G g * C.point a * (geometricPoint C.G g)⁻¹ = C.point b

variable {C : Chart R P} {t : Transport R k} {g : rationalPoints C.G}

/-- A normalizer and its inverse preserve the same split torus. -/
theorem NormalizesSplitTorus.inv (hg : C.NormalizesSplitTorus g) :
    C.NormalizesSplitTorus g⁻¹ := by
  obtain ⟨T, hT, a, ha, hs, hn⟩ := hg
  exact ⟨T, hT, a, ha, hs, (Subgroup.normalizer _).inv_mem hn⟩

/-- An apartment cocharacter at a geometric parameter is determined by the
powers of that parameter on the chart characters. -/
private theorem InApartment.eval_of_characterValue {ψ : (GmF).toGrp ⟶ C.G} {l : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ l) (s : Kˣ) (b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (hb : ∀ χ, Lie.characterValue (C.L.weight χ) b = s ^ l χ) :
    (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F K))).hom).symm s ≫ ψ.hom.hom = C.point b := by
  obtain ⟨z, hz, hz'⟩ := hψ ((Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
    (Opposite.op (CommAlgCat.of F K))).hom).symm s)
  refine hz.trans (congrArg C.point ?_)
  apply eq_of_characterValue_eq C.p.isSplitTorus
  intro χ
  obtain ⟨ξ, rfl⟩ := C.L.weight.surjective χ
  rw [hz', hb, SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom,
    MulEquiv.apply_symm_apply]

/-- The action on a split torus takes each invariant integral direction
to another and conjugates its values at all geometric parameters. -/
theorem NormalizesSplitTorus.conjugatesDirections (hg : C.NormalizesSplitTorus g)
    (ht : C.Realizes t) : C.ConjugatesDirections t g := by
  intro l hl
  obtain ⟨T, hT, a, ha, hs, hn⟩ := hg
  have : Mono a.hom.hom.left := ha.isSplitSubtorus.mono
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨hN, -⟩ := normalizerPointsInfiniteField F C.G C.redG T a ha.isSplitSubtorus
  let n : normalizerPoints a := ⟨g, (SetLike.ext_iff.mp hN g).mpr hn⟩
  let σ := normalizingAut a n
  obtain ⟨ψ, hψ⟩ := ht.exists_inApartment l hl
  obtain ⟨ν, hν⟩ := hψ.exists_cocharacter ha hs
  let ν' : cocharacterLattice T := Additive.ofMul (ν.toMul ≫ σ.hom)
  have h₁ : C.InApartment (CommGroupScheme.groupHom ν ≫ a) l := by
    rw [← hν]
    exact C.inApartment_restrict ha hs ν
  have h₂ := C.inApartment_restrict ha hs ν'
  refine ⟨_, InApartment.weight_transport ht h₂, ?_⟩
  intro s b c hb hc
  let u : Lie.AffinePoints (GmF).toGrp K :=
    (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F K))).hom).symm s
  have he := (isNormalizingPoint_normalizingAut a n).conj_comp _
    (u ≫ (CommGroupScheme.groupHom ν).hom.hom)
  have hg' : geometricPoint C.G g = C.G.constantPoint g
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))) := by
    change Lie.affineMap C.G (Algebra.ofId F K) ((ringTestSelfIso F).hom ≫ g) = _
    rw [Lie.affineMap_apply, ← Category.assoc, comp_eq_constantPoint]
  have hcomp : CommGroupScheme.groupHom ν' =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom σ.hom := rfl
  rw [← h₁.eval_of_characterValue s b hb, ← h₂.eval_of_characterValue s c hc, hg', hcomp]
  simpa only [Grp.comp_hom_hom, Category.assoc] using he

namespace ConjugatesDirections

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G}

/-- The conjugate of a rational cocharacter value lies in the same maximal
split torus. The target cocharacter descends by invariance of its pairing. -/
theorem cocharacter_mem (hg : C.ConjugatesDirections t g) (ht : C.Realizes t)
    (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (ν : cocharacterLattice T) (x : rationalPoints (GmF).toGrp) :
    g * rationalPoints.map a (rationalPoints.map (CommGroupScheme.groupHom ν) x) * g⁻¹ ∈
      (rationalPoints.map a).range := by
  have hμ := C.inApartment_restrict ha hs ν
  obtain ⟨l', hl', he⟩ := hg _ (hμ.weight_transport ht)
  obtain ⟨ψ, hψ⟩ := ht.exists_inApartment l' hl'
  obtain ⟨f, hf⟩ := ha.exists_factor_of_commute isSplitTorus_gm ψ (hψ.commute_special ha hs)
  let u := geometricSection (GmF).toGrp x
  let s := Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
    (Opposite.op (CommAlgCat.of F K))).hom u
  obtain ⟨b, hb, hbχ⟩ := hμ u
  obtain ⟨c, hc, hcχ⟩ := hψ u
  have hconj := he s b c (fun χ => by
    rw [hbχ, SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]) (fun χ => by
    rw [hcχ, SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom])
  have e₁ : geometricSection C.G (rationalPoints.map a
      (rationalPoints.map (CommGroupScheme.groupHom ν) x)) = C.point b := by
    rw [geometricSection_map, geometricSection_map, Category.assoc]
    exact hb
  have e₂ : geometricSection C.G (rationalPoints.map a (rationalPoints.map f x)) = C.point c := by
    rw [geometricSection_map, geometricSection_map, Category.assoc]
    change u ≫ (f ≫ a).hom.hom = _
    rw [hf, hc]
  refine ⟨rationalPoints.map f x, ?_⟩
  apply (GaloisPoint.extend_injective F K C.G).comp (AffineWeil.sectionsCoeffEquiv F C.G).injective
  change geometricSection C.G (rationalPoints.map a (rationalPoints.map f x)) =
    geometricSection C.G (g * rationalPoints.map a
      (rationalPoints.map (CommGroupScheme.groupHom ν) x) * g⁻¹)
  rw [map_mul, map_mul, map_inv, e₁, e₂]
  exact hconj.symm

/-- Conjugation carries the full image of the rational points into itself. -/
theorem conjugate_mem (hg : C.ConjugatesDirections t g) (ht : C.Realizes t)
    (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    {y : rationalPoints C.G} (hy : y ∈ (rationalPoints.map a).range) :
    g * y * g⁻¹ ∈ (rationalPoints.map a).range := by
  obtain ⟨z, rfl⟩ := hy
  let H := (rationalPoints.map a).range.comap
    ((MulAut.conj g).toMonoidHom.comp (rationalPoints.map a))
  change z ∈ H
  obtain ⟨J, _, ν, hprod⟩ := ha.1.1.exists_cocharacterPoints_prod
  obtain ⟨x, rfl⟩ := hprod z
  refine Subgroup.prod_mem H fun j _ => ?_
  exact hg.cocharacter_mem ht ha hs (ν j)
    ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm (x j))

end ConjugatesDirections

/-- Normalizing the invariant directions in both directions suffices for
membership in the normalizer of the rational points of a maximal split torus. -/
theorem normalizesSplitTorus_of_directions (ht : C.Realizes t) (hm : C.MaxApartment)
    (hg : C.ConjugatesDirections t g) (hi : C.ConjugatesDirections t g⁻¹) :
    C.NormalizesSplitTorus g := by
  obtain ⟨T, hT, a, ha, hs⟩ := hm
  refine ⟨T, hT, a, ha, hs, fun y => ⟨hg.conjugate_mem ht ha hs, fun hy => ?_⟩⟩
  have h := hi.conjugate_mem ht ha hs hy
  change y ∈ (rationalPoints.map a).range
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using h

end Langlands.Endoscopy.Weighted.Facet.Chart
