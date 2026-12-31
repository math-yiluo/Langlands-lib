import Langlands.Endoscopy.Weighted.FacetSplitApartmentProof
import Langlands.Endoscopy.Weighted.FacetIwahoriDirections
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphism
import Langlands.GroupScheme.Rational.RelativeWeylAbsoluteRestrictionProof
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Realizing linear Weyl actions on the split torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme GeometricLie
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {t : Transport R k} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom T.toGrp.X.hom] {a : T.toGrp ⟶ C.G}
  (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "torBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- A map out of a split torus factors as soon as its composites with all the
cocharacters do. The coordinate cocharacters split the identity. -/
private theorem factor_of_cocharacters {E₀ : Type u} [Field E₀]
    {S U : CommGroupScheme (Spec (CommRingCat.of E₀))}
    (hS : IsSplitTorus S.toGrp) (f g : S ⟶ U)
    (h : ∀ ν : cocharacterLattice S, ∃ ν₁ : cocharacterLattice S, ν₁ ≫ f = ν ≫ g) :
    ∃ e : S ⟶ S, e ≫ f = g := by
  classical
  obtain ⟨I, hI, ⟨i⟩⟩ := hS
  let _ : Fintype I := Fintype.ofFinite I
  let b := Spec (CommRingCat.of E₀)
  let E : S ≅ splitTorus.commGroupScheme b I := CommGroupScheme.isoOfGroupIso i
  choose ν₁ hν₁ using h
  refine ⟨E.hom ≫ ∑ j, splitTorus.proj b I j ≫ ν₁ (splitTorus.single b I j ≫ E.inv), ?_⟩
  calc
    _ = E.hom ≫ (∑ j, splitTorus.proj b I j ≫ splitTorus.single b I j) ≫ E.inv ≫ g := by
      simp only [Category.assoc, Preadditive.sum_comp, hν₁]
    _ = g := by rw [splitTorus.sum_proj_comp_single]; simp

/-- A geometric endomorphism which preserves the rational directions on the dual
lattice induces an endomorphism of the split subtorus over the separable closure. -/
private theorem factor_of_direction (ht : C.Realizes t) (w : D.X ≃ₗ[ℤ] D.X)
    (hw : ∀ l, t.RationalDirection l → t.RationalDirection (l.comp w.toLinearMap))
    (φ : C.p.toSplitPinning.torus ⟶ C.p.toSplitPinning.torus)
    (hφ : ∀ χ, φ ≫ C.L.weight χ = C.L.weight (w χ)) :
    ∃ e : (torBC).obj T ⟶ (torBC).obj T,
      e ≫ C.torusFactor ha hs = C.torusFactor ha hs ≫ φ := by
  apply factor_of_cocharacters (E₀ := K) (S := (torBC).obj T) (ha.1.1.baseChange _)
  intro ν
  obtain ⟨ν, rfl⟩ := (ha.1.1.cocharacterLattice_baseChange_bijective (algebraBaseMap F K) T).2 ν
  let p := latticeCopairing T (C.restrict ha hs) ν
  let l : ToralPoint D ℚ := (Int.castAddHom ℚ).toIntLinearMap ∘ₗ p
  have hl : t.RationalDirection l := by
    intro τ χ
    simp only [l, p, LinearMap.comp_apply, latticeCopairing_apply, ht.restrict_weight ha hs]
  have hp : ∀ τ χ, (p.comp w.toLinearMap) (t.weight τ χ) = (p.comp w.toLinearMap) χ :=
    fun τ χ => Int.cast_injective (α := ℚ) (hw l hl τ χ)
  obtain ⟨ψ, hψ⟩ := ht.exists_inApartment _ hp
  obtain ⟨ν₁, hν₁⟩ := hψ.exists_cocharacter ha hs
  refine ⟨cocharacterLattice.baseChange (algebraBaseMap F K) T ν₁, ?_⟩
  apply C.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing.bijective_right.injective
  apply LinearMap.ext
  intro χ
  obtain ⟨χ, rfl⟩ := C.L.weight.surjective χ
  change latticePairing _ (C.L.weight χ) (RealTorusSpace.cocharacterMapInt (C.torusFactor ha hs)
      (cocharacterLattice.baseChange (algebraBaseMap F K) T ν₁)) =
    latticePairing _ (C.L.weight χ) (RealTorusSpace.cocharacterMapInt (C.torusFactor ha hs ≫ φ)
      (cocharacterLattice.baseChange (algebraBaseMap F K) T ν))
  rw [RationalCocharacterLift.latticePairing_cocharacterMapInt_left,
    RationalCocharacterLift.latticePairing_cocharacterMapInt_left, Category.assoc, hφ,
    ← C.baseChange_restrict ha hs, ← C.baseChange_restrict ha hs,
    latticePairing_baseChange, latticePairing_baseChange]
  exact LinearMap.congr_fun hν₁ χ

/-- The automorphism on the chart torus attached to a linear Weyl element
restricts to an automorphism of the split torus. -/
private theorem automorphism_of_linearWeyl (ht : C.Realizes t) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ t.linearWeyl) (φ : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus)
    (hφ : ∀ χ, φ.inv ≫ C.L.weight χ = C.L.weight (w χ)) :
    ∃ σ : (torBC).obj T ≅ (torBC).obj T,
      σ.hom ≫ C.torusFactor ha hs = C.torusFactor ha hs ≫ φ.hom ∧
      σ.inv ≫ C.torusFactor ha hs = C.torusFactor ha hs ≫ φ.inv := by
  have hinv : ∀ χ, φ.hom ≫ C.L.weight χ = C.L.weight (w.symm χ) := by
    intro χ
    have h := hφ (w.symm χ)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [← h, Iso.hom_inv_id_assoc]
  have hw' := Transport.symm_mem_linearWeyl hw
  obtain ⟨e, he⟩ := factor_of_direction ha hs ht w.symm (fun l hl => (hw.2 l).mpr hl) φ.hom hinv
  obtain ⟨f, hf⟩ := factor_of_direction ha hs ht w (fun l hl => (hw'.2 l).mpr hl) φ.inv hφ
  have hmono : Mono (CommGroupScheme.groupHom (C.torusFactor ha hs)).hom.hom.left := by
    have : IsClosedImmersion ((BC).map a).hom.hom.left := ha.1.2.baseChange (algebraBaseMap F K)
    have h₂ : Mono (C.torusFactorHom ha hs ≫ C.torusIncl).hom.hom.left := by
      rw [C.torusFactorHom_comp ha hs]; infer_instance
    have h₃ : Mono ((C.torusFactorHom ha hs).hom.hom.left ≫ C.torusIncl.hom.hom.left) := h₂
    change Mono (C.torusFactorHom ha hs).hom.hom.left
    exact mono_of_mono _ C.torusIncl.hom.hom.left
  have cancel {p q : (torBC).obj T ⟶ (torBC).obj T}
      (h : p ≫ C.torusFactor ha hs = q ≫ C.torusFactor ha hs) : p = q :=
    groupHom_cancel (CommGroupScheme.groupHom (C.torusFactor ha hs))
      (congrArg CommGroupScheme.groupHom h)
  refine ⟨⟨e, f, cancel ?_, cancel ?_⟩, he, hf⟩
  · rw [Category.assoc, hf, ← Category.assoc, he, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, he, ← Category.assoc, hf, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- Realize a Weyl element of the chart root system by a geometric point of the chart
normalizer with the specified action on all characters. -/
private theorem geometric_normalizer (C : Chart R P) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ leviWeyl D R) :
    ∃ (m : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((BC).obj C.G).X)
      (φ : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus),
      IsNormalizingPoint C.torusIncl m φ ∧ ∀ χ, φ.inv ≫ C.L.weight χ = C.L.weight (w χ) := by
  have hmem : C.L.conjugate w ∈ (leviWeyl D R).map C.L.conjugate := ⟨w, hw, rfl⟩
  rw [C.L.weyl_image] at hmem
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨n, φ, hn, hφ⟩ := exists_isNormalizingPoint C.p.toSplitPinning u.val u.property
  let g := sectionOver K C.g
  refine ⟨g * (n * g⁻¹), φ, ?_, fun χ => ?_⟩
  · unfold IsNormalizingPoint at hn ⊢
    unfold torusIncl
    rw [innerIso_mul_hom, innerIso_mul_hom, innerIso_inv_hom]
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hn, Category.assoc]
  · change characterAut φ (C.L.weight χ) = _
    rw [hφ, ← C.L.conjugate_apply, ← hu]
    rfl

/-- Each linear Weyl action on the invariant directions lifts to a rational point
normalizing the maximal split torus, with the indicated action on restricted characters. -/
theorem exists_normalizer_of_linearWeyl (ht : C.Realizes t) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ t.linearWeyl) [Mono a.hom.hom.left] :
    ∃ n : normalizerPoints a, ∀ χ, C.restrict ha hs (w χ) = weylAction a n (C.restrict ha hs χ) := by
  obtain ⟨m, φ, hm, hφ⟩ := C.geometric_normalizer hw.1
  obtain ⟨σ, hσ, hσ'⟩ := automorphism_of_linearWeyl ha hs ht hw φ hφ
  have hp : IsNormalizingPoint ((BC).map a) m σ := by
    have h : (BC).map a = CommGroupScheme.groupHom (C.torusFactor ha hs) ≫ C.torusIncl :=
      (C.torusFactorHom_comp ha hs).symm
    unfold IsNormalizingPoint at hm ⊢
    rw [h, Category.assoc, hm, ← Category.assoc]
    change CommGroupScheme.groupHom (C.torusFactor ha hs ≫ φ.hom) ≫ C.torusIncl = _
    rw [← hσ]
    exact Category.assoc _ _ _
  obtain ⟨n, τ, hn, hτ⟩ := exists_isNormalizingPoint_baseChange_mapIso C.redG ha hp
  let n' : normalizerPoints a := ⟨n, τ, hn⟩
  refine ⟨n', fun χ => ?_⟩
  rw [weylAction_eq a (n := n') hn]
  apply characterLattice.baseChange_injective (algebraBaseMap F K) T
  rw [characterLattice.baseChange_precomp, C.baseChange_restrict, C.baseChange_restrict]
  change C.torusFactor ha hs ≫ C.L.weight (w χ) = ((torBC).mapIso τ).inv ≫ _
  rw [hτ, ← hφ, ← Category.assoc, ← hσ', Category.assoc]

/-- Every rational normalizer has an absolute Weyl representative preserving the
relative directions in both directions. -/
theorem exists_linearWeyl_of_normalizer (ht : C.Realizes t) [Mono a.hom.hom.left]
    (n : normalizerPoints a) :
    ∃ w ∈ t.linearWeyl, ∀ χ, C.restrict ha hs (w χ) = weylAction a n (C.restrict ha hs χ) := by
  obtain ⟨w, hw, h⟩ := C.exists_leviWeyl_restrict ha hs (isNormalizingPoint_normalizingAut a n)
  have h' : ∀ χ, C.restrict ha hs (w χ) = weylAction a n (C.restrict ha hs χ) := h
  refine ⟨w, ⟨hw, fun l => ⟨fun hl τ χ => ?_, fun hl τ χ => ?_⟩⟩, h'⟩
  · have he : C.restrict ha hs (w (t.weight τ χ)) = C.restrict ha hs (w χ) := by
      rw [h', h', ht.restrict_weight ha hs]
    have hl' := (ht.restrict_eq_iff ha hs _ _).mp he _ hl
    simpa only [toralMotion_apply, LinearEquiv.symm_apply_apply] using hl'
  · have he : C.restrict ha hs (w.symm (t.weight τ χ)) = C.restrict ha hs (w.symm χ) := by
      apply (weylAction a n).injective
      rw [← h', ← h', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        ht.restrict_weight ha hs]
    exact (ht.restrict_eq_iff ha hs _ _).mp he _ hl

end Langlands.Endoscopy.Weighted.Facet.Chart
