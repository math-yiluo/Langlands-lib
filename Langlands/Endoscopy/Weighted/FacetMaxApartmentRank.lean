import Langlands.Endoscopy.Weighted.FacetMaxTorus
import Langlands.Endoscopy.Weighted.FacetGeometricSplitRank
import Langlands.Endoscopy.Weighted.FacetInvariantLattice
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.DiagramQuotientDescentProof

/-! # Split rank and the invariant directions of a tame chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P} {t : Transport R k}

local notation "K" => SeparableClosure F
local notation "baseF" => Spec (CommRingCat.of F)
local notation "b" => algebraBaseMap F K
local notation "β" G => Lie.affineBaseChangeEquiv F K G K

section Points

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

private theorem coeff (v : rationalPoints (baseChanged F K G)) :
    (β G) (rationalCoeffEquiv K (baseChanged F K G) v) = baseChangeCoeffEquiv F K G v := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]

private theorem extension_apply (f : baseChanged F K G ⟶ baseChanged F K H)
    (z : GeometricLie.Points K G) :
    diagramExtensionPoints f z = (β H) ((β G).symm z ≫ f.hom.hom) := by
  obtain ⟨v, rfl⟩ := (baseChangeCoeffEquiv F K G).surjective z
  change baseChangeCoeffEquiv F K H (rationalPoints.map f ((baseChangeCoeffEquiv F K G).symm
    (baseChangeCoeffEquiv F K G v))) = _
  rw [MulEquiv.symm_apply_apply, ← coeff, rationalCoeffEquiv_map, ← coeff,
    MulEquiv.symm_apply_apply]
  rfl

end Points

omit [Finite k] in
private theorem quotient (t : Transport R k) (F : Type u) [Field F] :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (q : D.X →ₗ[ℤ] characterLattice S),
      Function.Surjective q ∧ (∀ τ χ, q (t.weight τ χ) = q χ) ∧
        ∃ (I : Type u) (_ : Finite I), Nonempty (S.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) ∧
          Nat.card I = Module.finrank ℤ t.invariantDirections := by
  let I := ULift.{u} (Fin (Module.finrank ℤ t.invariantDirections))
  let S := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I
  let f := t.invariantDirections.subtype.flip
  have h : Module.finrank ℤ (LinearMap.range f) = Module.finrank ℤ (I → ℤ) := by
    rw [Module.finrank_pi, InvariantTorus.rank_eval t.invariantDirections]
    simp [I]
  let e : LinearMap.range f ≃ₗ[ℤ] characterLattice S :=
    (LinearEquiv.ofFinrankEq _ _ h).trans (splitTorus.characterLatticeEquiv F I).symm.toIntLinearEquiv
  refine ⟨S, e.toLinearMap.comp f.rangeRestrict, e.surjective.comp f.surjective_rangeRestrict,
    ?_, I, inferInstance, ⟨Iso.refl _⟩, by simp [I]⟩
  intro τ χ
  apply congrArg e
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  exact ℓ.property τ χ

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem embed (C : Chart R P) (hS : IsSplitTorus S.toGrp)
    (q : D.X →ₗ[ℤ] characterLattice S) (hq : Function.Surjective q) :
    ∃ a : (CommGroupScheme.baseChange b).obj S ⟶ C.p.toSplitPinning.torus,
      IsClosedSubgroup (CommGroupScheme.groupHom a) ∧
        ∀ χ, a ≫ C.L.weight χ = characterLattice.baseChange b S (q χ) := by
  let e : characterLattice S ≃ₗ[ℤ] characterLattice ((CommGroupScheme.baseChange b).obj S) :=
    (characterLattice.baseChangeEquiv b S hS).toIntLinearEquiv
  let φ := e.toLinearMap.comp (q.comp C.L.weight.symm.toLinearMap)
  obtain ⟨a, ha, he⟩ := InvariantTorus.exists_embedding (A := (CommGroupScheme.baseChange b).obj S)
    (hS.baseChange b) C.p.toSplitPinning.isSplitTorus φ
    (e.surjective.comp (hq.comp C.L.weight.symm.surjective))
  refine ⟨a, ha, fun χ => ?_⟩
  rw [he]
  change e (q (C.L.weight.symm (C.L.weight χ))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem descend (ht : C.Realizes t) (hS : IsSplitTorus S.toGrp)
    (q : D.X →ₗ[ℤ] characterLattice S) (hq : ∀ τ χ, q (t.weight τ χ) = q χ)
    (a : (CommGroupScheme.baseChange b).obj S ⟶ C.p.toSplitPinning.torus)
    (ha : IsClosedSubgroup (CommGroupScheme.groupHom a))
    (he : ∀ χ, a ≫ C.L.weight χ = characterLattice.baseChange b S (q χ)) :
    ∃ s : S.toGrp ⟶ C.G, IsSplitSubtorus s ∧
      ∀ z : GeometricLie.Points K S.toGrp, ∃ x, z ≫ s.hom.hom = C.point x := by
  let := hS.isAffineHom
  let := hS.smooth
  let f : baseChanged F K S.toGrp ⟶ baseChanged F K C.G := CommGroupScheme.groupHom a ≫ C.torusIncl
  let X (z : GeometricLie.Points K S.toGrp) := (β S.toGrp).symm z ≫ (CommGroupScheme.groupHom a).hom.hom
  have hx (z : GeometricLie.Points K S.toGrp) : diagramExtensionPoints f z = C.point (X z) := by
    rw [extension_apply, point_eq, show f = CommGroupScheme.groupHom a ≫ C.torusIncl from rfl, Grp.comp_hom_hom]
    exact congrArg (β C.G) (Category.assoc _ _ _).symm
  have hv (χ : D.X) (z : GeometricLie.Points K S.toGrp) :
      Lie.characterValue (C.L.weight χ) (X z) = Lie.characterValue (q χ) z := by
    have h := Lie.characterValue_baseChange F K (q χ) ((β S.toGrp).symm z)
    rw [MulEquiv.apply_symm_apply, ← he] at h
    exact (Lie.characterValue_comp a (C.L.weight χ) ((β S.toGrp).symm z)).symm.trans h
  have equiv (σ : Gal(K/F)) (z : GeometricLie.Points K S.toGrp) :
      diagramExtensionPoints f (σ • z) = σ • diagramExtensionPoints f z := by
    obtain ⟨τ,hτ⟩ := WeightImage.exists_realizedBy B σ
    obtain ⟨v, h, hχ⟩ := ht.torus τ σ hτ (X z)
    rw [hx, hx, h]
    apply congrArg C.point
    apply SplitCharacterPoint.ext_of_isSplitTorus (T := C.p.toSplitPinning.torus) C.p.isSplitTorus
    intro ψ
    obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
    obtain ⟨ξ, rfl⟩ := (t.weight τ).surjective χ
    change Lie.characterValue (C.L.weight (t.weight τ ξ)) (X (σ • z)) =
      Lie.characterValue (C.L.weight (t.weight τ ξ)) v
    apply Units.ext
    rw [← hχ, hv, hv, hq]
    exact congrArg Units.val (CoordinateWeights.characterValue_affineMap σ.toAlgHom (q ξ) z)
  obtain ⟨s, hs⟩ := DiagramQuotientDescentProof.exists_hom_of_equivariant f equiv
  refine ⟨s, ⟨hS, ?_⟩, fun z => ⟨X z, ?_⟩⟩
  · let : Flat b := (fieldExtension_fpqc F K).2.1
    let : Surjective b := (fieldExtension_fpqc F K).1
    let : IsAffine S.toGrp.X.left := isAffine_of_isAffineHom S.toGrp.X.hom
    apply IsClosedSubgroup.of_baseChange_of_isAffine b
    rw [hs]
    exact ha.comp C.isMaximalSplitTorus_torusIncl.1.2
  · rw [← hx, ← hs, extension_apply, Lie.affineBaseChangeEquiv_target, MulEquiv.apply_symm_apply]

/-- Maximality of a chart apartment is detected by the rank of the invariant directions. -/
theorem Realizes.maxApartment_iff (ht : C.Realizes t) :
    C.MaxApartment ↔ splitRank C.G ≤ (Module.finrank ℤ t.invariantDirections : ℕ∞) := by
  refine ⟨splitRank_le_finrank_invariantDirections ht, fun hr => ?_⟩
  obtain ⟨S, q, hq, hi, I, hI, ⟨e⟩, hcard⟩ := quotient t F
  have hS : IsSplitTorus S.toGrp := ⟨I, hI, ⟨e⟩⟩
  obtain ⟨a, ha, he⟩ := embed C hS q hq
  obtain ⟨s, hs, hx⟩ := descend ht hS q hi a ha he
  exact ⟨S, hS.isAffineHom, s, isMaximalSplitTorus_of_splitRank_le hs e (by rw [hcard]; exact hr), hx⟩

end Langlands.Endoscopy.Weighted.Facet.Chart
