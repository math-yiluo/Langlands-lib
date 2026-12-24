import Langlands.Endoscopy.TransferFactor.ToralTransport
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt

/-! # Toral data along an isomorphism of tori over `F`

An isomorphism `φ : T ≅ T'` of tori over `F` identifies the character lattices `X^*(T_K)` and
`X^*(T'_K)` (by `χ ↦ χ ∘ φ_K⁻¹`) and the cocharacter lattices (by `ν ↦ φ_K ∘ ν`), compatibly with
the actions of `Aut(K/F)`, and carries the character values of an `F`-point `γ` of `T` to those of
`φ(γ)`. If maximal tori `i : T → G` and `i' : T' → G` satisfy `i' ∘ φ = Int(x) ∘ i` on `K`-points
for some `x ∈ G(K)`, with `K` a separable closure of `F`, the same relation holds for the
morphisms `T_K → G_K` (the `K`-points of `T_K` are dense), and the identification of character
lattices carries the roots of `T_K` in `G_K` onto those of `T'_K`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Lattices

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))}

variable (K) in
/-- The identification `X^*(T_K) ≃ X^*(T'_K)`, `χ ↦ χ ∘ φ_K⁻¹`, along an isomorphism
`φ : T ≅ T'` over `F`. -/
def splitCharactersCongr (φ : T ≅ T') : splitCharacters F K T ≃+ splitCharacters F K T' :=
  characterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)

theorem splitCharactersCongr_apply (φ : T ≅ T') (χ : splitCharacters F K T) :
    splitCharactersCongr K φ χ =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv ≫ χ := rfl

theorem splitCharactersCongr_symm_apply (φ : T ≅ T') (χ : splitCharacters F K T') :
    (splitCharactersCongr K φ).symm χ =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ χ := rfl

/-- The identification of character lattices commutes with the actions of `Aut(K/F)`. -/
theorem splitCharactersCongr_galois (φ : T ≅ T') (σ : K ≃ₐ[F] K) (χ : splitCharacters F K T) :
    characterLattice.galoisRepresentation F K T' σ (splitCharactersCongr K φ χ) =
      splitCharactersCongr K φ (characterLattice.galoisRepresentation F K T σ χ) :=
  characterLattice.galoisRepresentation_precompose F K φ.inv σ χ

variable (K) in
/-- The identification `X_*(T_K) ≃ X_*(T'_K)`, `ν ↦ φ_K ∘ ν`, along an isomorphism
`φ : T ≅ T'` over `F`. -/
def splitCocharactersCongr (φ : T ≅ T') :
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) ≃+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T') :=
  cocharacterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)

theorem splitCocharactersCongr_apply (φ : T ≅ T')
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    splitCocharactersCongr K φ ν =
      ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom := rfl

/-- The identification of cocharacter lattices commutes with the actions of `Aut(K/F)`. -/
theorem splitCocharactersCongr_galois (φ : T ≅ T') (σ : K ≃ₐ[F] K)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    cocharacterLattice.galoisRepresentation F K T' σ (splitCocharactersCongr K φ ν) =
      splitCocharactersCongr K φ (cocharacterLattice.galoisRepresentation F K T σ ν) :=
  cocharacterLattice.galoisRepresentation_postcompose F K φ.hom σ ν

/-- The character values of `f(γ_H)` are the values at `γ_H` of the pulled-back characters. -/
theorem pointValues_pointImage {TH : CommGroupScheme (Spec (CommRingCat.of F))} (f : TH ⟶ T)
    (γH : Lie.AffinePoints TH.toGrp F) (χ : splitCharacters F K T) :
    pointValues F K T (pointImage f γH) (ofAdd χ) =
      pointValues F K TH γH
        (ofAdd ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ χ)) := by
  suffices h : rationalBaseChangePoint F K T (pointImage f γH) =
      rationalBaseChangePoint F K TH γH ≫
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)).hom.hom by
    change Lie.characterValue χ (rationalBaseChangePoint F K T (pointImage f γH)) =
      Lie.characterValue ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ χ)
        (rationalBaseChangePoint F K TH γH)
    rw [Lie.characterValue_comp, h]
  apply (Lie.affineBaseChangeEquiv F K T.toGrp K).injective
  rw [show CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) =
    (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f) from rfl]
  rw [affineBaseChangeEquiv_comp_baseChange, affineBaseChangeEquiv_rationalBaseChangePoint,
    affineBaseChangeEquiv_rationalBaseChangePoint, Lie.affineMap_apply, Lie.affineMap_apply,
    pointImage, Category.assoc]

/-- Along `φ : T ≅ T'`, the character values of `φ(γ)` at `χ ∘ φ_K⁻¹` are those of `γ` at
`χ`. -/
theorem pointValues_congr (φ : T ≅ T') (p : Lie.AffinePoints T.toGrp F)
    (χ : splitCharacters F K T) :
    pointValues F K T' (pointImage φ.hom p) (ofAdd (splitCharactersCongr K φ χ)) =
      pointValues F K T p (ofAdd χ) := by
  rw [pointValues_pointImage, splitCharactersCongr_apply, ← Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Lattices

section Roots

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance baseChangeAffineHom :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- If `i_K` followed by an automorphism `f` of `G_K` is `i'_K ∘ φ_K`, the identification of
character lattices along `φ` carries the roots of `T_K` in `G_K` onto those of `T'_K`. -/
theorem image_rootSet_of_transport {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} (φ : T ≅ T')
    (f : (GroupScheme.baseChange (algebraBaseMap F K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (h : (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫ f.hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i') :
    splitCharactersCongr K φ '' rootSet K i = rootSet K i' :=
  roots_image_of_transport ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) f h

theorem mem_rootSet_of_transport {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} (φ : T ≅ T')
    (f : (GroupScheme.baseChange (algebraBaseMap F K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (h : (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫ f.hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i')
    (α : splitCharacters F K T) :
    splitCharactersCongr K φ α ∈ rootSet K i' ↔ α ∈ rootSet K i := by
  rw [← image_rootSet_of_transport φ f h, (splitCharactersCongr K φ).injective.mem_set_image]

theorem mem_rootFinset_of_transport {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} (φ : T ≅ T')
    (f : (GroupScheme.baseChange (algebraBaseMap F K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (h : (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫ f.hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i')
    (α : splitCharacters F K T) :
    splitCharactersCongr K φ α ∈ rootFinset K i' ↔ α ∈ rootFinset K i := by
  have hfin : (rootSet K i').Finite ↔ (rootSet K i).Finite := by
    rw [← image_rootSet_of_transport φ f h]
    exact Set.finite_image_iff (splitCharactersCongr K φ).injective.injOn
  by_cases hi : (rootSet K i).Finite
  · rw [mem_rootFinset hi, mem_rootFinset (hfin.2 hi), mem_rootSet_of_transport φ f h]
  · have hi' : ¬(rootSet K i').Finite := fun h' => hi (hfin.1 h')
    classical
    simp [rootFinset, hi, hi']

omit [IsAffineHom G.X.hom] in
/-- The relation `i' ∘ φ = i` over `F` gives the relation of `mem_rootFinset_of_transport` over
`K` with the identity of `G_K`. -/
theorem baseChange_comp_of_comp_eq {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} (φ : T ≅ T')
    (hi : CommGroupScheme.groupHom φ.hom ≫ i' = i) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
        (Iso.refl ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)).hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i' := by
  rw [Iso.refl_hom, Category.comp_id, ← hi, Functor.map_comp]
  rfl

/-- The roots coming from `H` correspond along `φ : T ≅ T'` and `ψ : T_H ≅ T'_H` when
`φ ∘ f = f' ∘ ψ`, `i'_H ∘ ψ = i_H` and `i_K`, `i'_K` are related as in
`mem_rootFinset_of_transport`. -/
theorem mem_rootFinsetFrom_of_transport {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] {TH TH' : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {j : TH.toGrp ⟶ H} {j' : TH'.toGrp ⟶ H}
    {fe : TH ⟶ T} {fe' : TH' ⟶ T'} (φ : T ≅ T') (ψ : TH ≅ TH')
    (f : (GroupScheme.baseChange (algebraBaseMap F K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (h : (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫ f.hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i')
    (hj : CommGroupScheme.groupHom ψ.hom ≫ j' = j) (hf : fe ≫ φ.hom = ψ.hom ≫ fe')
    (α : splitCharacters F K T) :
    splitCharactersCongr K φ α ∈ rootFinsetFrom K i' j' fe' ↔
      α ∈ rootFinsetFrom K i j fe := by
  have hf' : fe' ≫ φ.inv = ψ.inv ≫ fe := by
    rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]
  have hpre : characterLattice.precompose
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map fe') (splitCharactersCongr K φ α) =
      splitCharactersCongr K ψ (characterLattice.precompose
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map fe) α) := by
    change (CommGroupScheme.baseChange (algebraBaseMap F K)).map fe' ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv ≫ α =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map ψ.inv ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map fe ≫ α
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hf']
  classical
  simp only [rootFinsetFrom, Finset.mem_filter, mem_rootFinset_of_transport φ f h, hpre,
    mem_rootSet_of_transport ψ (Iso.refl _) (baseChange_comp_of_comp_eq ψ hj)]

end Roots

section Density

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Let `T` be a torus over `F`, `i : T → G` and `i' : T' → G` homomorphisms, `φ : T → T'` and
`x ∈ G(K)`, `K` a separable closure of `F`. If `i'(φ(t)) = x i(t) x⁻¹` for every `t ∈ T(K)`, then
`Int(x) ∘ i_K = i'_K ∘ φ_K` as homomorphisms `T_K → G_K`: the `K`-points of the smooth `K`-scheme
`T_K` are dense. -/
theorem baseChange_innerIso_eq_of_points {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G) (φ : T ⟶ T')
    (x : affinePoints G (CommAlgCat.of F K))
    (h : ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ) (CommAlgCat.of F K) t) =
        x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm x)).hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i' := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : Smooth ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X.hom := by
    change Smooth (CategoryTheory.Limits.pullback.snd T.toGrp.X.hom (algebraBaseMap F K))
    infer_instance
  have : IsReduced ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X.hom
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed K
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X)
  intro p
  apply (basePoints F K G).injective
  rw [basePoints_comp_baseChange_innerIso,
    show CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom φ) from rfl,
    Grp.comp_hom_hom, ← Category.assoc, basePoints_comp_baseChange, basePoints_comp_baseChange, h]

end Density

end Langlands.Endoscopy.TransferFactor
