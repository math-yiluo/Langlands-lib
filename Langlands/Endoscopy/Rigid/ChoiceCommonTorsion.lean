import Langlands.Endoscopy.Rigid.ChoiceTorusPoints
import Langlands.Endoscopy.Rigid.QuotientTorusDescent
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Central point pairs and the quotient comparison for two admissible tori

Let `S₁`, `S₂` be tori of `G` identified over `F` with the tori `T`, `T'` of two admissible
choices, and let `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹ : S₂_K → S₁_K` be the comparison built from the
conjugating isomorphisms `e`, `e'`. This module supplies inputs of `exists_commonTorsionObject`
for `φ`: the Galois-stable set of pairs `(x₁, x₂)` of `K`-points with `i_{S₂}(x₂)` central and
`i_{S₁}(x₁) = i_{S₂}(x₂)⁻¹`, on which `x₁ φ(x₂) = 1`; the descent of `φ` to an isomorphism
`φ̄ : S̄₂_K ≅ S̄₁_K` of the quotient tori of two objects of `𝒯`; and the compatibility
`ṡ₂ = ṡ₁ ∘ φ̄_*` of the refined endoscopic elements transported to `S̄₁` and `S̄₂`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.TransferFactor

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Pairs

variable {G : GroupScheme (Spec (CommRingCat.of F))}

variable (K) in
/-- The pairs `(x₁, x₂)` of `K`-points of `S₁` and `S₂` such that `i_{S₂}(x₂)` is central in
`G(K)` and `i_{S₁}(x₁) = i_{S₂}(x₂)⁻¹`. -/
def centralPointPairs {S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F))}
    (iS₁ : S₁.toGrp ⟶ G) (iS₂ : S₂.toGrp ⟶ G) :
    Set (affinePoints S₁.toGrp (CommAlgCat.of F K) × affinePoints S₂.toGrp (CommAlgCat.of F K)) :=
  {x | affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K) x.2 ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)) ∧
    affinePointsTarget S₁.toGrp iS₁ (CommAlgCat.of F K) x.1 =
      (affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K) x.2)⁻¹}

/-- The Galois action on `G(K)` preserves the centre. -/
theorem smul_mem_center_affinePoints (σ : K ≃ₐ[F] K) {g : affinePoints G (CommAlgCat.of F K)}
    (hg : g ∈ Subgroup.center (affinePoints G (CommAlgCat.of F K))) :
    σ • g ∈ Subgroup.center (affinePoints G (CommAlgCat.of F K)) := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  intro h
  have hc := hg (σ⁻¹ • h)
  calc h * σ • g = σ • (σ⁻¹ • h) * σ • g := by rw [smul_inv_smul]
    _ = σ • (σ⁻¹ • h * g) := by rw [smul_mul']
    _ = σ • (g * σ⁻¹ • h) := by rw [hc]
    _ = σ • g * h := by rw [smul_mul', smul_inv_smul]

/-- The set `centralPointPairs` is stable under the Galois action. -/
theorem centralPointPairs_smul {S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F))}
    (iS₁ : S₁.toGrp ⟶ G) (iS₂ : S₂.toGrp ⟶ G) (σ : K ≃ₐ[F] K)
    (x : affinePoints S₁.toGrp (CommAlgCat.of F K) × affinePoints S₂.toGrp (CommAlgCat.of F K))
    (hx : x ∈ centralPointPairs K iS₁ iS₂) :
    (σ • x.1, σ • x.2) ∈ centralPointPairs K iS₁ iS₂ := by
  obtain ⟨hc, he⟩ := hx
  refine ⟨?_, ?_⟩
  · change affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K) (σ • x.2) ∈ _
    rw [Langlands.Endoscopy.Rigid.affinePointsTarget_smul]
    exact smul_mem_center_affinePoints σ hc
  · change affinePointsTarget S₁.toGrp iS₁ (CommAlgCat.of F K) (σ • x.1) =
      (affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K) (σ • x.2))⁻¹
    rw [Langlands.Endoscopy.Rigid.affinePointsTarget_smul,
      Langlands.Endoscopy.Rigid.affinePointsTarget_smul, he, smul_inv']

/-- For an object `X = [Z_X → S]` of `𝒯` with `z_X ≫ i_S = ζ ≫ z` and `i_S` injective on
`K`-points, a `K`-point `y` of `S` lies in the kernel of `q : S → S̄` if and only if `i_S(y)` lies
in the image of `Z(K)` under `z`. -/
theorem quotient_eq_one_iff_mem_pointSubgroup {X : TorusObject F} (hX : X.IsValid K)
    {Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} {iS : X.S.toGrp ⟶ G}
    (ζ : X.Z ≅ Z) (hz : X.z ≫ iS = ζ.hom ≫ z)
    (hinj : Function.Injective (affinePointsTarget X.S.toGrp iS (CommAlgCat.of F K)))
    (y : affinePoints X.S.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget X.S.toGrp (CommGroupScheme.groupHom X.q) (CommAlgCat.of F K) y = 1 ↔
      affinePointsTarget X.S.toGrp iS (CommAlgCat.of F K) y ∈ pointSubgroup K z := by
  rw [hX.ker]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨affinePointsTarget X.Z ζ.hom (CommAlgCat.of F K) w, ?_⟩
    rw [← TransferFactor.affinePointsTarget_comp, ← hz, TransferFactor.affinePointsTarget_comp]
  · rintro ⟨w, hw⟩
    refine ⟨affinePointsTarget Z ζ.inv (CommAlgCat.of F K) w, hinj ?_⟩
    rw [← TransferFactor.affinePointsTarget_comp, hz, ← TransferFactor.affinePointsTarget_comp,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp, hw]

end Pairs

section Choice

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsSepClosure F K] {dG : GaloisPinningData F K G}

/-- On `centralPointPairs`, the comparison `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹` satisfies
`x₁ · φ(x₂) = 1`, when `i_{S₁}` is injective on `K`-points. -/
theorem centralPointPairs_comparison {T T' S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso dG i h e) (he' : IsConjugatingIso dG i' h' e')
    (φ₁ : T ≅ S₁) (φ₂ : T' ≅ S₂) {iS₁ : S₁.toGrp ⟶ G} {iS₂ : S₂.toGrp ⟶ G}
    {y₁ y₂ : affinePoints G (CommAlgCat.of F K)}
    (hφ₁ : ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget S₁.toGrp iS₁ (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ₁.hom) (CommAlgCat.of F K) t) =
        y₁⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * y₁)
    (hφ₂ : ∀ t : affinePoints T'.toGrp (CommAlgCat.of F K),
      affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K)
          (affinePointsTarget T'.toGrp (CommGroupScheme.groupHom φ₂.hom) (CommAlgCat.of F K) t) =
        y₂⁻¹ * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) t * y₂)
    (hinj : Function.Injective (affinePointsTarget S₁.toGrp iS₁ (CommAlgCat.of F K)))
    (x : affinePoints S₁.toGrp (CommAlgCat.of F K) × affinePoints S₂.toGrp (CommAlgCat.of F K))
    (hx : x ∈ centralPointPairs K iS₁ iS₂) :
    (basePointsEquiv F K S₁).symm x.1 * rationalPoints.map (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom))
        ((basePointsEquiv F K S₂).symm x.2) = 1 := by
  obtain ⟨hc, hx₁⟩ := hx
  apply (basePointsEquiv F K S₁).injective
  rw [map_mul, map_one, MulEquiv.apply_symm_apply]
  apply hinj
  rw [map_mul, map_one, affinePointsTarget_comparison he he' φ₁ φ₂ hφ₁ hφ₂, hx₁,
    (Subgroup.mem_center_iff.mp hc (y₁⁻¹ * h * h'⁻¹ * y₂)), mul_inv_cancel_right, inv_mul_cancel]

/-- The comparison `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹` carries the kernel of `q₂` on `K`-points into the
kernel of `q₁`, for objects `X₁`, `X₂` of `𝒯` whose centres map to a central subgroup `z` of `G`
through `i_{S₁}`, `i_{S₂}`. -/
theorem comparison_quotient_eq_one {X₁ X₂ : TorusObject F} (hX₁ : X₁.IsValid K)
    (hX₂ : X₂.IsValid K) {Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
    (hzc : IsCentral z) {iS₁ : X₁.S.toGrp ⟶ G} {iS₂ : X₂.S.toGrp ⟶ G} (ζ₁ : X₁.Z ≅ Z)
    (ζ₂ : X₂.Z ≅ Z) (hz₁ : X₁.z ≫ iS₁ = ζ₁.hom ≫ z) (hz₂ : X₂.z ≫ iS₂ = ζ₂.hom ≫ z)
    (hinj₁ : Function.Injective (affinePointsTarget X₁.S.toGrp iS₁ (CommAlgCat.of F K)))
    (hinj₂ : Function.Injective (affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K)))
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso dG i h e) (he' : IsConjugatingIso dG i' h' e')
    (φ₁ : T ≅ X₁.S) (φ₂ : T' ≅ X₂.S) {y₁ y₂ : affinePoints G (CommAlgCat.of F K)}
    (hφ₁ : ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget X₁.S.toGrp iS₁ (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ₁.hom) (CommAlgCat.of F K) t) =
        y₁⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * y₁)
    (hφ₂ : ∀ t : affinePoints T'.toGrp (CommAlgCat.of F K),
      affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K)
          (affinePointsTarget T'.toGrp (CommGroupScheme.groupHom φ₂.hom) (CommAlgCat.of F K) t) =
        y₂⁻¹ * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) t * y₂)
    (x : rationalPoints (baseChanged F K X₂.S).toGrp)
    (hx : rationalPoints.map (CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map X₂.q)) x = 1) :
    rationalPoints.map (CommGroupScheme.groupHom
      (((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q)) x = 1 := by
  have hq₂ : affinePointsTarget X₂.S.toGrp (CommGroupScheme.groupHom X₂.q) (CommAlgCat.of F K)
      (basePointsEquiv F K X₂.S x) = 1 := by
    rw [← basePointsEquiv_map_baseChange, hx, map_one]
  have hm := (quotient_eq_one_iff_mem_pointSubgroup hX₂ ζ₂ hz₂ hinj₂ _).mp hq₂
  have hcen := pointSubgroup_le_center hzc hm
  apply (basePointsEquiv F K X₁.Sbar).injective
  rw [map_one]
  change basePointsEquiv F K X₁.Sbar (rationalPoints.map (CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q))
      (rationalPoints.map (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom)) x)) = 1
  rw [basePointsEquiv_map_baseChange]
  apply (quotient_eq_one_iff_mem_pointSubgroup hX₁ ζ₁ hz₁ hinj₁ _).mpr
  have hcmp := affinePointsTarget_comparison he he' φ₁ φ₂ hφ₁ hφ₂ (basePointsEquiv F K X₂.S x)
  rw [MulEquiv.symm_apply_apply] at hcmp
  rw [hcmp, (Subgroup.mem_center_iff.mp hcen (y₁⁻¹ * h * h'⁻¹ * y₂)), mul_inv_cancel_right]
  exact hm

/-- **Descent of the comparison to the quotient tori.** Under the hypotheses of
`comparison_quotient_eq_one`, the comparison `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹` induces an isomorphism
`φ̄ : S̄₂_K ≅ S̄₁_K` with `q₂_K ≫ φ̄ = φ ≫ q₁_K`. -/
theorem exists_quotientIso_comparison [CharZero F] {X₁ X₂ : TorusObject F} (hX₁ : X₁.IsValid K)
    (hX₂ : X₂.IsValid K) {Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
    (hzc : IsCentral z) {iS₁ : X₁.S.toGrp ⟶ G} {iS₂ : X₂.S.toGrp ⟶ G} (ζ₁ : X₁.Z ≅ Z)
    (ζ₂ : X₂.Z ≅ Z) (hz₁ : X₁.z ≫ iS₁ = ζ₁.hom ≫ z) (hz₂ : X₂.z ≫ iS₂ = ζ₂.hom ≫ z)
    (hinj₁ : Function.Injective (affinePointsTarget X₁.S.toGrp iS₁ (CommAlgCat.of F K)))
    (hinj₂ : Function.Injective (affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K)))
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso dG i h e) (he' : IsConjugatingIso dG i' h' e')
    (φ₁ : T ≅ X₁.S) (φ₂ : T' ≅ X₂.S) {y₁ y₂ : affinePoints G (CommAlgCat.of F K)}
    (hφ₁ : ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget X₁.S.toGrp iS₁ (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ₁.hom) (CommAlgCat.of F K) t) =
        y₁⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * y₁)
    (hφ₂ : ∀ t : affinePoints T'.toGrp (CommAlgCat.of F K),
      affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K)
          (affinePointsTarget T'.toGrp (CommGroupScheme.groupHom φ₂.hom) (CommAlgCat.of F K) t) =
        y₂⁻¹ * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) t * y₂) :
    ∃ φb : baseChanged F K X₂.Sbar ≅ baseChanged F K X₁.Sbar,
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₂.q ≫ φb.hom =
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q :=
  exists_baseChange_descent_iso hX₂.isTorus hX₁.isTorus hX₂.isTorus_bar hX₁.isTorus_bar X₂.q X₁.q
    hX₂.surjective hX₁.surjective
    ⟨(CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom,
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv ≫ e.inv ≫ e'.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.hom, by simp, by simp⟩
    (comparison_quotient_eq_one hX₁ hX₂ hzc ζ₁ ζ₂ hz₁ hz₂ hinj₁ hinj₂ he he' φ₁ φ₂ hφ₁ hφ₂)
    (comparison_quotient_eq_one hX₂ hX₁ hzc ζ₂ ζ₁ hz₂ hz₁ hinj₂ hinj₁ he' he φ₂ φ₁ hφ₂ hφ₁)

end Choice

section Refinement

variable [IsSepClosure F K]

omit [IsSepClosure F K] in
/-- If `e_H`, `e'_H` and `e`, `e'` satisfy `f_* e_H = e ∘ ℓ` and `f'_* e'_H = e' ∘ ℓ` on
cocharacters of the pinned torus of `H`, then `f'_K ≫ e'⁻¹ ≫ e = e'_H⁻¹ ≫ e_H ≫ f_K`. -/
theorem baseChange_comp_eq_of_cocharacters {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {T₁ T₂ TH₁ TH₂ : CommGroupScheme (Spec (CommRingCat.of F))} (emb₁ : TH₁ ⟶ T₁)
    (emb₂ : TH₂ ⟶ T₂)
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₁}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₂}
    {eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH₁}
    {eH' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH₂}
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₁ = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₂ = ℓ y ≫ e'.hom) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₂ ≫ e'.inv ≫ e.hom =
      eH'.inv ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₁ := by
  rw [Iso.eq_inv_comp]
  apply IsSplitTorus.hom_ext_of_cocharacters_over_field dH.toSplitPinning.isSplitTorus
  intro y
  have h1 := hℓ y
  have h2 := hℓ' y
  simp only [← Category.assoc] at h1 h2 ⊢
  rw [h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- If `f ∘ ψ = φ ∘ f_c` for isomorphisms `φ : T ≅ S`, `ψ : T_H ≅ T'_H` with `i'_H ∘ ψ = i_H`,
and `j̄ ∘ q ∘ f = q_H ∘ i'_H`, then `j̄ ∘ q ∘ φ ∘ f_c = q_H ∘ i_H`. -/
theorem groupHom_comp_quotient_of_torusIso {T TH TH' S Sb : CommGroupScheme (Spec (CommRingCat.of F))}
    {H Hb : GroupScheme (Spec (CommRingCat.of F))} (emb : TH ⟶ T) (φ : T ≅ S) (ψ : TH ≅ TH')
    (f : TH' ⟶ S) (q : S ⟶ Sb) (jbar : Sb.toGrp ⟶ Hb) (iH : TH.toGrp ⟶ H)
    (iH' : TH'.toGrp ⟶ H) (qH : H ⟶ Hb) (hψ : emb ≫ φ.hom = ψ.hom ≫ f)
    (hψH : CommGroupScheme.groupHom ψ.hom ≫ iH' = iH)
    (hcomm : CommGroupScheme.groupHom (f ≫ q) ≫ jbar = iH' ≫ qH) :
    CommGroupScheme.groupHom (emb ≫ φ.hom ≫ q) ≫ jbar = iH ≫ qH := by
  rw [← Category.assoc, hψ, Category.assoc]
  change CommGroupScheme.groupHom ψ.hom ≫ CommGroupScheme.groupHom (f ≫ q) ≫ jbar = _
  rw [hcomm, ← Category.assoc, hψH]

/-- **The quotient comparison is conjugation in `H̄`.** Let `e`, `e'`, `e_H`, `e'_H` satisfy
`f_* e_H = e ∘ ℓ` and `f'_* e'_H = e' ∘ ℓ`, with `e_H`, `e'_H` conjugation by `h_H`, `h'_H`, and let
`φ₁ : T₁ ≅ S₁`, `φ₂ : T₂ ≅ S₂` satisfy `j̄_i ∘ q_i ∘ φ_i ∘ f_i = q_H ∘ i_{H,i}`, with `f₂` an
isomorphism. Then `q₂_K ≫ j̄₂_K ≫ Int(q_H(h_H h'_H⁻¹)) = (φ ≫ q₁_K) ≫ j̄₁_K` for
`φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹`. -/
theorem quotient_comp_innerIso_of_choices {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K XH.G}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {T₁ T₂ TH₁ TH₂ : CommGroupScheme (Spec (CommRingCat.of F))} {emb₁ : TH₁ ⟶ T₁}
    {emb₂ : TH₂ ⟶ T₂} [IsIso emb₂] {iH₁ : TH₁.toGrp ⟶ XH.G} {iH₂ : TH₂.toGrp ⟶ XH.G}
    {hH hH' : affinePoints XH.G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₁}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₂}
    {eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH₁}
    {eH' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH₂}
    (heH : IsConjugatingIso dH iH₁ hH eH) (heH' : IsConjugatingIso dH iH₂ hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₁ = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₂ = ℓ y ≫ e'.hom)
    {X₁ X₂ : TorusObject F} (φ₁ : T₁ ≅ X₁.S) (φ₂ : T₂ ≅ X₂.S)
    {jbar₁ : X₁.Sbar.toGrp ⟶ XH.Gbar} {jbar₂ : X₂.Sbar.toGrp ⟶ XH.Gbar}
    (hj₁ : CommGroupScheme.groupHom (emb₁ ≫ φ₁.hom ≫ X₁.q) ≫ jbar₁ = iH₁ ≫ XH.q)
    (hj₂ : CommGroupScheme.groupHom (emb₂ ≫ φ₂.hom ≫ X₂.q) ≫ jbar₂ = iH₂ ≫ XH.q) :
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map X₂.q) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₂ ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.Gbar).innerIso
            (((basePoints F K XH.G).symm hH * ((basePoints F K XH.G).symm hH')⁻¹) ≫
              ((GroupScheme.baseChange (algebraBaseMap F K)).map XH.q).hom.hom)).hom =
      CommGroupScheme.groupHom
          (((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₁ := by
  set a := (CommGroupScheme.baseChange (algebraBaseMap F K)).map (φ₂.inv ≫ inv emb₂) with ha
  have hL : (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₂.q =
      a ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (emb₂ ≫ φ₂.hom ≫ X₂.q) := by
    rw [ha, ← Functor.map_comp]
    simp
  have hR : ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q =
      a ≫ eH'.inv ≫ eH.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map (emb₁ ≫ φ₁.hom ≫ X₁.q) := by
    have hφ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv =
        a ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₂ := by
      rw [ha, ← Functor.map_comp]
      simp
    rw [hφ]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (baseChange_comp_eq_of_cocharacters emb₁ emb₂ hℓ hℓ')]
  have hj₂K : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (emb₂ ≫ φ₂.hom ≫ X₂.q)) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₂ =
      (GroupScheme.baseChange (algebraBaseMap F K)).map iH₂ ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map XH.q := by
    change (GroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.groupHom (emb₂ ≫ φ₂.hom ≫ X₂.q)) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₂ = _
    rw [← Functor.map_comp, hj₂, Functor.map_comp]
  have hj₁K : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (emb₁ ≫ φ₁.hom ≫ X₁.q)) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₁ =
      (GroupScheme.baseChange (algebraBaseMap F K)).map iH₁ ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map XH.q := by
    change (GroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.groupHom (emb₁ ≫ φ₁.hom ≫ X₁.q)) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₁ = _
    rw [← Functor.map_comp, hj₁, Functor.map_comp]
  have hC := groupHom_comp_inclusion_eq_innerIso heH heH'
  rw [hL, hR]
  calc CommGroupScheme.groupHom
        (a ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (emb₂ ≫ φ₂.hom ≫ X₂.q)) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₂ ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.Gbar).innerIso
            (((basePoints F K XH.G).symm hH * ((basePoints F K XH.G).symm hH')⁻¹) ≫
              ((GroupScheme.baseChange (algebraBaseMap F K)).map XH.q).hom.hom)).hom =
      CommGroupScheme.groupHom a ≫ (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (emb₂ ≫ φ₂.hom ≫ X₂.q)) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₂) ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.Gbar).innerIso
            (((basePoints F K XH.G).symm hH * ((basePoints F K XH.G).symm hH')⁻¹) ≫
              ((GroupScheme.baseChange (algebraBaseMap F K)).map XH.q).hom.hom)).hom := rfl
    _ = CommGroupScheme.groupHom a ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map iH₂ ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.G).innerIso
            ((basePoints F K XH.G).symm hH * ((basePoints F K XH.G).symm hH')⁻¹)).hom ≫
          (GroupScheme.baseChange (algebraBaseMap F K)).map XH.q := by
        rw [hj₂K, GroupScheme.innerIso_hom_comp, Category.assoc]
    _ = CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom (eH'.inv ≫ eH.hom) ≫
          CommGroupScheme.groupHom
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (emb₁ ≫ φ₁.hom ≫ X₁.q)) ≫
          (GroupScheme.baseChange (algebraBaseMap F K)).map jbar₁ := by
        rw [hj₁K, reassoc_of% hC]
    _ = _ := rfl

/-- **Compatibility of the transported refinements.** Under the hypotheses of
`quotient_comp_innerIso_of_choices`, let `ṡ₁`, `ṡ₂` be the images of `ṡ` for the maximal tori
`j̄₁ : S̄₁ → H̄` and `j̄₂ : S̄₂ → H̄` (`IsTransportedRefinement`), and let `φ̄ : S̄₂_K ≅ S̄₁_K`
satisfy `q₂_K ≫ φ̄ = φ ≫ q₁_K`. Then `ṡ₂(ν) = ṡ₁(ν ≫ φ̄)` for every cocharacter `ν` of
`S̄₂_K`. -/
theorem transportedRefinement_quotient_comparison {XH : ReductiveObject F}
    [IsAffineHom XH.G.X.hom] [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K}
    {s : ReductiveDualPlus hXH} {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K XH.G}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {T₁ T₂ TH₁ TH₂ : CommGroupScheme (Spec (CommRingCat.of F))} {emb₁ : TH₁ ⟶ T₁}
    {emb₂ : TH₂ ⟶ T₂} [IsIso emb₂] {iH₁ : TH₁.toGrp ⟶ XH.G} {iH₂ : TH₂.toGrp ⟶ XH.G}
    {hH hH' : affinePoints XH.G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₁}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₂}
    {eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH₁}
    {eH' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH₂}
    (heH : IsConjugatingIso dH iH₁ hH eH) (heH' : IsConjugatingIso dH iH₂ hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₁ = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map emb₂ = ℓ y ≫ e'.hom)
    {X₁ X₂ : TorusObject F} (hX₂ : X₂.IsValid K) (φ₁ : T₁ ≅ X₁.S) (φ₂ : T₂ ≅ X₂.S)
    {jbar₁ : X₁.Sbar.toGrp ⟶ XH.Gbar} {jbar₂ : X₂.Sbar.toGrp ⟶ XH.Gbar}
    (hj₁ : CommGroupScheme.groupHom (emb₁ ≫ φ₁.hom ≫ X₁.q) ≫ jbar₁ = iH₁ ≫ XH.q)
    (hj₂ : CommGroupScheme.groupHom (emb₂ ≫ φ₂.hom ≫ X₂.q) ≫ jbar₂ = iH₂ ≫ XH.q)
    {sS₁ : TorusDualPlus (K := K) X₁} {sS₂ : TorusDualPlus (K := K) X₂}
    (hsS₁ : IsTransportedRefinement hXH s X₁ jbar₁ sS₁)
    (hsS₂ : IsTransportedRefinement hXH s X₂ jbar₂ sS₂)
    (φb : baseChanged F K X₂.Sbar ≅ baseChanged F K X₁.Sbar)
    (hφb : (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₂.q ≫ φb.hom =
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q)
    (ν : Ylat F K X₂.Sbar) :
    sS₂ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₂.q ν)) =
      sS₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (ν ≫ φb.hom))) :=
  IsTransportedRefinement.apply_mk_of_conj hsS₁ hsS₂ φb _
    (comp_innerIso_eq_of_baseChange_comp hX₂.isTorus_bar X₂.q hX₂.surjective jbar₂ jbar₁ φb.hom _
      (by
        rw [hφb]
        exact quotient_comp_innerIso_of_choices heH heH' hℓ hℓ' φ₁ φ₂ hj₁ hj₂)) ν

end Refinement

end Langlands.Endoscopy.Rigid
