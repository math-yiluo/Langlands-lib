import Langlands.Endoscopy.Weighted.DiagramExistencePoints
import Langlands.Endoscopy.Weighted.DiagramExistenceDescent
import Langlands.Endoscopy.Weighted.DiagramExistenceTorus
import Langlands.Endoscopy.Weighted.DiagramExistenceFixed
import Langlands.Endoscopy.Weighted.DiagramExistence
import Langlands.Endoscopy.Weighted.DiagramMatchingTransport
import Langlands.Endoscopy.Weighted.DiagramLieCoverLift
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy

/-! # Rational diagrams for regular matching pairs: the construction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v

namespace DiagramExistence

section Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "A" => CommAlgCat.of F K
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- An isomorphism of base-changed commutative groups that commutes with the
Galois action on geometric points descends to the ground field. -/
theorem exists_torusIso [IsGalois F K] [IsAlgClosed K]
    {S S₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom S.toGrp.X.hom] [Smooth S.toGrp.X.hom] [IsAffineHom S₀.toGrp.X.hom]
    (e : (𝕋).obj S ≅ (𝕋).obj S₀)
    (he : ∀ (σ : K ≃ₐ[F] K) (x : affinePoints S.toGrp A),
      diagramExtensionPoints (G := S.toGrp) (H := S₀.toGrp) (CommGroupScheme.groupHom e.hom)
          (σ • x) =
        σ • diagramExtensionPoints (G := S.toGrp) (H := S₀.toGrp)
          (CommGroupScheme.groupHom e.hom) x) :
    ∃ f : S ≅ S₀, (𝕋).mapIso f = e ∧
      (𝔹).map (CommGroupScheme.groupHom f.hom) = CommGroupScheme.groupHom e.hom := by
  obtain ⟨f₀, hf₀⟩ := descend_of_points (CommGroupScheme.groupHom e.hom) he
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  have : IsIso ((𝔹).map f₀) := by
    rw [hf₀]
    exact ⟨⟨CommGroupScheme.groupHom e.inv, congrArg Additive.toMul e.hom_inv_id,
      congrArg Additive.toMul e.inv_hom_id⟩⟩
  have : IsIso f₀ := isIso_of_baseChange (algebraBaseMap F K) f₀
  refine ⟨CommGroupScheme.isoOfGroupIso (asIso f₀), ?_, hf₀⟩
  ext
  exact congrArg Additive.ofMul hf₀

/-- An automorphism of `G` whose action on geometric points preserves the
points of a smooth closed subgroup, in both directions, restricts to it. -/
theorem exists_restrictIso [IsAlgClosed K] {G S₀ : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth S₀.X.hom] (s₀ : S₀ ⟶ G) (hs : IsClosedSubgroup s₀) (θ : G ≅ G)
    (h₁ : ∀ x, ∃ y, S₀.affinePointsTarget s₀ A y = S₀.affinePointsTarget (s₀ ≫ θ.hom) A x)
    (h₂ : ∀ x, ∃ y, S₀.affinePointsTarget s₀ A y = S₀.affinePointsTarget (s₀ ≫ θ.inv) A x) :
    ∃ β : S₀ ≅ S₀, s₀ ≫ θ.hom = β.hom ≫ s₀ := by
  have : IsClosedImmersion s₀.hom.hom.left := hs
  have hmono : Mono s₀.hom.hom := Over.mono_of_mono_left _
  have hrep : (SubgroupFunctor.range s₀).IsRepresentedBy s₀ := ⟨hmono, rfl⟩
  have e₁ := hrep.liftOfLE_comp (s₀ ≫ θ.hom) (range_le_of_points _ s₀ hs h₁)
  have e₂ := hrep.liftOfLE_comp (s₀ ≫ θ.inv) (range_le_of_points _ s₀ hs h₂)
  have hcancel : ∀ {a b : S₀ ⟶ S₀}, a ≫ s₀ = b ≫ s₀ → a = b := by
    intro a b h
    apply Grp.hom_ext
    apply (cancel_mono s₀.hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]
  refine ⟨⟨hrep.liftOfLE (s₀ ≫ θ.hom) (range_le_of_points _ s₀ hs h₁),
    hrep.liftOfLE (s₀ ≫ θ.inv) (range_le_of_points _ s₀ hs h₂), ?_, ?_⟩, e₁.symm⟩
  · apply hcancel
    rw [Category.assoc, e₂, ← Category.assoc, e₁, Category.assoc, θ.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply hcancel
    rw [Category.assoc, e₁, ← Category.assoc, e₂, Category.assoc, θ.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- A subgroup represented by the composite of an isomorphism with `i` is
represented by `i`. -/
theorem isRepresentedBy_of_iso_comp {S : Scheme.{u}} {H H' G : GroupScheme S}
    {P : SubgroupFunctor G} (e : H' ≅ H) (i : H ⟶ G) (h : P.IsRepresentedBy (e.hom ≫ i)) :
    P.IsRepresentedBy i := by
  refine ⟨?_, (SubgroupFunctor.range_iso_comp e i).symm.trans h.2⟩
  have := h.1
  have e' : i.hom.hom = e.inv.hom.hom ≫ (e.hom ≫ i).hom.hom := by
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id]
    rfl
  rw [e']
  infer_instance

end Generic

section Regular

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- A fixed regular direction transports along a geometric conjugation of
maximal tori that intertwines the two automorphisms. -/
theorem hasFixedRegularDirection_transport {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    {α : Aut T.toGrp} {β : Aut S.toGrp} {g : G.affinePoints (CommAlgCat.of F Ω)}
    {c : (𝕋).obj S ≅ (𝕋).obj T} (hc : GeometricLie.ConjugatesTori Ω s t g c)
    (hβ : (𝔹).map β.asIso.hom = CommGroupScheme.groupHom c.hom ≫ (𝔹).map α.asIso.hom ≫
      CommGroupScheme.groupHom c.inv)
    (hreg : HasFixedRegularDirection t α) : HasFixedRegularDirection s β := by
  obtain ⟨ν, hfix, hcent⟩ := hreg
  let cG : (𝔹).obj S.toGrp ≅ (𝔹).obj T.toGrp :=
    ⟨CommGroupScheme.groupHom c.hom, CommGroupScheme.groupHom c.inv,
      congrArg Additive.toMul c.hom_inv_id, congrArg Additive.toMul c.inv_hom_id⟩
  let νG : (Gm (Spec (CommRingCat.of Ω))).toGrp ⟶ (𝔹).obj T.toGrp := CommGroupScheme.groupHom ν
  have hfix' : νG ≫ (𝔹).map α.asIso.hom = νG := hfix
  have hβ' : (𝔹).map β.asIso.hom = cG.hom ≫ (𝔹).map α.asIso.hom ≫ cG.inv := hβ
  let inner := ((𝔹).obj G).innerIso (GeometricLie.sectionOver Ω g)
  have hc' : cG.hom ≫ (𝔹).map t = (𝔹).map s ≫ inner.hom := hc
  refine ⟨ν ≫ c.inv, ?_, ?_⟩
  · change (νG ≫ cG.inv) ≫ (𝔹).map β.asIso.hom = νG ≫ cG.inv
    rw [hβ', Category.assoc, ← Category.assoc cG.inv, Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc, hfix']
  · have hs : (𝔹).map s = (cG.hom ≫ (𝔹).map t) ≫ inner.inv := by
      rw [hc', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 : (𝔹).map t ≫ inner.symm.hom = cG.inv ≫ (𝔹).map s := by
      rw [hs, Iso.symm_hom, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    have h1 := hcent.torusCentralizer_of_iso_square (Iso.refl _) inner.symm
      (b := CommGroupScheme.groupHom (ν ≫ c.inv) ≫ (𝔹).map s) (by
        change (νG ≫ (𝔹).map t) ≫ inner.symm.hom = 𝟙 _ ≫ (νG ≫ cG.inv) ≫ (𝔹).map s
        rw [Category.id_comp, Category.assoc, h2, Category.assoc])
    change (torusCentralizer _).IsRepresentedBy ((𝔹).map t ≫ inner.symm.hom) at h1
    rw [h2] at h1
    exact isRepresentedBy_of_iso_comp cG.symm _ h1

end Regular

section Conj

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "A" => CommAlgCat.of F K
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- An isomorphism of base-changed tori that is conjugation by `m` on points
conjugates the two tori. -/
theorem conjugatesTori_of_points [IsAlgClosed K] {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    [Smooth S.toGrp.X.hom] [IsAffineHom G.X.hom] {m : G.affinePoints A}
    {c : (𝕋).obj S ≅ (𝕋).obj T}
    (h : ∀ a, affinePointsTarget T.toGrp t A
        (diagramExtensionPoints (G := S.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.hom) a) =
      m * affinePointsTarget S.toGrp s A a * m⁻¹) :
    GeometricLie.ConjugatesTori K s t m c := by
  unfold GeometricLie.ConjugatesTori
  refine hom_ext_of_points (X := S.toGrp) (Y := G) fun a => ?_
  refine (DiagramGeometricClassProof.diagramExtensionPoints_comp (G := S.toGrp) (H := T.toGrp)
    (J := G) (CommGroupScheme.groupHom c.hom) ((𝔹).map t) a).trans ?_
  rw [DiagramGeometricClassProof.diagramExtensionPoints_comp,
    ← DiagramGeometricClassProof.affinePointsTarget_eq_diagramExtensionPoints,
    ← DiagramGeometricClassProof.affinePointsTarget_eq_diagramExtensionPoints,
    ← DiagramGeometricClassProof.basePoints_symm_eq_sectionOver,
    diagramExtensionPoints_innerIso]
  exact h a

/-- The inverse of a conjugating isomorphism of tori is conjugation by `m⁻¹`
on points. -/
theorem conjugatesTori_inv_points {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    {m : G.affinePoints A} {c : (𝕋).obj S ≅ (𝕋).obj T}
    (hc : GeometricLie.ConjugatesTori K s t m c) (v : affinePoints T.toGrp A) :
    affinePointsTarget S.toGrp s A
        (diagramExtensionPoints (G := T.toGrp) (H := S.toGrp) (CommGroupScheme.groupHom c.inv) v) =
      m⁻¹ * affinePointsTarget T.toGrp t A v * m := by
  have h := DiagramGeometricClassProof.conjugatesTori_points hc
    (diagramExtensionPoints (G := T.toGrp) (H := S.toGrp) (CommGroupScheme.groupHom c.inv) v)
  have e := DiagramGeometricClassProof.diagramExtensionPoints_inv_hom c.symm v
  rw [Iso.symm_inv, Iso.symm_hom] at e
  rw [e] at h
  rw [h]
  group

/-- A conjugating isomorphism of tori descends when conjugation by `m` on the
first torus is Galois invariant. -/
theorem exists_iso_of_conj [IsGalois F K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    [IsAffineHom S.toGrp.X.hom] [Smooth S.toGrp.X.hom] [IsAffineHom T.toGrp.X.hom]
    (ht : IsClosedSubgroup t) {m : G.affinePoints A} {c : (𝕋).obj S ≅ (𝕋).obj T}
    (hc : GeometricLie.ConjugatesTori K s t m c)
    (hm : ∀ (σ : K ≃ₐ[F] K) y, m * affinePointsTarget S.toGrp s A y * m⁻¹ =
      (σ • m) * affinePointsTarget S.toGrp s A y * (σ • m)⁻¹) :
    ∃ f : S ≅ T, (𝕋).mapIso f = c ∧
      (𝔹).map (CommGroupScheme.groupHom f.hom) = CommGroupScheme.groupHom c.hom := by
  refine exists_torusIso c fun σ x => ?_
  apply DiagramGeometricClassProof.affinePointsTarget_injective t ht
  rw [affinePointsTarget_galois, DiagramGeometricClassProof.conjugatesTori_points hc,
    DiagramGeometricClassProof.conjugatesTori_points hc, smul_mul', smul_mul', smul_inv',
    ← affinePointsTarget_galois]
  exact hm σ _

/-- Points of an isomorphism followed by its inverse. -/
theorem affinePointsTarget_inv_hom {G G' : GroupScheme (Spec (CommRingCat.of F))} (e : G ≅ G')
    (x : G.affinePoints A) :
    G'.affinePointsTarget e.inv A (G.affinePointsTarget e.hom A x) = x := by
  rw [← DiagramGeometricClassProof.affinePointsTarget_comp, e.hom_inv_id]
  rfl

/-- Points of the inverse of an isomorphism followed by it. -/
theorem affinePointsTarget_hom_inv {G G' : GroupScheme (Spec (CommRingCat.of F))} (e : G ≅ G')
    (x : G'.affinePoints A) :
    G.affinePointsTarget e.hom A (G'.affinePointsTarget e.inv A x) = x :=
  affinePointsTarget_inv_hom e.symm x

/-- Points of a triple composite. -/
theorem points_comp3 {X Y Z W : GroupScheme (Spec (CommRingCat.of F))}
    (f : GaloisPointComparison.baseChanged F K X ⟶ GaloisPointComparison.baseChanged F K Y)
    (g : GaloisPointComparison.baseChanged F K Y ⟶ GaloisPointComparison.baseChanged F K Z)
    (h : GaloisPointComparison.baseChanged F K Z ⟶ GaloisPointComparison.baseChanged F K W) (x : X.affinePoints A) :
    diagramExtensionPoints (f ≫ g ≫ h) x =
      diagramExtensionPoints h (diagramExtensionPoints g (diagramExtensionPoints f x)) := by
  rw [DiagramGeometricClassProof.diagramExtensionPoints_comp,
    DiagramGeometricClassProof.diagramExtensionPoints_comp]

/-- Points of the composite of an isomorphism of tori with the inverse of another. -/
theorem points_trans_symm {S S₀ T : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (𝕋).obj S ≅ (𝕋).obj T) (c₀ : (𝕋).obj S₀ ≅ (𝕋).obj T) (x : affinePoints S.toGrp A) :
    diagramExtensionPoints (G := S.toGrp) (H := S₀.toGrp)
        (CommGroupScheme.groupHom (c ≪≫ c₀.symm).hom) x =
      diagramExtensionPoints (G := T.toGrp) (H := S₀.toGrp) (CommGroupScheme.groupHom c₀.inv)
        (diagramExtensionPoints (G := S.toGrp) (H := T.toGrp)
          (CommGroupScheme.groupHom c.hom) x) :=
  DiagramGeometricClassProof.diagramExtensionPoints_comp (G := S.toGrp) (H := T.toGrp)
    (J := S₀.toGrp) (CommGroupScheme.groupHom c.hom) (CommGroupScheme.groupHom c₀.inv) x

/-- Points of an isomorphism of tori after its inverse. -/
theorem points_hom_inv {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (𝕋).obj S ≅ (𝕋).obj T) (v : affinePoints T.toGrp A) :
    diagramExtensionPoints (G := S.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.hom)
      (diagramExtensionPoints (G := T.toGrp) (H := S.toGrp) (CommGroupScheme.groupHom c.inv) v) =
        v := by
  have e := DiagramGeometricClassProof.diagramExtensionPoints_inv_hom c.symm v
  rwa [Iso.symm_inv, Iso.symm_hom] at e

/-- The kernel description of a diagram quotient transports along bijections
of points intertwining the automorphisms. -/
theorem isDiagramQuotient_transport {T U S U' : CommGroupScheme (Spec (CommRingCat.of F))}
    {α : Aut T.toGrp} {β : Aut S.toGrp}
    {q : affinePoints T.toGrp A →* affinePoints U.toGrp A} (hq : IsDiagramQuotient K α q)
    (e : affinePoints S.toGrp A →* affinePoints T.toGrp A) (e' : affinePoints T.toGrp A → affinePoints S.toGrp A)
    (he : ∀ x, e (e' x) = x) (he' : ∀ y, e' (e y) = y)
    (d : affinePoints U.toGrp A →* affinePoints U'.toGrp A) (d' : affinePoints U'.toGrp A → affinePoints U.toGrp A)
    (hd : ∀ x, d (d' x) = x) (hd' : ∀ y, d' (d y) = y)
    (Φ : affinePoints S.toGrp A →* affinePoints U'.toGrp A) (hΦ : ∀ y, Φ y = d (q (e y)))
    (hβ : ∀ y, e (affinePointsTarget S.toGrp β.asIso.hom A y) =
      affinePointsTarget T.toGrp α.asIso.hom A (e y)) :
    IsDiagramQuotient K β Φ := by
  have hdinj : Function.Injective d := fun x y h => by rw [← hd' x, h, hd']
  have heinj : Function.Injective e := fun x y h => by rw [← he' x, h, he']
  refine ⟨fun v => ?_, fun y => ?_⟩
  · obtain ⟨x, hx⟩ := hq.1 (d' v)
    exact ⟨e' x, by rw [hΦ, he, hx, hd]⟩
  · rw [hΦ, map_eq_one_iff d hdinj, hq.2 (e y)]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e' x, heinj ?_⟩
      rw [map_mul, map_inv, hβ, he, hx]
    · rintro ⟨y', rfl⟩
      exact ⟨e y', by rw [map_mul, map_inv, hβ]⟩

end Conj

section Group'

variable {M : Type*} [Group M]

/-- If the two twists `g g'⁻¹` and `k k'⁻¹` conjugate one element to `g y g⁻¹`,
conjugation by `k⁻¹ g` and by `k'⁻¹ g'` agree on `y`. -/
theorem conj_descends {g k g' k' y τ' : M}
    (hA : (g * g'⁻¹) * τ' * (g * g'⁻¹)⁻¹ = g * y * g⁻¹)
    (hB : (k * k'⁻¹) * τ' * (k * k'⁻¹)⁻¹ = g * y * g⁻¹) :
    (k⁻¹ * g) * y * (k⁻¹ * g)⁻¹ = (k'⁻¹ * g') * y * (k'⁻¹ * g')⁻¹ := by
  have h := conj_twist_eq hA hB
  have e : k'⁻¹ * g' * y * g'⁻¹ * k' = k⁻¹ * (g * y * g⁻¹) * k := by
    conv_rhs => rw [← h]
    group
  calc (k⁻¹ * g) * y * (k⁻¹ * g)⁻¹ = k⁻¹ * (g * y * g⁻¹) * k := by group
    _ = k'⁻¹ * g' * y * g'⁻¹ * k' := e.symm
    _ = (k'⁻¹ * g') * y * (k'⁻¹ * g')⁻¹ := by group

/-- Moving central factors through a twisted conjugation. -/
theorem twisted_shift {k z g₁ x θz θg₁ : M} (hz : ∀ v, z * v = v * z)
    (hθz : ∀ v, θz * v = v * θz) :
    (k * (z * g₁))⁻¹ * x * (k * (θz * θg₁)) =
      g₁⁻¹ * (k⁻¹ * (x * (z⁻¹ * θz)) * k) * θg₁ := by
  have h1 : z⁻¹ * (k⁻¹ * x * k) = (k⁻¹ * x * k) * z⁻¹ := inv_central hz _
  have h2 : (z⁻¹ * θz) * k = k * (z⁻¹ * θz) := by
    rw [mul_assoc, hθz k, ← mul_assoc, inv_central hz k, mul_assoc]
  calc (k * (z * g₁))⁻¹ * x * (k * (θz * θg₁))
      = g₁⁻¹ * (z⁻¹ * (k⁻¹ * x * k)) * θz * θg₁ := by group
    _ = g₁⁻¹ * ((k⁻¹ * x * k) * z⁻¹) * θz * θg₁ := by rw [h1]
    _ = g₁⁻¹ * (k⁻¹ * x * (k * (z⁻¹ * θz))) * θg₁ := by group
    _ = g₁⁻¹ * (k⁻¹ * x * ((z⁻¹ * θz) * k)) * θg₁ := by rw [h2]
    _ = g₁⁻¹ * (k⁻¹ * (x * (z⁻¹ * θz)) * k) * θg₁ := by group

/-- Conjugation by the inverse of `z r` with `z` central. -/
theorem conj_inv_central {z r u : M} (hz : ∀ v, z * v = v * z) :
    (z * r)⁻¹ * u * (z * r) = r⁻¹ * u * r := by
  have : z⁻¹ * u * z = u := by rw [inv_central hz u, inv_mul_cancel_right]
  calc (z * r)⁻¹ * u * (z * r) = r⁻¹ * (z⁻¹ * u * z) * r := by group
    _ = r⁻¹ * u * r := by rw [this]

end Group'

section Reference

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The reference automorphism on the reference torus. -/
theorem theta_t (D : DiagramReference F) (x : affinePoints D.T.toGrp 𝔸) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (affinePointsTarget D.T.toGrp D.t 𝔸 x) =
      affinePointsTarget D.T.toGrp D.t 𝔸 (affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 x) := by
  rw [← DiagramGeometricClassProof.affinePointsTarget_comp, D.restrict,
    DiagramGeometricClassProof.affinePointsTarget_comp]

/-- The reference automorphism fixes the image of the simply connected cover
of the neutral fixed group. -/
theorem theta_cover (D : DiagramReference F) (n : D.C.affinePoints 𝔸) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n) =
      D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n := by
  have e : (D.p ≫ D.i ≫ D.incl) ≫ D.θ.asIso.hom = D.p ≫ D.i ≫ D.incl := by
    rw [Category.assoc, Category.assoc, D.neutral.comp_eq]
  rw [← DiagramGeometricClassProof.affinePointsTarget_comp, e]

/-- The reference automorphism carries central points to central points. -/
theorem theta_central (D : DiagramReference F) {z : D.G.affinePoints 𝔸}
    (hz : ∀ v, z * v = v * z) (v : D.G.affinePoints 𝔸) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸 z * v = v * D.G.affinePointsTarget D.θ.asIso.hom 𝔸 z := by
  rw [← affinePointsTarget_hom_inv D.θ.asIso v, ← map_mul, ← map_mul, hz]

/-- The two rational maximal tori `S` and `S₀`, geometrically conjugate to the
reference torus by `g` and `k`, with the rational isomorphism `f : S ≅ S₀`. -/
theorem exists_tori (D : DiagramReference F) (g k : D.G.affinePoints 𝔸)
    (hw : ∀ σ : Ω ≃ₐ[F] Ω, ∃ w : MulAut (affinePoints D.T.toGrp 𝔸),
      (∀ x, affinePointsTarget D.T.toGrp D.t 𝔸 (w x) =
        MulAut.conj (g * (σ • g)⁻¹) (affinePointsTarget D.T.toGrp D.t 𝔸 x)) ∧
      (∀ x, affinePointsTarget D.T.toGrp D.t 𝔸 (w x) =
        MulAut.conj (k * (σ • k)⁻¹) (affinePointsTarget D.T.toGrp D.t 𝔸 x))) :
    ∃ (S S₀ : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ D.G)
      (s₀ : S₀.toGrp ⟶ D.G) (cS : (𝕋).obj S ≅ (𝕋).obj D.T) (c₀ : (𝕋).obj S₀ ≅ (𝕋).obj D.T)
      (f : S ≅ S₀),
      IsMaximalTorus s ∧ IsMaximalTorus s₀ ∧
      GeometricLie.ConjugatesTori Ω s D.t g cS ∧ GeometricLie.ConjugatesTori Ω s₀ D.t k c₀ ∧
      GeometricLie.ConjugatesTori Ω s s₀ (k⁻¹ * g) (cS ≪≫ c₀.symm) ∧
      (𝕋).mapIso f = cS ≪≫ c₀.symm ∧
      (𝔹).map (CommGroupScheme.groupHom f.hom) = CommGroupScheme.groupHom (cS ≪≫ c₀.symm).hom := by
  have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  obtain ⟨S, s, cS, hmaxS, hcS⟩ := exists_conjugate_torus D.t D.maxT g fun σ y => by
    obtain ⟨w, hw1, -⟩ := hw σ
    exact ⟨w y, (hw1 y).trans (MulAut.conj_apply _ _)⟩
  obtain ⟨S₀, s₀, c₀, hmax₀, hc₀⟩ := exists_conjugate_torus D.t D.maxT k fun σ y => by
    obtain ⟨w, -, hw2⟩ := hw σ
    exact ⟨w y, (hw2 y).trans (MulAut.conj_apply _ _)⟩
  have : Smooth S.toGrp.X.hom := hmaxS.1.smooth
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hmaxS.1
  have : IsAffine S₀.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hmax₀.1
  have hc : GeometricLie.ConjugatesTori Ω s s₀ (k⁻¹ * g) (cS ≪≫ c₀.symm) := by
    refine conjugatesTori_of_points fun a => ?_
    rw [points_trans_symm, conjugatesTori_inv_points hc₀,
      DiagramGeometricClassProof.conjugatesTori_points hcS]
    group
  obtain ⟨f, hf1, hf2⟩ := exists_iso_of_conj hmax₀.2.1 hc fun σ y => by
    obtain ⟨w, hw1, hw2⟩ := hw σ
    have hA := hw1 (w.symm (diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
      (CommGroupScheme.groupHom cS.hom) y))
    have hB := hw2 (w.symm (diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
      (CommGroupScheme.groupHom cS.hom) y))
    rw [MulEquiv.apply_symm_apply, DiagramGeometricClassProof.conjugatesTori_points hcS,
      MulAut.conj_apply] at hA hB
    rw [smul_mul', smul_inv']
    exact conj_descends hA.symm hB.symm
  exact ⟨S, S₀, s, s₀, cS, c₀, f, hmaxS, hmax₀, hcS, hc₀, hc, hf1, hf2⟩

/-- The reference automorphism restricts to the torus `S₀`, which `k` conjugates
to the reference torus, when `k` is fixed by it. -/
theorem exists_restrict (D : DiagramReference F) {S₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    {s₀ : S₀.toGrp ⟶ D.G} (hmax₀ : IsMaximalTorus s₀) {k : D.G.affinePoints 𝔸}
    (hk : D.G.affinePointsTarget D.θ.asIso.hom 𝔸 k = k)
    {c₀ : (𝕋).obj S₀ ≅ (𝕋).obj D.T} (hc₀ : GeometricLie.ConjugatesTori Ω s₀ D.t k c₀) :
    ∃ β₀ : S₀.toGrp ≅ S₀.toGrp, s₀ ≫ D.θ.asIso.hom = β₀.hom ≫ s₀ := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  have : Smooth S₀.toGrp.X.hom := hmax₀.1.smooth
  have hs₀ : ∀ x, affinePointsTarget S₀.toGrp s₀ 𝔸 x = k⁻¹ * affinePointsTarget D.T.toGrp D.t 𝔸
      (diagramExtensionPoints (G := S₀.toGrp) (H := D.T.toGrp)
        (CommGroupScheme.groupHom c₀.hom) x) * k := by
    intro x
    rw [DiagramGeometricClassProof.conjugatesTori_points hc₀]
    group
  have hk' : D.G.affinePointsTarget D.θ.asIso.inv 𝔸 k = k := by
    have := affinePointsTarget_inv_hom D.θ.asIso k
    rwa [hk] at this
  have hαt : ∀ v, D.G.affinePointsTarget D.θ.asIso.inv 𝔸 (affinePointsTarget D.T.toGrp D.t 𝔸 v) =
      affinePointsTarget D.T.toGrp D.t 𝔸 (affinePointsTarget D.T.toGrp D.α.asIso.inv 𝔸 v) := by
    intro v
    have := affinePointsTarget_inv_hom D.θ.asIso
      (affinePointsTarget D.T.toGrp D.t 𝔸 (affinePointsTarget D.T.toGrp D.α.asIso.inv 𝔸 v))
    rw [theta_t, affinePointsTarget_hom_inv] at this
    exact this
  refine exists_restrictIso s₀ hmax₀.2.1 D.θ.asIso
    (fun x => ⟨diagramExtensionPoints (G := D.T.toGrp) (H := S₀.toGrp)
      (CommGroupScheme.groupHom c₀.inv) (affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸
        (diagramExtensionPoints (G := S₀.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom c₀.hom) x)), ?_⟩)
    (fun x => ⟨diagramExtensionPoints (G := D.T.toGrp) (H := S₀.toGrp)
      (CommGroupScheme.groupHom c₀.inv) (affinePointsTarget D.T.toGrp D.α.asIso.inv 𝔸
        (diagramExtensionPoints (G := S₀.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom c₀.hom) x)), ?_⟩)
  · rw [conjugatesTori_inv_points hc₀, DiagramGeometricClassProof.affinePointsTarget_comp, hs₀ x,
      map_mul, map_mul, map_inv, hk, theta_t]
  · rw [conjugatesTori_inv_points hc₀, DiagramGeometricClassProof.affinePointsTarget_comp, hs₀ x,
      map_mul, map_mul, map_inv, hk', hαt]

/-- The rational quotient map `π : S → U'`, descended from the geometric quotient
between the reference tori. -/
theorem exists_quotientMap (D : DiagramReference F)
    {S U' : CommGroupScheme (Spec (CommRingCat.of F))}
    {s : S.toGrp ⟶ D.G} {b : U'.toGrp ⟶ D.H} (hmaxS : IsMaximalTorus s)
    (hmaxU : IsMaximalTorus b) {g : D.G.affinePoints 𝔸} {r : D.H.affinePoints 𝔸}
    {cS : (𝕋).obj S ≅ (𝕋).obj D.T} {dU : (𝕋).obj U' ≅ (𝕋).obj D.U}
    (hcS : GeometricLie.ConjugatesTori Ω s D.t g cS)
    (hdU : GeometricLie.ConjugatesTori Ω b D.u r dU)
    (hw : ∀ σ : Ω ≃ₐ[F] Ω, ∃ w : MulAut (affinePoints D.T.toGrp 𝔸),
      (∀ x, affinePointsTarget D.T.toGrp D.t 𝔸 (w x) =
        MulAut.conj (g * (σ • g)⁻¹) (affinePointsTarget D.T.toGrp D.t 𝔸 x)) ∧
      (∀ x, affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ (w (σ • x))) =
        MulAut.conj (r * (σ • r)⁻¹)
          (σ • affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ x)))) :
    ∃ π : S.toGrp ⟶ U'.toGrp, (𝔹).map π =
      CommGroupScheme.groupHom cS.hom ≫ D.ξ ≫ CommGroupScheme.groupHom dU.inv := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  have : Smooth S.toGrp.X.hom := hmaxS.1.smooth
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hmaxS.1
  have : IsAffine U'.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hmaxU.1
  have key : ∀ y, diagramExtensionPoints (G := S.toGrp) (H := U'.toGrp)
      (CommGroupScheme.groupHom cS.hom ≫ D.ξ ≫ CommGroupScheme.groupHom dU.inv) y =
      diagramExtensionPoints (G := D.U.toGrp) (H := U'.toGrp) (CommGroupScheme.groupHom dU.inv)
        (diagramExtensionPoints D.ξ (diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom cS.hom) y)) := fun y =>
    points_comp3 (X := S.toGrp) (Y := D.T.toGrp) (Z := D.U.toGrp) (W := U'.toGrp) _ _ _ y
  have hcomp : ∀ (σ : Ω ≃ₐ[F] Ω) y, diagramExtensionPoints (G := S.toGrp) (H := U'.toGrp)
      (CommGroupScheme.groupHom cS.hom ≫ D.ξ ≫ CommGroupScheme.groupHom dU.inv) (σ • y) =
      σ • diagramExtensionPoints (G := S.toGrp) (H := U'.toGrp)
        (CommGroupScheme.groupHom cS.hom ≫ D.ξ ≫ CommGroupScheme.groupHom dU.inv) y := by
    intro σ y
    obtain ⟨w, hw1, hw3⟩ := hw σ
    have hcσ : diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
        (CommGroupScheme.groupHom cS.hom) (σ • y) =
        w (σ • diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom cS.hom) y) := by
      apply DiagramGeometricClassProof.affinePointsTarget_injective D.t D.maxT.2.1
      rw [hw1, MulAut.conj_apply, affinePointsTarget_galois,
        DiagramGeometricClassProof.conjugatesTori_points hcS,
        DiagramGeometricClassProof.conjugatesTori_points hcS, smul_mul', smul_mul', smul_inv',
        ← affinePointsTarget_galois]
      group
    apply DiagramGeometricClassProof.affinePointsTarget_injective b hmaxU.2.1
    rw [key, key, affinePointsTarget_galois, conjugatesTori_inv_points hdU,
      conjugatesTori_inv_points hdU, hcσ, hw3, MulAut.conj_apply, smul_mul', smul_mul', smul_inv']
    group
  exact descend_of_points (X := S.toGrp) (Y := U'.toGrp) _ hcomp

end Reference

section Assembly

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The twisted-space equation for the rational base point: the conjugate of
`δ` by the lift `g₁'` is the left translate of the base point by the image of `a'`. -/
theorem delta_eq (O : DiagramOrigin Z B) {δ : X} {a : affinePoints D.T.toGrp 𝔸}
    {g k z g₁' : D.G.affinePoints 𝔸} {S S₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    {f : S ≅ S₀} {s₀ : S₀.toGrp ⟶ D.G} {cS : (𝕋).obj S ≅ (𝕋).obj D.T}
    {a' : affinePoints S.toGrp 𝔸} {ζ₀ : affinePoints D.T.toGrp 𝔸}
    (hδe : δ = B.conj g (B.left (affinePointsTarget D.T.toGrp D.t 𝔸 a) O.δ))
    (hk : D.G.affinePointsTarget D.θ.asIso.hom 𝔸 k = k) (hz : ∀ v, z * v = v * z)
    (hg : k⁻¹ * g = z * g₁')
    (hs₀f : ∀ y, affinePointsTarget S₀.toGrp s₀ 𝔸
      (affinePointsTarget S.toGrp (CommGroupScheme.groupHom f.hom) 𝔸 y) =
      k⁻¹ * affinePointsTarget D.T.toGrp D.t 𝔸 (diagramExtensionPoints (G := S.toGrp)
        (H := D.T.toGrp) (CommGroupScheme.groupHom cS.hom) y) * k)
    (hcSa : diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
      (CommGroupScheme.groupHom cS.hom) a' =
      a * (ζ₀⁻¹ * affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 ζ₀))
    (hζ₀ : affinePointsTarget D.T.toGrp D.t 𝔸 ζ₀ = z) :
    δ = B.conj g₁' (B.left (affinePointsTarget S.toGrp
      (CommGroupScheme.groupHom f.hom ≫ s₀) 𝔸 a') O.δ) := by
  have hθ : ∀ x, B.right O.δ x = B.left (D.G.affinePointsTarget D.θ.asIso.hom 𝔸 x) O.δ := by
    intro x
    have h1 : B.left (B.ad O.δ x) O.δ = B.right O.δ x := (B.chart O.δ).apply_symm_apply _
    have h2 : B.ad O.δ x = D.G.affinePointsTarget D.θ.asIso.hom 𝔸 x :=
      DFunLike.congr_fun O.action x
    rw [← h1, h2]
  have htζ : affinePointsTarget D.T.toGrp D.t 𝔸
      (ζ₀⁻¹ * affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 ζ₀) =
      z⁻¹ * D.G.affinePointsTarget D.θ.asIso.hom 𝔸 z := by
    rw [map_mul, map_inv, hζ₀, ← theta_t, hζ₀]
  rw [hδe, DiagramGeometricClassProof.conj_left B hθ, DiagramGeometricClassProof.conj_left B hθ,
    DiagramGeometricClassProof.affinePointsTarget_comp, hs₀f, hcSa]
  congr 1
  have hg2 : g = k * (z * g₁') := by rw [← hg]; group
  rw [hg2, map_mul (D.G.affinePointsTarget D.θ.asIso.hom 𝔸) k,
    map_mul (D.G.affinePointsTarget D.θ.asIso.hom 𝔸) z, hk,
    map_mul (affinePointsTarget D.T.toGrp D.t 𝔸) a, htζ]
  exact twisted_shift hz (theta_central D hz)

/-- The endoscopic equation for the rational base point: `gamma` is the image
of `a'` under the composite of `π` and the embedding `b`. -/
theorem gamma_eq {gamma h z' r : D.H.affinePoints 𝔸} {a : affinePoints D.T.toGrp 𝔸}
    {U' : CommGroupScheme (Spec (CommRingCat.of F))} {b : U'.toGrp ⟶ D.H}
    {dU : (𝕋).obj U' ≅ (𝕋).obj D.U} (hdU : GeometricLie.ConjugatesTori Ω b D.u r dU)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {π : S.toGrp ⟶ U'.toGrp}
    {a' : affinePoints S.toGrp 𝔸}
    (hπa : affinePointsTarget S.toGrp π 𝔸 a' =
      diagramExtensionPoints (G := D.U.toGrp) (H := U'.toGrp) (CommGroupScheme.groupHom dU.inv)
        (diagramExtensionPoints D.ξ a))
    (hz' : ∀ v, z' * v = v * z') (hh : h⁻¹ = z' * r)
    (hγe : gamma = MulAut.conj h
      (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ a))) :
    gamma = affinePointsTarget S.toGrp (π ≫ b) 𝔸 a' := by
  have e := conj_inv_central (u := affinePointsTarget D.U.toGrp D.u 𝔸
    (diagramExtensionPoints D.ξ a)) (r := r) hz'
  rw [← hh, inv_inv] at e
  have e7 := conjugatesTori_inv_points hdU (diagramExtensionPoints D.ξ a)
  refine hγe.trans ?_
  rw [MulAut.conj_apply, e, DiagramGeometricClassProof.affinePointsTarget_comp, hπa, e7]

/-- A regular geometric pair is joined by a rational diagram. -/
theorem forward (hT : DiagramMatchingTransportStatement.{v}) (hpin : D.HasPinning)
    (hreg : HasFixedRegularDirection D.t D.α) (O : DiagramOrigin Z B)
    (gamma : D.H.affinePoints 𝔸) (δ : X)
    (hγ : Z.RationalH gamma) (hδ : Z.Rational ((B.chart O.δ).symm δ))
    (hcγ : IsMulCommutative (Subgroup.centralizer ({gamma} : Set _)))
    (hcδ : IsMulCommutative (B.centralizer δ)) (h : O.GeometricPair gamma δ) :
    δ ∈ O.diagramLocus gamma := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  have : Infinite Ω := DiagramGeometricClassProof.infinite_separableClosure
  have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : Smooth D.H.X.hom := D.redH.smooth
  obtain ⟨a, g, h, hδe, hγe⟩ := h
  obtain ⟨c, hc⟩ := hT hpin hreg O gamma δ hγ hδ hcγ hcδ a g h⁻¹ hδe (by rw [inv_inv]; exact hγe)
  -- the tori `S` and `S₀` with the rational isomorphism `f`
  obtain ⟨S, S₀, s, s₀, cS, c₀, f, hmaxS, hmax₀, hcS, hc₀, hcS₀, hf1, hf2⟩ :=
    exists_tori D g (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 c) fun σ => by
      obtain ⟨w, h1, h2, -⟩ := hc σ
      exact ⟨w, h1, h2⟩
  set k := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 c with hk_def
  -- lifts to the simply connected covers, up to central elements
  obtain ⟨Gder, Gsc, jG, lG, coverG⟩ := simplyConnectedDerivedCoverExistence F D.G D.redG
  obtain ⟨g₁, z, hz, hg⟩ : ∃ (g₁ : Gsc.affinePoints 𝔸) (z : D.G.affinePoints 𝔸),
      (∀ v, z * v = v * z) ∧ k⁻¹ * g = z * Gsc.affinePointsTarget (lG ≫ jG) 𝔸 g₁ := by
    obtain ⟨g₁, z, hzc, hg⟩ := coverG.exists_central_mul_lift (K := Ω) (k⁻¹ * g)
    exact ⟨g₁, z, fun v => (GroupScheme.commute_of_mem_center hzc v).eq, hg⟩
  obtain ⟨r₁, z', hz', hh⟩ : ∃ (r₁ : D.Hsc.affinePoints 𝔸) (z' : D.H.affinePoints 𝔸),
      (∀ v, z' * v = v * z') ∧ h⁻¹ = z' * D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 r₁ := by
    obtain ⟨r₁, z', hzc, hh⟩ := D.coverH.exists_central_mul_lift (K := Ω) h⁻¹
    exact ⟨r₁, z', fun v => (GroupScheme.commute_of_mem_center hzc v).eq, hh⟩
  set g₁' := Gsc.affinePointsTarget (lG ≫ jG) 𝔸 g₁ with hg₁'
  set r := D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 r₁ with hr
  have hw3 : ∀ σ : Ω ≃ₐ[F] Ω, ∃ w : MulAut (affinePoints D.T.toGrp 𝔸),
      (∀ x, affinePointsTarget D.T.toGrp D.t 𝔸 (w x) =
        MulAut.conj (g * (σ • g)⁻¹) (affinePointsTarget D.T.toGrp D.t 𝔸 x)) ∧
      (∀ x, affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ (w (σ • x))) =
        MulAut.conj (r * (σ • r)⁻¹)
          (σ • affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ x))) := by
    intro σ
    obtain ⟨w, h1, -, h3⟩ := hc σ
    refine ⟨w, h1, fun x => ?_⟩
    rw [h3 x, MulAut.conj_apply, MulAut.conj_apply, hh, conj_twist_central hz']
  -- the endoscopic torus
  obtain ⟨U', b, dU, hmaxU, hdU⟩ := exists_conjugate_torus D.u D.maxU r fun σ y => by
    obtain ⟨w, -, h3⟩ := hw3 σ
    obtain ⟨x, hx⟩ := D.quotient.1 (σ⁻¹ • y)
    refine ⟨diagramExtensionPoints D.ξ (w (σ • x)), ?_⟩
    rw [h3 x, hx, affinePointsTarget_galois, smul_inv_smul, MulAut.conj_apply]
  have : Smooth S.toGrp.X.hom := hmaxS.1.smooth
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hmaxS.1
  -- the automorphism `β` of `S`
  have hk : D.G.affinePointsTarget D.θ.asIso.hom 𝔸 k = k := theta_cover D c
  obtain ⟨β₀, hβ₀⟩ := exists_restrict D hmax₀ hk hc₀
  let fG : S.toGrp ≅ S₀.toGrp := ⟨CommGroupScheme.groupHom f.hom, CommGroupScheme.groupHom f.inv,
    congrArg Additive.toMul f.hom_inv_id, congrArg Additive.toMul f.inv_hom_id⟩
  let β : Aut S.toGrp := Aut.of (fG ≪≫ β₀ ≪≫ fG.symm)
  have hrestrict : (CommGroupScheme.groupHom f.hom ≫ s₀) ≫ D.θ.asIso.hom =
      β.asIso.hom ≫ CommGroupScheme.groupHom f.hom ≫ s₀ := by
    change (fG.hom ≫ s₀) ≫ D.θ.asIso.hom = (fG.hom ≫ β₀.hom ≫ fG.inv) ≫ fG.hom ≫ s₀
    simp only [Category.assoc, hβ₀, Iso.inv_hom_id_assoc]
  have hfp : ∀ y, affinePointsTarget S.toGrp (CommGroupScheme.groupHom f.hom) 𝔸 y =
      diagramExtensionPoints (G := D.T.toGrp) (H := S₀.toGrp) (CommGroupScheme.groupHom c₀.inv)
        (diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom cS.hom) y) := by
    intro y
    rw [DiagramGeometricClassProof.affinePointsTarget_eq_diagramExtensionPoints, hf2,
      points_trans_symm]
  have hs₀f : ∀ y, affinePointsTarget S₀.toGrp s₀ 𝔸
      (affinePointsTarget S.toGrp (CommGroupScheme.groupHom f.hom) 𝔸 y) =
      k⁻¹ * affinePointsTarget D.T.toGrp D.t 𝔸 (diagramExtensionPoints (G := S.toGrp)
        (H := D.T.toGrp) (CommGroupScheme.groupHom cS.hom) y) * k := by
    intro y
    rw [hfp, conjugatesTori_inv_points hc₀]
  have hβp : ∀ y, diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
      (CommGroupScheme.groupHom cS.hom) (affinePointsTarget S.toGrp β.asIso.hom 𝔸 y) =
      affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 (diagramExtensionPoints (G := S.toGrp)
        (H := D.T.toGrp) (CommGroupScheme.groupHom cS.hom) y) := by
    intro y
    have e1 : affinePointsTarget S.toGrp
        ((CommGroupScheme.groupHom f.hom ≫ s₀) ≫ D.θ.asIso.hom) 𝔸 y =
        affinePointsTarget S.toGrp (β.asIso.hom ≫ CommGroupScheme.groupHom f.hom ≫ s₀) 𝔸 y := by
      rw [hrestrict]
    simp only [DiagramGeometricClassProof.affinePointsTarget_comp] at e1
    rw [hs₀f, hs₀f, map_mul, map_mul, map_inv, hk, theta_t] at e1
    apply DiagramGeometricClassProof.affinePointsTarget_injective D.t D.maxT.2.1
    exact (mul_left_cancel (mul_right_cancel e1)).symm
  have hβK : (𝔹).map β.asIso.hom = CommGroupScheme.groupHom cS.hom ≫
      (𝔹).map D.α.asIso.hom ≫ CommGroupScheme.groupHom cS.inv := by
    refine hom_ext_of_points (X := S.toGrp) (Y := S.toGrp) fun y => ?_
    rw [← DiagramGeometricClassProof.affinePointsTarget_eq_diagramExtensionPoints]
    refine Eq.trans ?_ (points_comp3 (X := S.toGrp) (Y := D.T.toGrp) (Z := D.T.toGrp)
      (W := S.toGrp) _ _ _ y).symm
    rw [← DiagramGeometricClassProof.affinePointsTarget_eq_diagramExtensionPoints, ← hβp,
      DiagramGeometricClassProof.diagramExtensionPoints_inv_hom]
  -- the fixed torus `W`
  obtain ⟨W, w, hWt, hfix, hcent⟩ :=
    exists_fixedTorus s hmaxS β (hasFixedRegularDirection_transport hcS hβK hreg)
  -- the quotient map `π`
  obtain ⟨π, hπ⟩ := exists_quotientMap D hmaxS hmaxU hcS hdU hw3
  let cSG : (𝔹).obj S.toGrp ≅ (𝔹).obj D.T.toGrp := ⟨CommGroupScheme.groupHom cS.hom,
    CommGroupScheme.groupHom cS.inv, congrArg Additive.toMul cS.hom_inv_id,
    congrArg Additive.toMul cS.inv_hom_id⟩
  let c₀G : (𝔹).obj S₀.toGrp ≅ (𝔹).obj D.T.toGrp := ⟨CommGroupScheme.groupHom c₀.hom,
    CommGroupScheme.groupHom c₀.inv, congrArg Additive.toMul c₀.hom_inv_id,
    congrArg Additive.toMul c₀.inv_hom_id⟩
  let dUG : (𝔹).obj U'.toGrp ≅ (𝔹).obj D.U.toGrp := ⟨CommGroupScheme.groupHom dU.hom,
    CommGroupScheme.groupHom dU.inv, congrArg Additive.toMul dU.hom_inv_id,
    congrArg Additive.toMul dU.inv_hom_id⟩
  have hcompare : (𝔹).map π = (𝔹).map (CommGroupScheme.groupHom f.hom) ≫
      CommGroupScheme.groupHom c₀.hom ≫ D.ξ ≫ CommGroupScheme.groupHom dU.inv := by
    have e2 : (𝔹).map fG.hom = cSG.hom ≫ c₀G.inv := hf2
    have e3 : (𝔹).map π = cSG.hom ≫ D.ξ ≫ dUG.inv := hπ
    change (𝔹).map π = (𝔹).map fG.hom ≫ c₀G.hom ≫ D.ξ ≫ dUG.inv
    rw [e3, e2, Category.assoc, Iso.inv_hom_id_assoc]
  have hπp : ∀ y, affinePointsTarget S.toGrp π 𝔸 y =
      diagramExtensionPoints (G := D.U.toGrp) (H := U'.toGrp) (CommGroupScheme.groupHom dU.inv)
        (diagramExtensionPoints D.ξ (diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom cS.hom) y)) := by
    intro y
    rw [DiagramGeometricClassProof.affinePointsTarget_eq_diagramExtensionPoints, hπ]
    exact points_comp3 (X := S.toGrp) (Y := D.T.toGrp) (Z := D.U.toGrp) (W := U'.toGrp) _ _ _ y
  have hquot : IsDiagramQuotient Ω β (affinePointsTarget S.toGrp π 𝔸) :=
    isDiagramQuotient_transport D.quotient
      (diagramExtensionPoints (G := S.toGrp) (H := D.T.toGrp) (CommGroupScheme.groupHom cS.hom))
      (diagramExtensionPoints (G := D.T.toGrp) (H := S.toGrp) (CommGroupScheme.groupHom cS.inv))
      (points_hom_inv cS) (DiagramGeometricClassProof.diagramExtensionPoints_inv_hom cS)
      (diagramExtensionPoints (G := D.U.toGrp) (H := U'.toGrp) (CommGroupScheme.groupHom dU.inv))
      (diagramExtensionPoints (G := U'.toGrp) (H := D.U.toGrp) (CommGroupScheme.groupHom dU.hom))
      (DiagramGeometricClassProof.diagramExtensionPoints_inv_hom dU) (points_hom_inv dU)
      _ hπp hβp
  -- the first conjugation, by the image of `g₁`
  have hfirst : GeometricLie.ConjugatesTori Ω s s₀ g₁' ((𝕋).mapIso f) := by
    rw [hf1]
    refine conjugatesTori_of_points fun y => ?_
    rw [DiagramGeometricClassProof.conjugatesTori_points hcS₀, ← conj_central_mul (y := g₁') hz,
      ← hg]
  -- the rational base point `a'`
  obtain ⟨ζ₀, hζ₀⟩ := DiagramGeometricClassProof.mem_range_of_commute D.redG D.t D.maxT z
    (fun v => hz _)
  have hqζ : diagramExtensionPoints D.ξ
      (ζ₀⁻¹ * affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 ζ₀) = 1 :=
    (D.quotient.2 _).mpr ⟨ζ₀⁻¹, by rw [map_inv, inv_inv]⟩
  obtain ⟨a', hcSa⟩ : ∃ a' : affinePoints S.toGrp 𝔸, diagramExtensionPoints (G := S.toGrp)
      (H := D.T.toGrp) (CommGroupScheme.groupHom cS.hom) a' =
      a * (ζ₀⁻¹ * affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 ζ₀) := ⟨_, points_hom_inv cS _⟩
  have hπa : affinePointsTarget S.toGrp π 𝔸 a' =
      diagramExtensionPoints (G := D.U.toGrp) (H := U'.toGrp) (CommGroupScheme.groupHom dU.inv)
        (diagramExtensionPoints D.ξ a) := by
    rw [hπp, hcSa, map_mul (diagramExtensionPoints D.ξ) a, hqζ, mul_one]
  exact ⟨⟨S, S₀, U', W, s, s₀, b, w, hmaxS, hmax₀, hmaxU, hWt, hcent, Gder, Gsc, jG, lG, coverG,
    g₁, c, r₁, f, c₀, dU, hfirst, hc₀, hdU, β, hrestrict, hfix, π, hcompare, hquot⟩,
    hγ, hδ, a', delta_eq O hδe hk hz hg hs₀f hcSa hζ₀, gamma_eq hdU hπa hz' hh hγe⟩

end Assembly

end DiagramExistence

end Langlands.Endoscopy.Weighted
