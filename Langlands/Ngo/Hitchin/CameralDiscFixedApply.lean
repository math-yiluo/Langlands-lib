import Langlands.Ngo.Hitchin.CameralDiscFixed

/-! # The normalized fixed torus on a completed disc, on points

`SplitComponent.discFixedPointIso` on points. `SplitComponent.discFixedPointLift` is the
equivariant character of the pulled back normalization that extends the character of a point on
the pulled back marked component; the image of a point is the restriction along `f` of this
character, and of any equivariant character with the same restriction to the marked
component. -/

noncomputable section
universe u w e d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open CommRingCat (ofHom)
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

variable {R : Type u} [CommRing R] {B : Type u} [CommRing B] [Algebra R B] {G : Type*} [Group G]
  (ρ : G →* (B →ₐ[R] B)) {X : Type u} [AddCommGroup X]

/-- Transport between point functors of equal lattice actions keeps the characters. -/
theorem eqToHom_app_apply {τ₁ τ₂ : G →* (X ≃ₗ[ℤ] X)} (h' : τ₁ = τ₂)
    (h : pointFunctor ρ τ₁ = pointFunctor ρ τ₂) (A : CommAlgCat.{u} (CommRingCat.of R))
    (χ : points ρ τ₁ A) (x : Multiplicative X) :
    ((((eqToHom h).app A) χ : points ρ τ₂ A).1 x : B ⊗[R] A) = χ.1 x := by
  subst h'
  rfl

end Langlands.GroupScheme.FixedWeil

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- A composite of isomorphisms of group valued functors of the shape of
`SplitComponent.discFixedPointIso`, on an element whose image under the inverted factor is
known. -/
theorem isoChain_hom_app {C : Type*} [Category C] {F₀ F₁ F₂ F₃ F₄ F₅ : C ⥤ GrpCat.{u}}
    (c : F₀ ≅ F₁) (h₁ : F₁ = F₂) (Φ : F₃ ≅ F₂) (Ψ : F₃ ≅ F₄) (h₂ : F₄ = F₅) (A : C)
    (x : F₀.obj A) (χ : F₃.obj A) (hχ : Φ.hom.app A χ = (eqToHom h₁).app A (c.hom.app A x)) :
    (c ≪≫ eqToIso h₁ ≪≫ Φ.symm ≪≫ Ψ ≪≫ eqToIso h₂).hom.app A x =
      (eqToHom h₂).app A (Ψ.hom.app A χ) := by
  have hinv : Φ.inv.app A (Φ.hom.app A χ) = χ :=
    ConcreteCategory.congr_hom (Φ.hom_inv_id_app A) χ
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [← hχ, hinv]

section Presentation
variable {Y Z : Scheme.{u}} (p : Z ⟶ Y) [IsAffineHom p] {R : Type u} [CommRing R]
  (b₀ : Spec (CommRingCat.of R) ⟶ Y) {G : Type*} [Group G] (σ : G →* Aut (Over.mk p))
  {B' : Type u} [CommRing B'] [Algebra R B'] (f : Spec (CommRingCat.of B') ⟶ Z)
  (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀)
  {H : Type*} [Group H] (ι : H →* G) (ρ' : H →* (B' →ₐ[R] B'))
  {X : Type u} [AddCommGroup X] (τ : G →* (X ≃ₗ[ℤ] X))

/-- The isomorphism of an induced presentation restricts characters along `f`. -/
theorem inducedPresentationIso_hom_app_apply
    (hfρ : ∀ h, f ≫ (σ (ι h)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (ρ' h).toRingHom) ≫ f)
    (hp : IsInducedPresentation p b₀ σ f hf ι) (A : CommAlgCat.{u} (CommRingCat.of R))
    (χ : FixedWeil.points (coverAction p b₀ σ) τ A) (x : Multiplicative X) :
    ((((inducedPresentationIso p b₀ σ f hf ι ρ' τ hfρ hp).hom.app A) χ :
        FixedWeil.points ρ' (τ.comp ι) A).1 x : B' ⊗[R] A) =
      Algebra.TensorProduct.map (coverRestrict p b₀ f hf) (AlgHom.id R A) (χ.1 x) :=
  rfl

/-- Transported along an equality of lattice actions, the isomorphism of an induced
presentation still restricts characters along `f`. -/
theorem eqToHom_inducedPresentationIso_apply
    (hfρ : ∀ h, f ≫ (σ (ι h)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (ρ' h).toRingHom) ≫ f)
    (hp : IsInducedPresentation p b₀ σ f hf ι) {τ' : H →* (X ≃ₗ[ℤ] X)} (h' : τ.comp ι = τ')
    (h : FixedWeil.pointFunctor ρ' (τ.comp ι) = FixedWeil.pointFunctor ρ' τ')
    (A : CommAlgCat.{u} (CommRingCat.of R))
    (χ : FixedWeil.points (coverAction p b₀ σ) τ A) (x : Multiplicative X) :
    Units.val (((eqToHom h).app A ((inducedPresentationIso p b₀ σ f hf ι ρ' τ hfρ hp).hom.app A χ) :
        FixedWeil.points ρ' τ' A).1 x) =
      Algebra.TensorProduct.map (coverRestrict p b₀ f hf) (AlgHom.id R A) (χ.1 x) := by
  subst h'
  rfl

/-- On points, a composite of the shape of `SplitComponent.discFixedPointIso`: identify with
one induced presentation, invert it, apply another. The image of `x` is the restriction along
the second map of any character `χ` whose restriction along the first map is `c x`. -/
theorem presentationChain_apply {B₁ B₂ : Type u} [CommRing B₁] [Algebra R B₁] [CommRing B₂]
    [Algebra R B₂] {f₁ : Spec (CommRingCat.of B₁) ⟶ Z} {f₂ : Spec (CommRingCat.of B₂) ⟶ Z}
    {hf₁ : f₁ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B₁)) ≫ b₀}
    {hf₂ : f₂ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B₂)) ≫ b₀}
    {H₁ H₂ : Type*} [Group H₁] [Group H₂] {ι₁ : H₁ →* G} {ι₂ : H₂ →* G}
    {ρ₁ : H₁ →* (B₁ →ₐ[R] B₁)} {ρ₂ : H₂ →* (B₂ →ₐ[R] B₂)}
    {hfρ₁ : ∀ h, f₁ ≫ (σ (ι₁ h)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (ρ₁ h).toRingHom) ≫ f₁}
    {hfρ₂ : ∀ h, f₂ ≫ (σ (ι₂ h)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (ρ₂ h).toRingHom) ≫ f₂}
    {hp₁ : IsInducedPresentation p b₀ σ f₁ hf₁ ι₁} {hp₂ : IsInducedPresentation p b₀ σ f₂ hf₂ ι₂}
    {F₀ : CommAlgCat.{u} (CommRingCat.of R) ⥤ GrpCat.{u}} {τ₁ : H₁ →* (X ≃ₗ[ℤ] X)}
    {τ₂ : H₂ →* (X ≃ₗ[ℤ] X)} (c : F₀ ≅ FixedWeil.pointFunctor ρ₁ τ₁) (h₁' : τ₁ = τ.comp ι₁)
    (h₁ : FixedWeil.pointFunctor ρ₁ τ₁ = FixedWeil.pointFunctor ρ₁ (τ.comp ι₁))
    (h₂' : τ.comp ι₂ = τ₂) (h₂ : FixedWeil.pointFunctor ρ₂ (τ.comp ι₂) = FixedWeil.pointFunctor ρ₂ τ₂)
    (A : CommAlgCat.{u} (CommRingCat.of R)) (x : F₀.obj A)
    (χ : FixedWeil.points (coverAction p b₀ σ) τ A)
    (hχ : ∀ m, Algebra.TensorProduct.map (coverRestrict p b₀ f₁ hf₁) (AlgHom.id R A) (χ.1 m) =
      Units.val ((c.hom.app A x : FixedWeil.points ρ₁ τ₁ A).1 m)) (m : Multiplicative X) :
    Units.val (((c ≪≫ eqToIso h₁ ≪≫ (inducedPresentationIso p b₀ σ f₁ hf₁ ι₁ ρ₁ τ hfρ₁ hp₁).symm ≪≫
      inducedPresentationIso p b₀ σ f₂ hf₂ ι₂ ρ₂ τ hfρ₂ hp₂ ≪≫ eqToIso h₂).hom.app A x :
        FixedWeil.points ρ₂ τ₂ A).1 m) =
      Algebra.TensorProduct.map (coverRestrict p b₀ f₂ hf₂) (AlgHom.id R A) (χ.1 m) := by
  subst h₁' h₂'
  have hx : (inducedPresentationIso p b₀ σ f₁ hf₁ ι₁ ρ₁ τ hfρ₁ hp₁).hom.app A χ =
      (eqToHom h₁).app A (c.hom.app A x) := by
    apply Subtype.ext
    exact MonoidHom.ext fun m => Units.ext (hχ m)
  rw [isoChain_hom_app c h₁ _ _ h₂ A x χ hx]
  rfl

end Presentation

namespace SplitComponent
open ComponentDeck

attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} {δ : D →* R.Aut}
  {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
  (A : SplitComponent X π F α hπ a t r L)
  (b₀ : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X (Over.mk s)).left)
  {I : Type d} [Fintype I] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)
  (γ : toralInvariants k R →ₐ[k] PowerSeries k)
  (f : Spec (CommRingCat.of (Local.normalizedCameral γ)) ⟶ A.Z)
  (hf : f ≫ A.ν ≫ (splitCameralCover X P π a).hom =
    Spec.map (ofHom (algebraMap (PowerSeries k) (Local.normalizedCameral γ))) ≫ b₀)
  (hfρ : ∀ w : R.weylGroup, f ≫ (A.τ (SemidirectProduct.inl w)⁻¹).asIso.hom.left =
    Spec.map (ofHom (Local.normalizedAction γ w).toRingHom) ≫ f)

/-- The equivariant character of the pulled back normalization that extends the character of a
point of `J♭` on the pulled back marked component: the inverse of the induced presentation of
the marked component, applied to the character `coverFixedPointIso x`. -/
def discFixedPointLift [IsAffineHom A.projection.left]
    [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)]
    (hc : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ
      (discComponentMap A b₀) (discComponentMap_comp A b₀) L.2.subtype)
    (A' : CommAlgCat.{u} (CommRingCat.of (PowerSeries k)))
    (x : (GroupScheme.affinePointFunctor
      ((CommGroupScheme.baseChange b₀).obj (Q.fixedGroup (A.fixedAction δ E U b))).toGrp).obj A') :
    FixedWeil.points (coverAction (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ)
      (contragredient R.toPerfPair (cameralRepresentation δ)) A' :=
  (inducedPresentationIso _ b₀ A.τ _ _ L.2.subtype _
      (contragredient R.toPerfPair (cameralRepresentation δ)) (discComponentMap_deck A b₀)
      hc).inv.app A'
    ((eqToHom (congrArg (FixedWeil.pointFunctor (coverAction A.projection.left b₀ A.deck))
      (contragredient_comp R.toPerfPair (cameralRepresentation δ) L.2.subtype).symm)).app A'
      ((coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair
        ((cameralRepresentation δ).comp L.2.subtype) Q).hom.app A' x))

/-- Restricted to the pulled back marked component, `discFixedPointLift x` is the character of
`x`. -/
theorem discFixedPointLift_restrict [IsAffineHom A.projection.left]
    [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)]
    (hc : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ
      (discComponentMap A b₀) (discComponentMap_comp A b₀) L.2.subtype)
    (A' : CommAlgCat.{u} (CommRingCat.of (PowerSeries k)))
    (x : (GroupScheme.affinePointFunctor
      ((CommGroupScheme.baseChange b₀).obj (Q.fixedGroup (A.fixedAction δ E U b))).toGrp).obj A')
    (m : Multiplicative M) :
    Algebra.TensorProduct.map (coverRestrict _ b₀ (discComponentMap A b₀)
        (discComponentMap_comp A b₀)) (AlgHom.id _ _) ((discFixedPointLift A b₀ E U b Q hc A' x).1 m) =
      Units.val (((coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair
        ((cameralRepresentation δ).comp L.2.subtype) Q).hom.app A' x :
          FixedWeil.points (coverAction A.projection.left b₀ A.deck)
            (contragredient R.toPerfPair ((cameralRepresentation δ).comp L.2.subtype)) A').1 m) := by
  have hinv := ConcreteCategory.congr_hom
    ((inducedPresentationIso _ b₀ A.τ _ _ L.2.subtype _
      (contragredient R.toPerfPair (cameralRepresentation δ)) (discComponentMap_deck A b₀)
      hc).inv_hom_id_app A')
    ((eqToHom (congrArg (FixedWeil.pointFunctor (coverAction A.projection.left b₀ A.deck))
      (contragredient_comp R.toPerfPair (cameralRepresentation δ) L.2.subtype).symm)).app A'
      ((coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair
        ((cameralRepresentation δ).comp L.2.subtype) Q).hom.app A' x))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
  rw [← inducedPresentationIso_hom_app_apply _ b₀ A.τ _ _ L.2.subtype _
    (contragredient R.toPerfPair (cameralRepresentation δ)) (discComponentMap_deck A b₀) hc]
  unfold discFixedPointLift
  rw [hinv]
  exact FixedWeil.eqToHom_app_apply _ (contragredient_comp R.toPerfPair _ _).symm _ A' _ m

set_option maxHeartbeats 6000000 in
/-- On points, `discFixedPointIso` restricts along `f` any equivariant character `χ` of the
pulled back normalization whose restriction to the pulled back marked component is the
character of the point. -/
theorem discFixedPointIso_hom_app [IsAffineHom A.projection.left]
    [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)]
    (hc : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ
      (discComponentMap A b₀) (discComponentMap_comp A b₀) L.2.subtype)
    (hn : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ f hf
      SemidirectProduct.inl)
    (A' : CommAlgCat.{u} (CommRingCat.of (PowerSeries k)))
    (x : (GroupScheme.affinePointFunctor
      ((CommGroupScheme.baseChange b₀).obj (Q.fixedGroup (A.fixedAction δ E U b))).toGrp).obj A')
    (χ : FixedWeil.points (coverAction (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ)
      (contragredient R.toPerfPair (cameralRepresentation δ)) A')
    (hχ : ∀ m : Multiplicative M,
      Algebra.TensorProduct.map (coverRestrict _ b₀ (discComponentMap A b₀)
        (discComponentMap_comp A b₀)) (AlgHom.id _ _) (χ.1 m) =
        Units.val (((coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair
          ((cameralRepresentation δ).comp L.2.subtype) Q).hom.app A' x :
            FixedWeil.points (coverAction A.projection.left b₀ A.deck)
              (contragredient R.toPerfPair ((cameralRepresentation δ).comp L.2.subtype)) A').1 m))
    (m : Multiplicative M) :
    Units.val (((discFixedPointIso A b₀ E U b Q γ f hf hfρ hc hn).hom.app A' x :
        FixedWeil.points (Local.normalizedAction γ) (Local.characterAction R) A').1 m) =
      Algebra.TensorProduct.map (coverRestrict _ b₀ f hf) (AlgHom.id _ _) (χ.1 m) :=
  presentationChain_apply _ b₀ A.τ (contragredient R.toPerfPair (cameralRepresentation δ))
    (coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair
      ((cameralRepresentation δ).comp L.2.subtype) Q)
    (contragredient_comp R.toPerfPair (cameralRepresentation δ) L.2.subtype).symm _
    (contragredient_cameral_inl δ) _ A' x χ hχ m

/-- On points, `discFixedPointIso` is the restriction along `f` of `discFixedPointLift`. -/
theorem discFixedPointIso_hom_app_lift [IsAffineHom A.projection.left]
    [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)]
    (hc : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ
      (discComponentMap A b₀) (discComponentMap_comp A b₀) L.2.subtype)
    (hn : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ f hf
      SemidirectProduct.inl)
    (A' : CommAlgCat.{u} (CommRingCat.of (PowerSeries k)))
    (x : (GroupScheme.affinePointFunctor
      ((CommGroupScheme.baseChange b₀).obj (Q.fixedGroup (A.fixedAction δ E U b))).toGrp).obj A')
    (m : Multiplicative M) :
    Units.val (((discFixedPointIso A b₀ E U b Q γ f hf hfρ hc hn).hom.app A' x :
        FixedWeil.points (Local.normalizedAction γ) (Local.characterAction R) A').1 m) =
      Algebra.TensorProduct.map (coverRestrict _ b₀ f hf) (AlgHom.id _ _)
        ((discFixedPointLift A b₀ E U b Q hc A' x).1 m) :=
  discFixedPointIso_hom_app A b₀ E U b Q γ f hf hfρ hc hn A' x _
    (discFixedPointLift_restrict A b₀ E U b Q hc A' x) m

end SplitComponent

end Langlands.Ngo.Hitchin
