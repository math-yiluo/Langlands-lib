import Langlands.Ngo.Hitchin.InducedCoverAlgebra
import Langlands.Ngo.Hitchin.ComponentFixedNorm
import Langlands.Ngo.Hitchin.NormFrame
import Langlands.Ngo.Local.CameralNormalization

/-! # The normalized fixed torus on a completed disc

Over an affine base `b₀ : Spec R ⟶ Y`, the algebra points of the base changed fixed group
of a marked split cameral component are the fixed Weil points of the normalized cameral
algebra, with the Weyl action on characters, provided the pulled back normalization is
induced from the pulled back component and from the normalized cameral cover. -/

noncomputable section
universe u w e d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section Lattice
variable {G : Type w} [Group G] {H : Type d} [Group H] {M N : Type u} [AddCommGroup M]
  [AddCommGroup N] (e : M ≃ₗ[ℤ] Module.Dual ℤ N) (ρ : Representation ℤ G N)

/-- Restricting the contragredient action along a homomorphism is the contragredient of the
restricted representation. -/
theorem contragredient_comp (ι : H →* G) :
    (contragredient e ρ).comp ι = contragredient e (ρ.comp ι) := by
  ext h m
  simp [contragredient_apply]

end Lattice

section Cameral
variable {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : D →* R.Aut)

/-- On the Weyl group, the contragredient of the cameral cocharacter representation along the
root datum pairing is the Weyl action on characters. -/
theorem contragredient_cameral_inl :
    (contragredient R.toPerfPair (cameralRepresentation δ)).comp SemidirectProduct.inl =
      Local.characterAction R := by
  ext w m
  apply R.toPerfPair.injective
  ext n
  rw [MonoidHom.comp_apply, contragredient_apply, transpose, LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply, cameralRepresentation_dual, inv_inv, weylLift_apply]
  simp [Local.characterAction]

end Cameral

section Presentation
variable {Y Z : Scheme.{u}} (p : Z ⟶ Y) [IsAffineHom p] {R : Type u} [CommRing R]
  (b₀ : Spec (CommRingCat.of R) ⟶ Y) {G : Type*} [Group G] (σ : G →* Aut (Over.mk p))
  {B' : Type u} [CommRing B'] [Algebra R B'] (f : Spec (CommRingCat.of B') ⟶ Z)
  (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀)
  {H : Type*} [Group H] (ι : H →* G)

/-- The pullback of the cover `p` to `Spec R` is induced from `f` along `ι`: finitely many
translates of `f`, one for each left coset of the image of `ι`, present it as a coproduct of
copies of `Spec B'`. -/
def IsInducedPresentation : Prop :=
  ∃ (I : Type u) (_ : Finite I) (s : I → G), (∀ g : G, ∃ (i : I) (h : H), g = s i * ι h) ∧
    IsIso (Sigma.desc fun i =>
      coverLift p b₀ (f ≫ (σ (s i)).asIso.hom.left) (translate_comp p b₀ σ f hf (s i)))

variable (ρ' : H →* (B' →ₐ[R] B')) {X : Type u} [AddCommGroup X] (τ : G →* (X ≃ₗ[ℤ] X))

/-- An induced presentation identifies the fixed Weil point functor of the cover algebra with
that of `B'` for the subgroup. -/
def inducedPresentationIso
    (hfρ : ∀ h, f ≫ (σ (ι h)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (ρ' h).toRingHom) ≫ f)
    (hp : IsInducedPresentation p b₀ σ f hf ι) :
    FixedWeil.pointFunctor (coverAction p b₀ σ) τ ≅ FixedWeil.pointFunctor ρ' (τ.comp ι) :=
  haveI := hp.choose_spec.choose
  haveI := hp.choose_spec.choose_spec.choose_spec.2
  coverInducedIso p b₀ σ f hf ι ρ' τ hfρ hp.choose_spec.choose_spec.choose
    hp.choose_spec.choose_spec.choose_spec.1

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

/-- The pulled back marked component, mapped to the normalization of the split cameral
cover. -/
def discComponentMap [IsAffineHom A.projection.left] :
    Spec (CommRingCat.of (coverAlgebra A.projection.left b₀)) ⟶ A.Z :=
  coverMap A.projection.left b₀ ≫ inclusion A.point

theorem discComponentMap_comp [IsAffineHom A.projection.left] :
    discComponentMap A b₀ ≫ A.ν ≫ (splitCameralCover X P π a).hom =
      Spec.map (ofHom (algebraMap (PowerSeries k) (coverAlgebra A.projection.left b₀))) ≫ b₀ :=
  (isPullback_cover A.projection.left b₀).w

theorem discComponentMap_deck [IsAffineHom A.projection.left] (g : L.2) :
    discComponentMap A b₀ ≫ (A.τ (L.2.subtype g)⁻¹).asIso.hom.left =
      Spec.map (ofHom (coverAction A.projection.left b₀ A.deck g).toRingHom) ≫
        discComponentMap A b₀ := by
  simp only [discComponentMap, Category.assoc]
  rw [← Category.assoc (Spec.map _), coverAction_spec]
  exact (congrArg (coverMap A.projection.left b₀ ≫ ·)
    (overAction_inclusion A.point A.ν A.τ A.stabilizer.le g⁻¹).symm).trans
      (Category.assoc _ _ _).symm

variable {I : Type d} [Fintype I] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)
  (γ : toralInvariants k R →ₐ[k] PowerSeries k)
  (f : Spec (CommRingCat.of (Local.normalizedCameral γ)) ⟶ A.Z)
  (hf : f ≫ A.ν ≫ (splitCameralCover X P π a).hom =
    Spec.map (ofHom (algebraMap (PowerSeries k) (Local.normalizedCameral γ))) ≫ b₀)
  (hfρ : ∀ w : R.weylGroup, f ≫ (A.τ (SemidirectProduct.inl w)⁻¹).asIso.hom.left =
    Spec.map (ofHom (Local.normalizedAction γ w).toRingHom) ≫ f)

local notation "ρ" => MonoidHom.comp (cameralRepresentation δ) (Subgroup.subtype (Prod.snd L))

theorem baseChange_fixedGroup :
    ((CommGroupScheme.baseChange b₀).obj (Q.fixedGroup (A.fixedAction δ E U b))).toGrp =
      affineFixedGroup b₀ A.deck E U b ρ Q :=
  rfl

/-- The algebra points of the fixed group base changed along `b₀` are the fixed Weil points
of the normalized cameral algebra with the Weyl action on characters, when the pulled back
normalization is induced from the pulled back marked component along the stabilizer and from
`f` along the Weyl group. -/
def discFixedPointIso [IsAffineHom A.projection.left]
    [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)]
    (hc : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ
      (discComponentMap A b₀) (discComponentMap_comp A b₀) L.2.subtype)
    (hn : IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ f hf
      SemidirectProduct.inl) :
    GroupScheme.affinePointFunctor
        ((CommGroupScheme.baseChange b₀).obj (Q.fixedGroup (A.fixedAction δ E U b))).toGrp ≅
      FixedWeil.pointFunctor (Local.normalizedAction γ) (Local.characterAction R) :=
  coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair ρ Q ≪≫
    eqToIso (by rw [contragredient_comp]) ≪≫
    (inducedPresentationIso _ b₀ A.τ _ _ L.2.subtype _
      (contragredient R.toPerfPair (cameralRepresentation δ)) (discComponentMap_deck A b₀)
      hc).symm ≪≫
    inducedPresentationIso _ b₀ A.τ f hf SemidirectProduct.inl (Local.normalizedAction γ)
      (contragredient R.toPerfPair (cameralRepresentation δ)) hfρ hn ≪≫
    eqToIso (by rw [contragredient_cameral_inl])

end SplitComponent

end Langlands.Ngo.Hitchin
