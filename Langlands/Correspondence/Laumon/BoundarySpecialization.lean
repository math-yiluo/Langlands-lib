import Langlands.Correspondence.Laumon.BoundaryNeighbourhood
import Langlands.Correspondence.Laumon.FieldMonodromyStalk
import WeilConjectures.SixFunctors.ProEtale.SupportCohomologyTrianglePullback

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry.ProEtale Pointwise

namespace Langlands.Henniart.Laumon

open Scheme ProEtale

set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable {X Y : Scheme.{u}} (j : X ⟶ Y)

/-- A square of lifts over `Y` also commutes after lifting to the base change over `X`. -/
theorem proEtBaseChangeLift_naturality {V V' : Y.ProEt} {T T' : X.ProEt}
    (f : V' ⟶ V) (g : T' ⟶ T) (a : T.left ⟶ V.left) (a' : T'.left ⟶ V'.left)
    (ha : a ≫ V.hom = T.hom ≫ j) (ha' : a' ≫ V'.hom = T'.hom ≫ j)
    (h : a' ≫ f.left = g.left ≫ a) :
    homToPullback j a' ha' ≫ (MorphismProperty.Over.pullback @WeaklyEtale ⊤ j).map f =
      g ≫ homToPullback j a ha := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change ((homToPullback j a' ha').left ≫ ((MorphismProperty.Over.pullback _ ⊤ j).map f).left) ≫
        pullback.fst V.hom j =
      (g.left ≫ (homToPullback j a ha).left) ≫ pullback.fst V.hom j
    calc
      _ = (homToPullback j a' ha').left ≫ pullback.fst V'.hom j ≫ f.left := by
        exact (Category.assoc _ _ _).trans
          (congrArg ((homToPullback j a' ha').left ≫ ·) (pullback.lift_fst _ _ _))
      _ = a' ≫ f.left := homToPullback_left_fst_assoc j a' ha' f.left
      _ = g.left ≫ a := h
      _ = _ := (congrArg (g.left ≫ ·) (homToPullback_left_fst j a ha).symm).trans
        (Category.assoc _ _ _).symm
  · change ((homToPullback j a' ha').left ≫ ((MorphismProperty.Over.pullback _ ⊤ j).map f).left) ≫
        pullback.snd V.hom j =
      (g.left ≫ (homToPullback j a ha).left) ≫ pullback.snd V.hom j
    calc
      _ = (homToPullback j a' ha').left ≫ pullback.snd V'.hom j := by
        exact (Category.assoc _ _ _).trans
          (congrArg ((homToPullback j a' ha').left ≫ ·) (pullback.lift_snd _ _ _))
      _ = T'.hom := homToPullback_left_snd j a' ha'
      _ = g.left ≫ T.hom := (MorphismProperty.Over.w g).symm
      _ = _ := (congrArg (g.left ≫ ·) (homToPullback_left_snd j a ha).symm).trans
        (Category.assoc _ _ _).symm

end BaseChange

/-- A contravariant functor carries a commutative square to the reversed square. -/
theorem map_op_square {D E : Type*} [Category D] [Category E] (G : Dᵒᵖ ⥤ E)
    {T T' V V' : D} {a : T' ⟶ T} {f : V' ⟶ V} {b : T ⟶ V} {b' : T' ⟶ V'}
    (h : b' ≫ f = a ≫ b) :
    G.map f.op ≫ G.map b'.op = G.map b.op ≫ G.map a.op := by
  simpa only [op_comp, Functor.map_comp] using congrArg (fun t ↦ G.map t.op) h

private theorem compose_specialization_naturality {D : Type*} [Category D]
    {X X' S S' T G : D} (i : X ≅ S) (i' : X' ≅ S') (e : T ⟶ G)
    (a : X ⟶ X') (s : S ⟶ S') (r : X ⟶ T) (r' : X' ⟶ T) (b : T ⟶ T) (c : G ⟶ G)
    (hclosed : a ≫ i'.hom = i.hom ≫ s) (hgeneric : a ≫ r' = r ≫ b) (hact : b ≫ e = e ≫ c) :
    s ≫ (i'.inv ≫ r' ≫ e) = (i.inv ≫ r ≫ e) ≫ c := by
  have h : s ≫ i'.inv = i.inv ≫ a := by
    apply (cancel_mono i'.hom).1
    simp only [Category.assoc, i'.inv_hom_id, Category.comp_id, hclosed, Iso.inv_hom_id_assoc]
  calc
    _ = (s ≫ i'.inv) ≫ r' ≫ e := (Category.assoc _ _ _).symm
    _ = i.inv ≫ (a ≫ r') ≫ e := by simp only [h, Category.assoc]
    _ = i.inv ≫ (r ≫ b) ≫ e := by rw [hgeneric]
    _ = _ := by simp only [Category.assoc, hact]

section Curve

attribute [local instance] Ideal.Quotient.field

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U] {W : C.Opens} [Nonempty W]
  (hW : IsAffineOpen W) {ℓ : ℕ} [Fact ℓ.Prime] (F : LisseSheaf ℓ U)

local notation "Ω₀" => SeparableClosure C.functionField
local notation "η" => curveGenericPoint C U
set_option quotPrecheck false in
local notation "Aₛ" Q => inertiaIntegersObj (R := Γ(C, W)) (K := C.functionField) (Ω := Ω₀) Q
set_option quotPrecheck false in
local notation "P" => (AdicSheaf.forget C).obj ((U.ι)_*ᵃ[ℓ].obj F.obj)

variable (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsMaximal]
  [WeaklyEtale (specInertiaInvariantsTo hW Q)]

/-- The inertia-invariant neighbourhood as an object of the pro-étale site. -/
abbrev boundaryNeighbourhood : C.ProEt :=
  ProEt.mk (specInertiaInvariantsTo hW Q)

/-- The lift of the generic point over the separable closure to the base change of the
inertia-invariant neighbourhood. -/
def boundaryGenericHom :
    fieldExtObj Ω₀ η ⟶
      (MorphismProperty.Over.pullback @WeaklyEtale ⊤ U.ι).obj (boundaryNeighbourhood hW Q) :=
  homToPullback U.ι (U := boundaryNeighbourhood hW Q) (V := fieldExtObj Ω₀ η)
    (boundaryGenericLift Q) (boundaryGenericLift_comp hW Q U)

/-- Restriction from sections of the direct image on the inertia-invariant neighbourhood
to sections over the separable closure. -/
abbrev boundarySectionRestriction :
    (P).obj.obj (op (boundaryNeighbourhood hW Q)) ⟶ F.obj.X.obj.obj (op (fieldExtObj Ω₀ η)) :=
  F.obj.X.obj.map (boundaryGenericHom U hW Q).op

/-- Sections over the inertia-invariant neighbourhood compute the direct-image stalk. -/
def boundaryClosedStalkIso :
    (P).obj.obj (op (boundaryNeighbourhood hW Q)) ≅
      (stalkFunctor ℓ (placeGeometricPoint C W hW Q)).obj P := by
  letI := IsSepClosure.sep_closed C.functionField (K := Ω₀)
  letI := (Aₛ Q).commRing
  letI : IsStrictlyHenselianLocalRing (Aₛ Q) :=
    isStrictlyHenselianLocalRing_inertiaInvariants_of_isAffineOpen hW Q
  exact strictlyHenselianGermIso (R := Aₛ Q) P (specInertiaInvariantsTo hW Q) (boundaryClosedLift Q)
    (boundaryClosedLift_comp hW Q) (boundaryClosedLift_closedPoint Q)

/-- Specialization from the direct-image stalk to the generic stalk, by restriction
between the neighbourhoods computing the two stalks. -/
abbrev boundarySpecialization :
    (stalkFunctor ℓ (placeGeometricPoint C W hW Q)).obj P ⟶
      (lisseStalk ℓ (fieldGeometricPoint C.functionField Ω₀)).obj (F.upperStar ℓ η) :=
  (boundaryClosedStalkIso U hW F Q).inv ≫ boundarySectionRestriction U hW F Q ≫
    (fieldPullbackStalkIso η F).hom

/-- Specialization on the underlying vector spaces of the two stalks. -/
def boundaryStalkRestriction :
    placeDirectImageStalk C U ℓ W hW Q F →ₗ[PadicAlgCl ℓ] genericMonodromy C U ℓ F :=
  ((WeilCoefficients.toModuleCat ℓ).map (boundarySpecialization U hW F Q)).hom

section Conjugation

variable (Q' : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q'.IsMaximal]
  [WeaklyEtale (specInertiaInvariantsTo hW Q')]
  (τ : Gal(SeparableClosure C.functionField/C.functionField)) (hτ : Q' = τ • Q)

private abbrev boundaryNeighbourhoodHom :
    boundaryNeighbourhood hW Q' ⟶ boundaryNeighbourhood hW Q :=
  MorphismProperty.Over.homMk (boundaryNeighbourhoodMap Q Q' τ hτ)
    (boundaryNeighbourhoodMap_comp hW Q Q' τ hτ)

private theorem boundaryGenericHom_naturality :
    boundaryGenericHom U hW Q' ≫
      (MorphismProperty.Over.pullback @WeaklyEtale ⊤ U.ι).map
        (boundaryNeighbourhoodHom hW Q Q' τ hτ) =
      fieldExtAut η τ ≫ boundaryGenericHom U hW Q := by
  exact proEtBaseChangeLift_naturality U.ι (boundaryNeighbourhoodHom hW Q Q' τ hτ)
    (fieldExtAut η τ) (boundaryGenericLift Q) (boundaryGenericLift Q')
    (boundaryGenericLift_comp hW Q U) (boundaryGenericLift_comp hW Q' U)
    (boundaryGenericLift_conjugate Q Q' τ hτ)

private theorem boundarySectionRestriction_naturality :
    (P).obj.map (boundaryNeighbourhoodHom hW Q Q' τ hτ).op ≫
      boundarySectionRestriction U hW F Q' =
    boundarySectionRestriction U hW F Q ≫ F.obj.X.obj.map (fieldExtAut η τ).op := by
  exact map_op_square F.obj.X.obj (boundaryGenericHom_naturality U hW Q Q' τ hτ)

variable (τ' : AlgebraicClosure (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q)
  ≃ₐ[Γ(C, W)] AlgebraicClosure (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q'))

private abbrev placeResidueSpecIso :=
  Scheme.Spec.mapIso τ'.symm.toRingEquiv.toCommRingCatIso.op

omit [WeaklyEtale (specInertiaInvariantsTo hW Q)]
  [WeaklyEtale (specInertiaInvariantsTo hW Q')] in
private theorem placeResidueSpecIso_inv_over :
    (placeResidueSpecIso Q Q' τ').inv ≫ placeGeometricPoint C W hW Q =
      placeGeometricPoint C W hW Q' :=
  ((placeResidueSpecIso Q Q' τ').inv_comp_eq).2
    (placeGeometricPoint_transport C W hW Q Q' τ').symm

private abbrev placeStalkResOver :=
  (resOver (WeilCoefficients.{u} ℓ) (placeResidueSpecIso Q Q' τ').inv
    (placeResidueSpecIso_inv_over hW Q Q' τ')).app P

omit [Nonempty U] [WeaklyEtale (specInertiaInvariantsTo hW Q)]
  [WeaklyEtale (specInertiaInvariantsTo hW Q')] in
private theorem placeStalkTransport_eq_resOver :
    placeStalkTransport C U ℓ W hW Q Q' F τ' =
      ((WeilCoefficients.toModuleCat ℓ).map (placeStalkResOver U hW F Q Q' τ')).hom := by
  exact congrArg (fun f ↦ ((WeilCoefficients.toModuleCat ℓ).map f).hom)
    (resOver_inv_eq_transport (placeResidueSpecIso Q Q' τ')
      (placeGeometricPoint_transport C W hW Q Q' τ')
      (placeResidueSpecIso_inv_over hW Q Q' τ') P).symm

variable (hτ' : ∀ b : integralClosure Γ(C, W) (SeparableClosure C.functionField),
  τ' (algebraMap _ _ (Ideal.Quotient.mk Q b)) = algebraMap _ _ (Ideal.Quotient.mk Q' (τ • b)))

omit [Nonempty U] in
include hτ' in
private theorem boundaryClosedStalkIso_naturality :
    (P).obj.map (boundaryNeighbourhoodHom hW Q Q' τ hτ).op ≫
      (boundaryClosedStalkIso U hW F Q').hom =
    (boundaryClosedStalkIso U hW F Q).hom ≫ placeStalkResOver U hW F Q Q' τ' := by
  exact liftedGerm_naturality P (boundaryNeighbourhoodHom hW Q Q' τ hτ)
    (placeResidueSpecIso Q Q' τ').inv (placeResidueSpecIso_inv_over hW Q Q' τ')
    (boundaryClosedLift Q) (boundaryClosedLift_comp hW Q)
    (boundaryClosedLift Q') (boundaryClosedLift_comp hW Q')
    (boundaryClosedLift_conjugate Q Q' τ hτ τ' hτ')

include hτ hτ' in
private theorem boundarySpecialization_naturality :
    placeStalkResOver U hW F Q Q' τ' ≫ boundarySpecialization U hW F Q' =
      boundarySpecialization U hW F Q ≫
        (resOver (WeilCoefficients.{u} ℓ) (fieldGaloisSpecIso τ).hom (fieldGaloisSpecIso_over τ)).app
          (F.upperStar ℓ η).obj.X := by
  exact compose_specialization_naturality (boundaryClosedStalkIso U hW F Q)
    (boundaryClosedStalkIso U hW F Q') (fieldPullbackStalkIso η F).hom
    ((P).obj.map (boundaryNeighbourhoodHom hW Q Q' τ hτ).op) (placeStalkResOver U hW F Q Q' τ')
    (boundarySectionRestriction U hW F Q) (boundarySectionRestriction U hW F Q')
    (F.obj.X.obj.map (fieldExtAut η τ).op) _
    (boundaryClosedStalkIso_naturality U hW F Q Q' τ hτ τ' hτ')
    (boundarySectionRestriction_naturality U hW F Q Q' τ hτ)
    (fieldPullbackStalkIso_hom_naturality η F τ)

include hτ hτ' in
/-- Specialization intertwines transport between conjugate places with generic monodromy. -/
theorem boundaryStalkRestriction_conjugate (v : placeDirectImageStalk C U ℓ W hW Q F) :
    boundaryStalkRestriction U hW F Q' (placeStalkTransport C U ℓ W hW Q Q' F τ' v) =
      (genericMonodromy C U ℓ F).representation τ (boundaryStalkRestriction U hW F Q v) := by
  have he := congrArg ((WeilCoefficients.toModuleCat ℓ).map)
    (boundarySpecialization_naturality U hW F Q Q' τ hτ τ' hτ')
  simp only [Functor.map_comp] at he
  rw [placeStalkTransport_eq_resOver U hW F Q Q' τ']
  change _ = fieldMonodromy ℓ C.functionField Ω₀ (F.upperStar ℓ η) τ
    (boundaryStalkRestriction U hW F Q v)
  rw [fieldMonodromy_eq_resOver]
  exact congrArg (fun f ↦ f.hom v) he

end Conjugation

end Curve

end Langlands.Henniart.Laumon
