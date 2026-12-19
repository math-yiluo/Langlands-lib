import Langlands.Endoscopy.Weighted.TwistedLeviModel
import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.Geometry.Building.KPZeroSubgroups
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The connected centralizer of a prime-to-`p` point of a twisted Levi coset -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

attribute [local instance] twistedLeviTopology

/-- A point `η = x · δ` of the twisted Levi coset `K̃_M = K_M · δ` of finite order prime to the
residue characteristic in a realization, with a smooth affine representative `fix : G_η^+ ⟶ G`
of the subgroup functor fixed by the algebraic automorphism `Ad(η) = Int(x) ∘ δ` of `G`
(Waldspurger §4.3, p. 142). -/
structure CentralizerPoint {X : Type v} {B : TwistedSpace (rationalPoints G) X}
    {U : TwistedUnit B} {m : M ⟶ G} (T : TwistedLeviModel B U m) {H : Type w} [Group H]
    [TopologicalSpace H] (i : rationalPoints G →* H) (j : X → H) where
  realization : TwistedRealization B i j
  x : rationalPoints M
  integral : x ∈ T.levi.integralPoints
  finite : ∃ n : ℕ, 0 < n ∧ (CharZeroLocalField.residueChar F).Coprime n ∧
    j (B.left (rationalPoints.map m x) U.origin) ^ n = 1
  fixed : GroupScheme (Spec (CommRingCat.of F))
  smooth : Smooth fixed.X.hom
  affine : IsAffineHom fixed.X.hom
  fix : fixed ⟶ G
  represents : (endomorphismFixedSubgroup
    (T.δ ≪≫ G.innerIso (rationalPoints.map m x)).hom).IsRepresentedBy fix

namespace CentralizerPoint

variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)

instance : Smooth P.fixed.X.hom := P.smooth

instance : IsAffineHom P.fixed.X.hom := P.affine

/-- The point `η = x · δ` of the twisted space. -/
def point : X := B.left (rationalPoints.map m P.x) U.origin

/-- The algebraic automorphism `Ad(η) = Int(x) ∘ δ` of `G`. -/
def adjoint : G ≅ G := T.δ ≪≫ G.innerIso (rationalPoints.map m P.x)

/-- On rational points `Ad(η)` is the adjoint action of `η` in the twisted space. -/
theorem mapEquiv_adjoint : rationalPoints.mapEquiv P.adjoint = B.ad P.point := by
  refine MulEquiv.ext fun y => ?_
  have hδ : rationalPoints.map T.δ.hom y = B.ad U.origin y := by
    rw [← rationalPoints.mapEquiv_apply, T.origin]
  have hc : rationalPoints.map P.adjoint.hom y =
      rationalPoints.map (G.innerIso (rationalPoints.map m P.x)).hom
        (rationalPoints.map T.δ.hom y) := by
    simp only [adjoint, Iso.trans_hom, rationalPoints.map_apply, Grp.comp_hom_hom,
      Category.assoc]
  rw [rationalPoints.mapEquiv_apply, hc, hδ, rationalPoints_map_innerIso, point,
    B.ad_left U.origin]
  rfl

/-- The connected centralizer `D = G_η`: the identity component of the fixed group. -/
abbrev D : GroupScheme (Spec (CommRingCat.of F)) := identityComponent P.fixed

instance : IsAffine P.D.X.left := isAffine_of_isAffineHom P.D.X.hom

/-- The inclusion `D ⟶ G`. -/
def incl : P.D ⟶ G := identityComponentι P.fixed ≫ P.fix

end CentralizerPoint

/-- Good position of the connected centralizer `D = G_η` (Waldspurger §4.3, p. 142, from
Lemma 5.4(ii) of Waldspurger, *L'endoscopie tordue n'est pas si tordue*): a maximally split
maximal torus `T*` of `D` contained in `M`, a reductive integral model of `D` whose integral
points are `K_η = K ∩ D(F)`, and a torus over the integers of `F` extending `T*` and mapping to
that model. -/
structure CentralizerModel {X : Type v} {B : TwistedSpace (rationalPoints G) X}
    {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
    [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H}
    (P : CentralizerPoint T i j) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  t : torus.toGrp ⟶ P.D
  maximal : Langlands.Geometry.Building.IsMaximallySplitMaximalTorus t
  tM : torus.toGrp ⟶ M
  inLevi : t ≫ P.incl = tM ≫ m
  model : LocalFieldIntegralModel F P.D
  reductive : IsReductive model.group
  level : U.K.comap (rationalPoints.map P.incl) = model.integralPoints
  torusModel : LocalFieldIntegralModel F torus.toGrp
  torusReductive : IsReductive torusModel.group
  torusIntegral : torusModel.Hom model t

/-- A Levi subgroup `R` of `D` with `T* ⊆ R ⊆ M_η`: the Levi factor of a parabolic subgroup of
`D`, containing the torus of the model, and mapping into `M` compatibly with `D ⟶ G`. -/
structure CentralizerLevi {X : Type v} {B : TwistedSpace (rationalPoints G) X}
    {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
    [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H}
    {P : CentralizerPoint T i j} (C : CentralizerModel P) where
  R : GroupScheme (Spec (CommRingCat.of F))
  affine : IsAffineHom R.X.hom
  parabolic : GroupScheme (Spec (CommRingCat.of F))
  p : parabolic ⟶ P.D
  l : R ⟶ parabolic
  isParabolic : IsRelativeParabolicSubgroup p
  isLevi : IsRelativeLeviSubgroup l
  tR : C.torus.toGrp ⟶ R
  torus : tR ≫ l ≫ p = C.t
  rM : R ⟶ M
  inLevi : l ≫ p ≫ P.incl = rM ≫ m

attribute [instance] CentralizerLevi.affine

/-- **Good position of the connected centralizer** (Waldspurger §4.3, p. 142). Every
prime-to-`p` point of the twisted hyperspecial Levi coset admits a maximal torus `T*` of `D`
inside `M` and a reductive integral model of `D` with integral points `K ∩ D(F)` to which an
integral model of `T*` maps. -/
def CentralizerModelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j),
    Nonempty (CentralizerModel P)

end Langlands.Endoscopy.Weighted
