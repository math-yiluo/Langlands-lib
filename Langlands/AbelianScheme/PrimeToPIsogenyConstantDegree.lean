import Langlands.AbelianScheme.ConnectedIsogenyRationalIso
import Langlands.AbelianScheme.PolarizedFiniteLevel.Degree
import Langlands.AbelianScheme.PrimeToP

/-! # Inverting isogenies of constant prime-to-p degree -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.GroupScheme

open Langlands.AbelianScheme.PolarizedFiniteLevel

/-- The constant rank annihilates a finite flat commutative group scheme
over a locally Noetherian base. -/
theorem multiplication_eq_one_of_hasConstantDegree {S : Scheme.{u}} [IsLocallyNoetherian S]
    (G : GroupScheme S) [IsCommMonObj G.X] [IsFinite G.X.hom] [Flat G.X.hom]
    {r : ℕ} (hr : HasConstantDegree G.X.hom r) :
    multiplication G (r : ℤ) = 1 := by
  let f := (multiplication G (r : ℤ)).hom.hom.left
  let g := (1 : G ⟶ G).hom.hom.left
  have hstalk (x : G.X.left) :
      G.X.left.fromSpecStalk x ≫ f = G.X.left.fromSpecStalk x ≫ g := by
    let b := S.fromSpecStalk (G.X.hom x)
    let G' := (Over.pullback b).mapGrp.obj G
    let T := Over.mk (Spec.map (G.X.hom.stalkMap x))
    let t : (Over.map b).obj T ⟶ G.X :=
      Over.homMk (G.X.left.fromSpecStalk x) (Scheme.SpecMap_stalkMap_fromSpecStalk G.X.hom).symm
    let e := baseChangePointsEquiv b G T
    let : IsFinite G'.X.hom := inferInstanceAs (IsFinite (pullback.snd G.X.hom b))
    let : Flat G'.X.hom := inferInstanceAs (Flat (pullback.snd G.X.hom b))
    let z := IsLocalRing.closedPoint (S.presheaf.stalk (G.X.hom x))
    have hrank : G'.X.hom.finrank z = r := by
      change (pullback.snd G.X.hom b).finrank z = r
      rw [Scheme.Hom.finrank_pullback_snd, hr]
    have h := points_pow_finrank_of_local (R := S.presheaf.stalk (G.X.hom x)) G' T (e.symm t)
    change (e.symm t) ^ G'.X.hom.finrank z = 1 at h
    have ht : t ^ r = 1 := by
      rw [hrank] at h
      simpa only [map_pow, map_one, MulEquiv.apply_symm_apply] using congrArg e h
    have heq : t ≫ (multiplication G (r : ℤ)).hom.hom = t ≫ (1 : G ⟶ G).hom.hom := by
      rw [points_multiplication, zpow_natCast, ht]
      simp
    exact congrArg (fun u => u.left) heq
  let : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  choose U hU hfg using fun x =>
    spread_out_unique_of_isGermInjective' f g (hstalk x)
  have hcover : IsOpenCover U := .mk <| top_unique fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  have heq : f = g := (G.X.left.openCoverOfIsOpenCover U hcover).hom_ext _ _ hfg
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact heq

end Langlands.GroupScheme

namespace Langlands.AbelianScheme

open PolarizedFiniteLevel

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {p : ℕ} [Fact p.Prime]
    {A B : AbelianScheme S} {f : A ⟶ B} {r : ℕ}

/-- An actual isogeny of constant degree coprime to `p` becomes invertible
after localizing at `p`. -/
theorem isPrimeToPQuasiIsogeny_of_hasConstantDegree (hf : IsIsogeny f)
    (hr : HasConstantDegree (hom f) r) (hp : r.Coprime p) :
    IsPrimeToPQuasiIsogeny p (homToHomP p f) := by
  let G := GroupScheme.kernel (groupHom f)
  let : IsFinite (hom f) := hf.1
  let : Flat (hom f) := hf.2.1
  let : IsFinite G.X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.1
  let : Flat G.X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.2.1
  have hG : HasConstantDegree G.X.hom r :=
    hr.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom f))
  exact isPrimeToPQuasiIsogeny_of_kernel p f hf hp
    (GroupScheme.multiplication_eq_one_of_hasConstantDegree G hG)

/-- The localized isomorphism induced by a prime-to-`p` constant degree isogeny. -/
def primeToPIsoOfConstantDegree (hf : IsIsogeny f)
    (hr : HasConstantDegree (hom f) r) (hp : r.Coprime p) :
    (CoefficientExtension.of A : PrimeToPCategory p S) ≅ CoefficientExtension.of B :=
  letI := isPrimeToPQuasiIsogeny_of_hasConstantDegree hf hr hp
  asIso (homToHomP p f)

@[simp] theorem primeToPIsoOfConstantDegree_hom (hf : IsIsogeny f)
    (hr : HasConstantDegree (hom f) r) (hp : r.Coprime p) :
    (primeToPIsoOfConstantDegree hf hr hp).hom = homToHomP p f := rfl

#print axioms Langlands.GroupScheme.multiplication_eq_one_of_hasConstantDegree
#print axioms isPrimeToPQuasiIsogeny_of_hasConstantDegree
#print axioms primeToPIsoOfConstantDegree
#print axioms primeToPIsoOfConstantDegree_hom

end Langlands.AbelianScheme
