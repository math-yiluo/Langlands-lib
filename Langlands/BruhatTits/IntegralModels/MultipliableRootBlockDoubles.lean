import Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorModels
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.SemilinearExtension
import Langlands.GroupScheme.IntegralModel.SmoothIntersection

/-! # The double root inside a multipliable root block

Let `a` be a relative root over the maximal unramified field `K` whose double `2a` is again a
relative root, so that `U_{2a} ⊆ U_a`. The statement `MultipliableRootBlockDoubleExistenceStatement`
asks, at each depth `r`, for one smooth model of `U_a` with integral points the block
`U_{a,x,r} U_{2a,x,r}`, one smooth model of `U_{2a}` with integral points `U_{2a,x,r}`, and a
homomorphism between them extending the inclusion that is a closed immersion.

This existence form implies `MultipliableRootBlockDoubleStatement`, the same closedness for
all such models. Smooth homomorphisms extend over the maximal unramified integers, so two
smooth models with the same integral points are isomorphic over the identity, and a
homomorphism extending a fixed generic map is unique. Any homomorphism between other models
is therefore the given closed immersion composed with isomorphisms on both sides.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

/-- Existence of the double root inside a multipliable root block: for a relative root `a` with
`2a` a relative root, representatives `q : U → G` of the root subgroup of `a` and `q₂ : U₂ → G`
of that of `2a`, the inclusion `k : U₂ → U` over `G`, and a depth `r ≥ 0`, there are smooth
models `M` of `U` and `M₂` of `U₂` whose integral points map onto the block
`U_{a,x,r} U_{2a,x,r}` and onto `U_{2a,x,r}`, and a homomorphism `M₂ → M` extending `k` that is
a closed immersion. -/
def MultipliableRootBlockDoubleExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (C : MaximalUnramified.BuildingData F G) (x : C.Apartment) (a : relativeRoots C.i),
    2 • (a : characterLattice C.S) ∈ relativeRoots C.i →
    ∀ (U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom U.X.hom]
      (q : U ⟶ G), (RelativeRoot.subgroup C.i a).IsRepresentedBy q →
    ∀ (U₂ : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom U₂.X.hom]
      (q₂ : U₂ ⟶ G), (RelativeRoot.subgroup C.i (2 • (a : characterLattice C.S))).IsRepresentedBy q₂ →
    ∀ (k : U₂ ⟶ U), k ≫ q = q₂ →
    ∀ r : ℝ≥0, ∃ (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U)
      (M₂ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U₂) (φ : M₂.Hom M k),
      M.IsSmooth ∧ M₂.IsSmooth ∧
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) = C.apartment.filtrationBlock x (fun _ => (r : ℝ)) a ∧
      ((M₂.integralPoints.map (rationalPoints.map q₂) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) =
        C.apartment.filtration x (2 • (a : characterLattice C.S)) (r : ℝ) ∧
      IsClosedImmersion φ.hom.hom.hom.left

section Transport

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Closed immersions transport between models with the same integral points.** Let
`N, N'` be smooth models of `W` and `L, L'` smooth models of `V` with
`N(R) = N'(R)` and `L(R) = L'(R)`. If smooth homomorphisms extend over `R` and some
homomorphism `L' → N'` extending `k` is a closed immersion, then so is every homomorphism
`L → N` extending `k`. -/
theorem isClosedImmersion_of_integralPoints_eq
    (hext : IntegralModel.HasSmoothHomExtension (R := R) (L := K))
    {V W : GroupScheme (Spec (CommRingCat.of K))} {k : V ⟶ W}
    (N N' : IntegralModel R K W) (hN : N.IsSmooth) (hN' : N'.IsSmooth)
    (L L' : IntegralModel R K V) (hL : L.IsSmooth) (hL' : L'.IsSmooth)
    (hNN : N.integralPoints = N'.integralPoints) (hLL : L.integralPoints = L'.integralPoints)
    (ψ : L'.Hom N' k) (hψ : IsClosedImmersion ψ.hom.hom.hom.left) (φ : L.Hom N k) :
    IsClosedImmersion φ.hom.hom.hom.left := by
  let e := IntegralModel.isoOfIntegralPointsEq N' N hext hN' hN hNN.symm
  let e₂ := IntegralModel.isoOfIntegralPointsEq L L' hext hL hL' hLL
  have hφ : φ.hom = (e₂.iso.hom ≫ ψ.hom) ≫ e.iso.hom := by
    apply IntegralModel.hom_eq_of_generic
    apply (cancel_mono N.genericIso.hom).mp
    rw [φ.generic_comm]
    have h := ((e₂.toHom.comp ψ).comp e.toHom).generic_comm
    refine Eq.trans ?_ h.symm
    simp
  have : IsIso e.iso.hom.hom.hom := (Grp.forget _).map_isIso e.iso.hom
  have : IsIso e.iso.hom.hom.hom.left := (Over.forget _).map_isIso e.iso.hom.hom.hom
  have : IsIso e₂.iso.hom.hom.hom := (Grp.forget _).map_isIso e₂.iso.hom
  have : IsIso e₂.iso.hom.hom.hom.left := (Over.forget _).map_isIso e₂.iso.hom.hom.hom
  rw [hφ]
  change IsClosedImmersion
    ((e₂.iso.hom.hom.hom.left ≫ ψ.hom.hom.hom.left) ≫ e.iso.hom.hom.hom.left)
  infer_instance

end Transport

/-- The existence form of the double root inside a multipliable root block implies the form
for all smooth models with the given integral points. -/
theorem multipliableRootBlockDouble_of_existence
    (h : MultipliableRootBlockDoubleExistenceStatement.{u}) :
    MultipliableRootBlockDoubleStatement.{u} := by
  intro F _ _ _ _ G _ C x a h2 U _ q hq U₂ _ q₂ hq₂ k hk r M M₂ hM hM₂ hMpts hM₂pts φ
  obtain ⟨M', M₂', ψ, hM', hM₂', hM'pts, hM₂'pts, hψ⟩ :=
    h F G C x a h2 U q hq U₂ q₂ hq₂ k hk r
  have hinj : Function.Injective (rationalPoints.map q) := fun y z hyz =>
    hq.1.right_cancellation y z hyz
  have hinj₂ : Function.Injective (rationalPoints.map q₂) := fun y z hyz =>
    hq₂.1.right_cancellation y z hyz
  have hpts : M.integralPoints = M'.integralPoints :=
    Subgroup.map_injective hinj (SetLike.coe_injective (hMpts.trans hM'pts.symm))
  have hpts₂ : M₂.integralPoints = M₂'.integralPoints :=
    Subgroup.map_injective hinj₂ (SetLike.coe_injective (hM₂pts.trans hM₂'pts.symm))
  exact isClosedImmersion_of_integralPoints_eq
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    M M' hM hM' M₂ M₂' hM₂ hM₂' hpts hpts₂ ψ hψ φ

end Langlands.BruhatTits.IntegralModels
