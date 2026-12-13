import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.GroupScheme.AffinePointComparison
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.SplitComponent.AffineTargetBridge
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.MultiplicativePointTopology

/-! # Centralizing cocharacters at an elliptic regular element -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "R" => CommRingCat.of F
local notation "D" => (Gm (Spec R)).toGrp

/-- A natural family of centralizing homomorphisms from units takes an
involution to an involution in the given scalar torus. -/
theorem IsSimilitudeRegular.exists_scalar_of_sq_one {i : D ⟶ G}
    {g : G.affinePoints (CommAlgCat.of F F)} (hg : IsSimilitudeRegular i true g)
    (u : ∀ A : CommAlgCat R, Aˣ →* G.affinePoints A)
    (hu : ∀ (A B : CommAlgCat R) (f : A ⟶ B) (x : Aˣ),
      G.affinePointMap f (u A x) = u B (Units.map f.hom.toRingHom.toMonoidHom x))
    (hc : ∀ (A : CommAlgCat R) (x : Aˣ), u A x ∈ twistedCentralizer (MonoidHom.id _)
      (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) g))
    (A : CommAlgCat R) (x : Aˣ) (hx : x ^ 2 = 1) :
    ∃ z : GroupScheme.affinePoints D A, z ^ 2 = 1 ∧ z ≫ i.hom.hom = u A x := by
  obtain ⟨T, t, ⟨hT, ht, hr⟩, he⟩ := hg
  obtain ⟨a, ha, hs⟩ := he rfl
  have : IsClosedImmersion t.hom.hom.left := ht
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Smooth T.toGrp.X.hom := hT.smooth
  let j := GroupScheme.affinePointsTarget T.toGrp t
  have inj (B : CommAlgCat R) : Function.Injective (j B) := fun _ _ h =>
    (cancel_mono t.hom.hom).mp h
  have lift (B : CommAlgCat R) (y : Bˣ) : ∃ w, j B w = u B y := by
    change u B y ∈ (GroupScheme.affinePointsTarget T.toGrp t B).range
    rw [hr]
    exact hc B y
  choose w hw using lift
  let v (B : CommAlgCat R) : Bˣ →* GroupScheme.affinePoints T.toGrp B :=
    { toFun := w B
      map_one' := inj B (by rw [hw, map_one, map_one])
      map_mul' := fun y z => inj B (by rw [hw, map_mul, map_mul, hw, hw]) }
  let α : GroupScheme.affinePointFunctor D ⟶ GroupScheme.affinePointFunctor T.toGrp :=
    { app B := GrpCat.ofHom ((v B).comp (Gm.affineUnitsEquiv R B).toMonoidHom)
      naturality B C f := by
        ext p
        apply inj C
        change j C (w C (Gm.affineUnitsEquiv R C (GroupScheme.affinePointMap D f p))) =
          j C (GroupScheme.affinePointMap T.toGrp f (w B (Gm.affineUnitsEquiv R B p)))
        have hn (q : GroupScheme.affinePoints T.toGrp B) : j C (GroupScheme.affinePointMap T.toGrp f q) =
            G.affinePointMap f (j B q) :=
          DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality T.toGrp t f).symm q
        rw [Gm.affineUnitsEquiv_naturality, hn, hw, hw, hu] }
  have : IsAffine (D).X.left := SplittingAssembly.isAffine_of_isTorus _
    isSplitTorus_gm.isTorus
  obtain ⟨b, hb⟩ := hs.exists_comp_eq_of_isCentral (finiteType_coordinateAlgebra T.toGrp)
    (AffinePointComparison.map α) hs.1.1.1 (isCentral_to_commGroupScheme _)
  let p := (Gm.affineUnitsEquiv R A).symm x
  have hp : p ^ 2 = 1 := by simp only [p, ← map_pow, hx, map_one]
  refine ⟨GroupScheme.affinePointsTarget D b A p, by rw [← map_pow, hp, map_one], ?_⟩
  change (p ≫ b.hom.hom) ≫ i.hom.hom = _
  rw [Category.assoc]
  change p ≫ (b ≫ i).hom.hom = _
  rw [← ha, ← Category.assoc, hb]
  change p ≫ (AffinePointComparison.map α).hom.hom ≫ t.hom.hom = _
  rw [← Category.assoc]
  rw [AffinePointComparison.map_points]
  change j A (w A (Gm.affineUnitsEquiv R A ((Gm.affineUnitsEquiv R A).symm x))) = _
  rw [MulEquiv.apply_symm_apply, hw]

end Langlands.BaseChange.Unitary
