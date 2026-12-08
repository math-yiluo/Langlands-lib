import Langlands.AlgebraicGeometry.SmoothFiniteGaloisPoint
import Langlands.GroupScheme.CocycleTorsor
import Langlands.GroupScheme.Rational.NumberFieldCocycleCoverDescent

/-! # Finite Galois representatives of locally trivial cocycles -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Cocycle

noncomputable section

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "S" => Spec (CommRingCat.of F)
local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

set_option backward.isDefEq.respectTransparency false in
/-- On a refinement that is fpqc over the base, local triviality can be
tested on the refined cover. -/
theorem locallyTrivial_refine_iff_of_fpqc {V W : Over S} (ν : Cocycle G W) (r : V ⟶ W)
    [QuasiCompact V.hom] [Flat V.hom] [Surjective V.hom] :
    (ν.refine r).LocallyTrivial ↔ ν.LocallyTrivial := by
  constructor
  · intro h v
    let c := algebraBaseMap F (Global.placeCompletion F v)
    let V' := (Over.pullback c).obj V
    let : QuasiCompact V'.hom :=
      inferInstanceAs (QuasiCompact (pullback.snd V.hom c))
    let : Flat V'.hom := inferInstanceAs (Flat (pullback.snd V.hom c))
    let : Surjective V'.hom := inferInstanceAs (Surjective (pullback.snd V.hom c))
    apply IsTrivial.of_refine_fpqcCover ((Over.pullback c).map r)
    exact IsTrivial.of_toFun_eq (fun a b =>
      (baseChange_pullback_refine_toFun ν r c a b).symm) (h v)
  · intro h v
    let c := algebraBaseMap F (Global.placeCompletion F v)
    exact IsTrivial.of_toFun_eq (baseChange_pullback_refine_toFun ν r c)
      ((h v).refine ((Over.pullback c).map r))

/-- A locally trivial representative on a finite Galois cover with a
comparison to the original cocycle on the algebraic-closure cover. -/
structure FiniteGaloisRepresentative (ξ : Cocycle G U) where
  field : Type u
  [isField : Field field]
  [algebra : Algebra F field]
  [finite : FiniteDimensional F field]
  [galois : IsGalois F field]
  refinement : U ⟶ GaloisCocycle.cover F field
  cocycle : Cocycle G (GaloisCocycle.cover F field)
  locallyTrivial : cocycle.LocallyTrivial
  cohomologous : ξ.Cohomologous (cocycle.refine refinement)

attribute [instance] FiniteGaloisRepresentative.isField FiniteGaloisRepresentative.algebra
  FiniteGaloisRepresentative.finite FiniteGaloisRepresentative.galois

set_option backward.isDefEq.respectTransparency false in
/-- Choosing a finite Galois point of the smooth affine torsor gives a
representative of the same class and preserves local triviality. -/
theorem exists_finiteGaloisRepresentative [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (ξ : Cocycle G U) (hξ : ξ.LocallyTrivial) : Nonempty (FiniteGaloisRepresentative ξ) := by
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  let cover : Over S := U
  let : Surjective cover.hom := hs
  let : Flat cover.hom := hf
  let : QuasiCompact cover.hom := hq
  let : IsAffine cover.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure F))))
  let X := CocycleTorsor.torsor ξ
  let : ModObj G.X X := CocycleTorsor.modObj ξ
  let hX := CocycleTorsor.isIso_leftSMul ξ
  let p := CocycleTorsor.point ξ
  let : Smooth X.hom := CocycleTorsor.smooth_hom ξ
  let : Nonempty X.left := ⟨p.left (IsLocalRing.closedPoint (AlgebraicClosure F))⟩
  obtain ⟨L, _, _, _, _, x, hx⟩ :=
    Langlands.AlgebraicGeometry.exists_finiteGalois_point_of_smooth F X.hom
  let W := GaloisCocycle.cover F L
  let i : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let r : U ⟶ W := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom i).op
  let q : W ⟶ X := Over.homMk x hx
  let ν := torsorCocycle hX q
  let f := torsorDiff hX (r ≫ q) p
  have hp (Z : Over S) (a : Z ⟶ U) : (a ≫ f) • (a ≫ r ≫ q) = a ≫ p := by
    rw [← ModObj.comp_smul, torsorDiff_smul]
  have hcomp : ξ.Cohomologous (ν.refine r) := by
    refine ⟨f, fun a b => ?_⟩
    symm
    apply eq_torsorDiff hX
    change ((a ≫ f)⁻¹ * ξ.toFun a b * (b ≫ f)) • (b ≫ r ≫ q) = a ≫ r ≫ q
    rw [mul_smul, hp, mul_smul,
      CocycleTorsor.toFun_smul_point, ← hp _ a, ← mul_smul, inv_mul_cancel, one_smul]
  exact ⟨⟨L, r, ν, (locallyTrivial_refine_iff_of_fpqc ν r).mp
    (hξ.of_cohomologous hcomp), hcomp⟩⟩

end

end Langlands.GroupScheme.Cocycle
