import Langlands.BaseChange.Unitary.SimilitudeRigidAction
import Langlands.BaseChange.Unitary.SimilitudeTransporterRigidity

/-! # Infinitesimal rigidity of a regular torus point after scalar extension -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- Conjugation by the constant lift has no nontrivial generalized fixed vectors. -/
def SimilitudeRigidPoint {k S : Type} [Field k] [CommRing S] [Algebra k S]
    {G : GroupScheme (Spec (CommRingCat.of k))} (g : G.affinePoints (CommAlgCat.of k S)) : Prop :=
  SimilitudeRigidAction (Lie.reduction G (A := S)) (MulAut.conj (Lie.constant G g)).toMonoidHom

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G : GroupScheme (Spec (CommRingCat.of k))}

section Transport

variable {S : Type} [CommRing S] [Algebra k S]
local notation "P" => CommAlgCat.of k S

theorem SimilitudeRigidPoint.of_conj {g y : G.affinePoints P} (hy : SimilitudeRigidPoint y)
    (c : G.affinePoints P) (hc : c⁻¹ * g * c = y) : SimilitudeRigidPoint g := by
  let j := MulAut.conj (Lie.constant G c)⁻¹
  apply SimilitudeRigidAction.inner_of_injective (r' := Lie.reduction G (A := S))
    j.toMonoidHom j.injective
  · intro x hx
    simp [j, hx]
  · have he : j.toMonoidHom (Lie.constant G g) = Lie.constant G y := by
      simp [j, ← hc]
    rw [he]
    exact hy

theorem SimilitudeRigidPoint.of_baseChange (F : Type) [Field F] [Algebra k F]
    [Algebra F S] [IsScalarTower k F S] {g : G.affinePoints P}
    (h : SimilitudeRigidPoint (affinePointsBaseChangeMulEquiv k F S G g)) :
    SimilitudeRigidPoint g := by
  let B := (GroupScheme.baseChange (Spec.algebraMap k F)).obj G
  let e := affinePointsBaseChangeMulEquiv k F (DualNumber S) G
  apply SimilitudeRigidAction.inner_of_injective (r' := Lie.reduction B (A := S))
    e.toMonoidHom e.injective
  · intro x hx
    have he : Lie.reduction B (e x) = affinePointsBaseChangeMulEquiv k F S G (Lie.reduction G x) :=
      affinePointsBaseChangeMulEquiv_naturality k F _ _ G (TrivSqZeroExt.fstHom F S S) x
    exact he.trans (by rw [hx, map_one])
  · have he : e.toMonoidHom (Lie.constant G g) =
        Lie.constant B (affinePointsBaseChangeMulEquiv k F S G g) :=
      (affinePointsBaseChangeMulEquiv_naturality k F _ _ G (TrivSqZeroExt.inlAlgHom F S S) g).symm
    rw [he]
    exact h

end Transport

local notation "Ω" => AlgebraicClosure F
local notation "lift" => geometricPointMap (k := k) (F := F)

theorem SimilitudeRigidPoint.of_geometric [IsAffine G.X.left] {g : G.affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeRigidPoint (lift G g)) : SimilitudeRigidPoint g := by
  let f := (Algebra.ofId F Ω).restrictScalars k
  let a := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) f
  let j := Lie.affineMap G a
  have ha : Function.Injective a := fun x y he => TrivSqZeroExt.ext
    (f.injective (congrArg TrivSqZeroExt.fst he)) (f.injective (congrArg TrivSqZeroExt.snd he))
  have hj : Function.Injective j := by
    intro x y he
    apply G.affinePointEvaluation_injective (CommAlgCat.of k (DualNumber F))
    funext u
    change G.affinePointMap (CommAlgCat.ofHom a) x = G.affinePointMap (CommAlgCat.ofHom a) y at he
    have he' := congrArg (fun z => G.affinePointEvaluation (CommAlgCat.of k (DualNumber Ω)) z u) he
    rw [affinePointEvaluation_map, affinePointEvaluation_map] at he'
    exact ha he'
  apply SimilitudeRigidAction.inner_of_injective (r' := Lie.reduction G (A := Ω)) j hj
  · intro x hx
    exact (lieKernelMap G f ⟨x, hx⟩).property
  · have he : j (Lie.constant G g) = Lie.constant G (lift G g) := by
      change Lie.affineMap G a (Lie.constant G g) = Lie.constant G (Lie.affineMap G f g)
      simp only [Lie.constant, ← Lie.affineMap_comp]
      have hh : a.comp (TrivSqZeroExt.inlAlgHom k F F) = (TrivSqZeroExt.inlAlgHom k Ω Ω).comp f := by
        apply AlgHom.ext
        intro x
        exact TrivSqZeroExt.ext rfl (map_zero f)
      rw [hh]
    rw [he]
    exact h

section Splitting

variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
  [LocallyOfFiniteType H.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {t : T.toGrp ⟶ H} {g : H.affinePoints (CommAlgCat.of F F)}
  {S : Type} [CommRing S] [Algebra (AlgebraicClosure F) S] [Algebra F S] [IsScalarTower F (AlgebraicClosure F) S]

private theorem rigid_of_torus (ht : IsSimilitudeCentralizerTorus g t) :
    SimilitudeRigidPoint (H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F S)) g) := by
  let H' := (GroupScheme.baseChange (Spec.algebraMap F Ω)).obj H
  let T' := (CommGroupScheme.baseChange (Spec.algebraMap F Ω)).obj T
  let t' : T'.toGrp ⟶ H' := (GroupScheme.baseChange (Spec.algebraMap F Ω)).map t
  have hT : IsTorus T'.toGrp := ht.1.baseChange (K := Ω)
  have hs := hT.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have : IsAffineHom H.X.hom := inferInstance
  have : IsAffineHom H'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ inferInstance
  have : IsAffine H'.X.left := isAffine_of_isAffineHom H'.X.hom
  have : LocallyOfFiniteType H'.X.hom :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
  let u := H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F Ω)) g
  let y := affinePointsBaseChangeMulEquiv F Ω Ω H u
  have hu : u ∈ (GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F Ω)).range := by
    rw [ht.2.2, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  obtain ⟨a, ha⟩ := hu
  have hy : y ∈ (GroupScheme.affinePointsTarget T'.toGrp t' (CommAlgCat.of Ω Ω)).range :=
    ⟨affinePointsBaseChangeMulEquiv F Ω Ω T.toGrp a,
      (affinePointsBaseChangeMulEquiv_comp (L := Ω) t a).symm.trans
        (congrArg (affinePointsBaseChangeMulEquiv F Ω Ω H) ha)⟩
  apply SimilitudeRigidPoint.of_baseChange Ω
  have he : H'.affinePointMap (CommAlgCat.ofHom (Algebra.ofId Ω S)) y =
      affinePointsBaseChangeMulEquiv F Ω S H
        (H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F S)) g) := bc_test Ω S g
  rw [← he]
  have hconst : Lie.constant H' (H'.affinePointMap (CommAlgCat.ofHom (Algebra.ofId Ω S)) y) =
      H'.affinePointMap (CommAlgCat.ofHom (Algebra.ofId Ω (DualNumber S))) y := by
    change Lie.affineMap H' (TrivSqZeroExt.inlAlgHom Ω S S) (Lie.affineMap H' (Algebra.ofId Ω S) y) =
      Lie.affineMap H' (Algebra.ofId Ω (DualNumber S)) y
    rw [← Lie.affineMap_comp]
    rfl
  unfold SimilitudeRigidPoint
  rw [hconst]
  exact similitudeRigidAction_split (T := T') t' hs y hy

end Splitting

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Type} [CommRing S] [Algebra (AlgebraicClosure F) S] [Algebra F S] [IsScalarTower F (AlgebraicClosure F) S]
  [Algebra k S] [IsScalarTower k F S]

/-- A point with torus centralizer acts rigidly over the algebraic closure
and over every further coefficient algebra. -/
theorem similitudeRigidPoint_of_torus {g : G.affinePoints (CommAlgCat.of k F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ (GroupScheme.baseChange (Spec.algebraMap k F)).obj G}
    (ht : IsSimilitudeCentralizerTorus (affinePointsBaseChangeMulEquiv k F F G g) t) :
    SimilitudeRigidPoint (G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F S).restrictScalars k)) g) := by
  have : LocallyOfFiniteType ((GroupScheme.baseChange (Spec.algebraMap k F)).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
  apply SimilitudeRigidPoint.of_baseChange F
  rw [← affinePointsBaseChangeMulEquiv_naturality]
  exact rigid_of_torus ht

end Langlands.BaseChange.Unitary
