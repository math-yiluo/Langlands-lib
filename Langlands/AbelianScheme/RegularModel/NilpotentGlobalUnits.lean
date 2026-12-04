import Langlands.AbelianScheme.RegularModel.NilpotentUnitPowers
import Langlands.AlgebraicGeometry.Modules.FieldGlobalFunctionsAlgebra
import Langlands.AlgebraicGeometry.Picard.NilpotentUnitReduction
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Perfect

/-! # Lifting units of a reduced proper fibre in characteristic zero -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Polynomial TopologicalSpace
open Langlands.AlgebraicGeometry.Modules
open Langlands.AlgebraicGeometry.Picard.NilpotentUnitReduction

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.RegularModel

private abbrev restrictRing {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    Γ(X, V) →+* Γ(X, U) := (X.presheaf.map (homOfLE h).op).hom

private lemma restrictRing_comp {X : Scheme.{u}} {U V W : X.Opens} (h : U ≤ V) (k : V ≤ W) :
    (restrictRing h).comp (restrictRing k) = restrictRing (h.trans k) := by
  change (X.presheaf.map (homOfLE k).op ≫ X.presheaf.map (homOfLE h).op).hom = _
  rw [← Functor.map_comp]
  rfl

private lemma app_comp_restrictRing {X Y : Scheme.{u}} (i : Y ⟶ X)
    {U V : X.Opens} (h : U ≤ V) :
    (i.app U).hom.comp (restrictRing h) =
      (restrictRing ((Opens.map i.base).monotone h)).comp (i.app V).hom :=
  congrArg CommRingCat.Hom.hom (i.naturality (homOfLE h).op)

/-- A unit on a nilpotent closed subscheme that is a simple root of a lifted monic
polynomial lifts to a global unit. The local simple roots agree on affine overlaps. -/
private lemma exists_global_unit_of_simple_root {X Y : Scheme.{u}} [X.IsSeparated]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (v : Γ(Y, ⊤)ˣ) (P : Γ(X, ⊤)[X]) (hP : P.Monic)
    (hv : (P.map i.appTop.hom).eval (v : Γ(Y, ⊤)) = 0)
    (hd : IsUnit ((P.derivative.map i.appTop.hom).eval (v : Γ(Y, ⊤)))) :
    ∃ w : Γ(X, ⊤)ˣ, Units.map i.appTop.hom.toMonoidHom w = v := by
  classical
  let r (U : X.Opens) := restrictRing (le_top : U ≤ ⊤)
  let s (U : X.Opens) := restrictRing (le_top : i ⁻¹ᵁ U ≤ ⊤)
  have P_red (U : X.Opens) : (P.map (r U)).map (i.app U).hom =
      (P.map i.appTop.hom).map (s U) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ => P.map φ) (app_comp_restrictRing i (le_top : U ≤ ⊤))
  have P_der (U : X.Opens) : ((P.map (r U)).derivative.map (i.app U).hom) =
      (P.derivative.map i.appTop.hom).map (s U) := by
    rw [← derivative_map, P_red, derivative_map, derivative_map]
  let Root (U : X.Opens) (a : Γ(X, U)) : Prop :=
    i.app U a = s U (v : Γ(Y, ⊤)) ∧ (P.map (r U)).eval a = 0
  have lift (U : X.affineOpens) : ∃! a : Γ(X, U.1), Root U.1 a := by
    refine existsUnique_simpleRootLift (i.app U.1).hom (i.app_surjective U.1 U.2)
      (nilpotentKernel_app i hi U.1 U.2) (P.map (r U.1)) (hP.map _) _ ?_ ?_
    · rw [P_red, eval_map_apply, hv, map_zero]
    · rw [P_der, eval_map_apply]
      exact hd.map (s U.1)
  have restrict {U V : X.Opens} (h : U ≤ V) {a : Γ(X, V)} (ha : Root V a) :
      Root U (restrictRing h a) := by
    have hcomp := DFunLike.congr_fun (app_comp_restrictRing i h) a
    constructor
    · change (i.app U).hom (restrictRing h a) = s U (v : Γ(Y, ⊤))
      change (i.app U).hom (restrictRing h a) =
        restrictRing ((Opens.map i.base).monotone h) ((i.app V).hom a) at hcomp
      have hval : (i.app V).hom a = s V (v : Γ(Y, ⊤)) := ha.1
      rw [hcomp, hval]
      exact DFunLike.congr_fun (restrictRing_comp ((Opens.map i.base).monotone h)
        (le_top : i ⁻¹ᵁ V ≤ ⊤)) (v : Γ(Y, ⊤))
    · have he : (restrictRing h).comp (r V) = r U := restrictRing_comp h le_top
      rw [← he, ← Polynomial.map_map, eval_map_apply, ha.2, map_zero]
  choose a ha huniq using lift
  have hau (U : X.affineOpens) : IsUnit (a U) := by
    apply isUnit_of_map_isUnit_of_nilpotent_ker (i.app U.1).hom (i.app_surjective U.1 U.2)
      (nilpotentKernel_app i hi U.1 U.2)
    exact (ha U).1 ▸ (v.isUnit.map (s U.1))
  let F := unitsSheaf X.presheaf X.sheaf.property
  let G := unitsSheaf ((Opens.map i.base).op ⋙ Y.presheaf)
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf i.base Y.sheaf.property)
  let cover (U : X.affineOpens) : X.Opens := U.1
  have hcov : (⊤ : X.Opens) ≤ iSup cover := (iSup_affineOpens_eq_top X).ge
  obtain ⟨w, hw, -⟩ := F.existsUnique_gluing' cover ⊤ (fun _ => homOfLE le_top) hcov
    (fun U => Additive.ofMul (hau U).unit) (by
      intro U V
      apply Additive.toMul.injective
      apply Units.ext
      change restrictRing (inf_le_left : U.1 ⊓ V.1 ≤ U.1) ((hau U).unit : Γ(X, U.1)) =
        restrictRing (inf_le_right : U.1 ⊓ V.1 ≤ V.1) ((hau V).unit : Γ(X, V.1))
      rw [(hau U).unit_spec, (hau V).unit_spec]
      let W : X.affineOpens := ⟨U.1 ⊓ V.1, U.2.inf V.2⟩
      exact (huniq W _ (restrict inf_le_left (ha U))).trans
        (huniq W _ (restrict inf_le_right (ha V))).symm)
  refine ⟨w.toMul, ?_⟩
  apply Additive.ofMul.injective
  change (unitsReduction i).hom.app (op ⊤) w = (Additive.ofMul v : G.1.obj (op ⊤))
  apply G.eq_of_locally_eq' cover ⊤ (fun _ => homOfLE le_top) hcov
  intro U
  rw [← ConcreteCategory.comp_apply, ← (unitsReduction i).hom.naturality, ConcreteCategory.comp_apply]
  rw [hw U]
  apply Additive.toMul.injective
  apply Units.ext
  change i.app U.1 ((hau U).unit : Γ(X, U.1)) = s U.1 (v : Γ(Y, ⊤))
  rw [(hau U).unit_spec]
  exact (ha U).1

/-- Global units on a reduced proper scheme over a characteristic-zero field lift
across a nilpotent closed immersion when the coefficient ring surjects onto the field. -/
lemma globalUnits_surjective_of_proper_reduced_charZero {R k : Type u} [CommRing R]
    [Field k] [CharZero k] {X Y : Scheme.{u}} [X.IsSeparated] [IsReduced Y]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (x : X ⟶ Spec (.of R)) (y : Y ⟶ Spec (.of k)) [IsProper y]
    (φ : R →+* k) (hφ : Function.Surjective φ)
    (w : i ≫ x = y ≫ Spec.map (CommRingCat.ofHom φ)) :
    Function.Surjective (Units.map i.appTop.hom.toMonoidHom) := by
  intro v
  let : Algebra k Γ(Y, ⊤) := GlobalFunctionsAlgebra.algebra y
  let : Module.Finite k Γ(Y, ⊤) := FieldGlobalFunctions.finite_algebra y
  let P := minpoly k (v : Γ(Y, ⊤))
  have hP : P.Monic := minpoly.monic (IsIntegral.of_finite k _)
  have hz : aeval (v : Γ(Y, ⊤)) P = 0 := minpoly.aeval _ _
  have hsep : P.Separable := PerfectField.separable_iff_squarefree.mpr
    ((minpoly.isRadical k (v : Γ(Y, ⊤))).squarefree (minpoly.ne_zero_of_finite _ _))
  have hder : IsUnit (aeval (v : Γ(Y, ⊤)) P.derivative) := by
    obtain ⟨b, c, e⟩ := hsep
    have he := congrArg (aeval (v : Γ(Y, ⊤))) e
    rw [map_add, map_mul, map_mul, hz, mul_zero, zero_add, map_one, mul_comm] at he
    exact IsUnit.of_mul_eq_one _ he
  obtain ⟨Q, hQ, _, hQm⟩ := lifts_and_natDegree_eq_and_monic
    (show P ∈ lifts φ from Polynomial.map_surjective φ hφ P) hP
  let α := (DerivedSections.structureRingHom x).hom
  let β := (DerivedSections.structureRingHom y).hom
  have hstruct : i.appTop.hom.comp α = β.comp φ :=
    congrArg CommRingCat.Hom.hom
      (GlobalFunctionsAlgebra.structureRingHom_naturality (CommRingCat.ofHom φ) x y i w)
  have hmaps : (Q.map α).map i.appTop.hom = P.map β := by
    rw [Polynomial.map_map, hstruct, ← Polynomial.map_map, hQ]
  refine exists_global_unit_of_simple_root i hi v (Q.map α) (hQm.map _) ?_ ?_
  · rw [hmaps, Polynomial.eval_map]
    exact hz
  · rw [← derivative_map, hmaps, derivative_map, Polynomial.eval_map]
    exact hder

end Langlands.AbelianScheme.RegularModel
