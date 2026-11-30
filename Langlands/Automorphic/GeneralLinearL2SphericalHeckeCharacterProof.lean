import Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterStatement
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Representation.Hecke.UnitaryCornerCharacter
import Langlands.Representation.Unramified.SphericalHeckeCommutativity

/-! # Proof: the spherical Hecke character of an irreducible summand of `L²([GL_n])`

This module proves `GeneralLinearL2SphericalHeckeCharacterStatement`
(`generalLinearL2SphericalHeckeCharacter`). The right regular representation of
`GL_{r+1}(𝔸_F)` on `L²([GL_{r+1}])` preserves the inner product, every adelic point is the product
of a point with trivial component at `p`, which commutes with `GL_{r+1}(F_p)`, and a point of
`GL_{r+1}(F_p)`, and the spherical Hecke algebra of `GL_{r+1}(F_p)` is commutative
(`Unramified.sphericalHeckeAlgebra_mul_comm`). The general statement
`Hecke.exists_cornerCharacter_of_isIrreducibleSubrepresentation` then gives the character. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints
open RestrictionSplitCentre

attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType discreteHeckeLocalTopology
  discreteHeckeLocalTopologicalGroup discreteHeckeLocalMeasurable discreteHeckeLocalBorel
  discreteHeckeLocalHaar

/-- Every adelic point of `GL_{r+1}` is the product of a point commuting with the image of
`GL_{r+1}(F_p)` and a point of `GL_{r+1}(F_p)` inserted at `p`. -/
theorem generalLinear_adelic_eq_mul_ofPlace (F : Type) [Field F] [NumberField F] (r : ℕ)
    (p : Langlands.Global.FinitePlace F)
    (a : AdelicGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))) :
    ∃ b : AdelicGroupPoints F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)),
      (∀ g : FiniteLocalGL F (r + 1) p,
        Commute b (((ofPlace F _ (.inr p)).comp
          (GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
            (placeCompletion F (.inr p))).symm.toMonoidHom) g)) ∧
      ∃ g : FiniteLocalGL F (r + 1) p,
        a = b * ((ofPlace F _ (.inr p)).comp
          (GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
            (placeCompletion F (.inr p))).symm.toMonoidHom) g := by
  set c := atPlace F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
    (.inr p) a
  refine ⟨a * (ofPlace F _ (.inr p) c)⁻¹, fun g => ?_,
    GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
      (placeCompletion F (.inr p)) c, ?_⟩
  · apply ext_atPlace F _
    intro i
    by_cases hi : i = .inr p
    · subst hi
      simp only [MonoidHom.coe_comp, map_mul, map_inv,
        atPlace_ofPlace_same, c, mul_inv_cancel, one_mul, mul_one]
    · obtain ⟨x, hx⟩ : ∃ x, ((ofPlace F _ (.inr p)).comp
          (GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
            (placeCompletion F (.inr p))).symm.toMonoidHom) g = ofPlace F _ (.inr p) x :=
        ⟨_, rfl⟩
      rw [hx]
      simp only [map_mul, map_inv, atPlace_ofPlace_of_ne F _ _ _ hi, inv_one, mul_one, one_mul]
  · simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, inv_mul_cancel_right]

/-- **An irreducible summand of `L²([GL_{r+1}])` with a nonzero spherical vector at `p` has a
spherical Hecke character at `p`.** -/
theorem generalLinearL2SphericalHeckeCharacter :
    GeneralLinearL2SphericalHeckeCharacterStatement := by
  intro F _ _ r p P hP hx
  have : T2Space (FiniteLocalGL F (r + 1) p) :=
    (CompletionPadic.padicField p).canonicalGeneralLinearT2Space (r + 1)
  exact Hecke.exists_cornerCharacter_of_isIrreducibleSubrepresentation
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
    (canonicalL2RightAction F _ centralSplitTorusCharacter
      (isConnectedReductive_generalLinear F (Fin (r + 1))))
    ((ofPlace F _ (.inr p)).comp
      (GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
        (placeCompletion F (.inr p))).symm.toMonoidHom)
    (fun a x y => inner_canonicalL2RightAction
      (isConnectedReductive_generalLinear F (Fin (r + 1))) a x y)
    (generalLinear_adelic_eq_mul_ofPlace F r p)
    (Unramified.sphericalHeckeAlgebra_mul_comm (CompletionPadic.padicField p) r) hP hx

end Langlands.Automorphic.DiscreteHeckeIsolation
