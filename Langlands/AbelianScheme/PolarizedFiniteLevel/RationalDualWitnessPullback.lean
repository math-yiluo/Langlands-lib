import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationIsoTransport
import Langlands.AbelianScheme.PolarizedFiniteLevel.Pullback
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeMapAdditivityProof
import Langlands.AlgebraicGeometry.Picard.RationalDualPullbackBaseChange

/-! # Rational dual pullback between chosen dual presentations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness

variable {S T : Scheme.{u}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  {A B C : AbelianScheme S} (P : Prerequisites.{u})
  (WA : DualWitness A) (WB : DualWitness B) (WC : DualWitness C)

/-- The rational-linear extension of the actual dual map between two presentations. -/
abbrev rationalMap : Hom0 A B →ₗ[ℚ] Hom0 (WB.dual P) (WA.dual P) :=
  dualHom0 P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability WA.hasDual WB.hasDual
    (relativeDualSchemeMapAdditivity P.preservation P.stability S A B WA.hasDual WB.hasDual)
    WA.inverseBundle WA.evaluation WB.inverseBundle WB.evaluation WA.geometry WB.geometry

@[simp] theorem rationalMap_ofHom (f : A ⟶ B) :
    WA.rationalMap P WB (homToHom0 f) = homToHom0 (WA.map P WB f) :=
  dualHom0_homToHom0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f

@[simp] theorem rationalMap_id : WA.rationalMap P WA (id0 A) = id0 (WA.dual P) :=
  dualHom0_id _ _ _ _ _ _ _ _ _ _ _ _

theorem rationalMap_comp (f : Hom0 A B) (g : Hom0 B C) :
    WA.rationalMap P WC (comp0 A B C f g) =
      comp0 _ _ _ (WB.rationalMap P WC g) (WA.rationalMap P WB f) :=
  dualHom0_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g

/-- A rational isomorphism induces a contravariant rational dual isomorphism. -/
def rationalMapIso (e : Rationalization.of A ≅ Rationalization.of B) :
    Rationalization.of (WB.dual P) ≅ Rationalization.of (WA.dual P) where
  hom := WA.rationalMap P WB e.hom
  inv := WB.rationalMap P WA e.inv
  hom_inv_id := by
    change comp0 _ _ _ (WA.rationalMap P WB e.hom) (WB.rationalMap P WA e.inv) = id0 _
    rw [← rationalMap_comp P WB WA WB, show comp0 B A B e.inv e.hom = id0 B from e.inv_hom_id,
      rationalMap_id]
  inv_hom_id := by
    change comp0 _ _ _ (WB.rationalMap P WA e.inv) (WA.rationalMap P WB e.hom) = id0 _
    rw [← rationalMap_comp P WA WB WA, show comp0 A B A e.hom e.inv = id0 A from e.hom_inv_id,
      rationalMap_id]

/-- Pullback of a rational dual-valued map using the chosen actual dual witnesses. -/
abbrev rationalPullback (f : Hom0 A B) (lam : Hom0 B (WB.dual P)) : Hom0 A (WA.dual P) :=
  comp0 _ _ _ (comp0 _ _ _ f lam) (WA.rationalMap P WB f)

@[simp] theorem rationalPullback_ofHom (e : A ≅ B) (lam : B ⟶ WB.dual P) :
    WA.rationalPullback P WB (homToHom0 e.hom) (homToHom0 lam) =
      homToHom0 (DualWitness.transportMap P e WA WB lam) := by
  simp only [rationalPullback, rationalMap_ofHom, comp0_homToHom0, transportMap, Category.assoc]

theorem rationalPullback_smul (f : Hom0 A B) (r : ℚ) (lam : Hom0 B (WB.dual P)) :
    WA.rationalPullback P WB f (r • lam) = r • WA.rationalPullback P WB f lam := by
  simp only [rationalPullback, map_smul, LinearMap.smul_apply]

@[simp] theorem rationalPullback_id (lam : Hom0 A (WA.dual P)) :
    WA.rationalPullback P WA (id0 A) lam = lam := by
  simp only [rationalPullback, rationalMap_id, id0_comp0, comp0_id0]

theorem rationalPullback_comp (f : Hom0 A B) (g : Hom0 B C) (lam : Hom0 C (WC.dual P)) :
    WA.rationalPullback P WC (comp0 A B C f g) lam =
      WA.rationalPullback P WB f (WB.rationalPullback P WC g lam) := by
  unfold rationalPullback
  rw [rationalMap_comp P WA WB WC f g]
  simp only [comp0_assoc]

/-- A similitude multiplier is inverted on pulling back by the inverse mark. -/
theorem rationalPullback_inverse_multiple (e : Rationalization.of A ≅ Rationalization.of B)
    (r : ℚˣ) (lamA : Hom0 A (WA.dual P)) (lamB : Hom0 B (WB.dual P))
    (hm : WA.rationalPullback P WB e.hom lamB = (r : ℚ) • lamA) :
    WB.rationalPullback P WA e.inv lamA = ((r⁻¹ : ℚˣ) : ℚ) • lamB := by
  have he := congrArg (WB.rationalPullback P WA e.inv) hm
  rw [← rationalPullback_comp,
    show comp0 B A B e.inv e.hom = id0 B from e.inv_hom_id,
    rationalPullback_id, rationalPullback_smul] at he
  rw [he, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Changing the base of a rational pullback commutes with the canonical dual
comparisons at both endpoints. -/
theorem rationalPullback_baseChange (b : T ⟶ S)
    (WA' : DualWitness ((baseChange b).obj A)) (WB' : DualWitness ((baseChange b).obj B))
    (naturality : DualAbelianBaseChangeNaturalityStatement.{u})
    (f : Hom0 A B) (lam : B ⟶ WB.dual P) :
    comp0 _ _ _ (rationalBaseChangeHom b (WA.rationalPullback P WB f (homToHom0 lam)))
      (homToHom0 (WA.baseChangeIso P b WA').hom) =
    WA'.rationalPullback P WB' (rationalBaseChangeHom b f) (homToHom0 (WB.pullbackMap P b WB' lam)) := by
  let add := relativeDualSchemeMapAdditivity P.preservation P.stability S A B WA.hasDual WB.hasDual
  let add' := relativeDualSchemeMapAdditivity P.preservation P.stability T _ _ WA'.hasDual WB'.hasDual
  have h := rationalDualPullbackBaseChangeHom_commutes P.preservation P.stability P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.universality P.compatibility
    b A B WA.hasDual WA.geometry WA.inverseBundle WA.evaluation WB.hasDual WB.geometry
    WB.inverseBundle WB.evaluation WA'.hasDual WA'.geometry WA'.inverseBundle WA'.evaluation
    WB'.hasDual WB'.geometry WB'.inverseBundle WB'.evaluation add add' naturality f (homToHom0 lam)
  rw [rationalDualPullbackBaseChangeHom, LinearMap.comp_apply, rationalDualBaseChangeHom_homToHom0,
    rationalDualPullbackHom0Linear_apply, rationalDualBaseChangeHom_apply] at h
  exact h

end Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness
