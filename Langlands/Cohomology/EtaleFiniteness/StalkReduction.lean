import Langlands.Cohomology.DivisibleSystem.PowerReductionTransport
import Langlands.Geometry.EtaleDerivedSections
import Langlands.Geometry.EtaleInverseImageLinear
import Langlands.Shimura.Coefficients.HarrisReduction
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! # Scalar reduction on small-étale stalks -/

noncomputable section

namespace Langlands.Cohomology

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Shimura.Coefficients
open scoped Pointwise

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
variable (P : X.smallEtaleTopology.Point)

private abbrev pointStalk : ModuleSheaf X R ⥤ ModuleCat.{u} R :=
  P.sheafFiber (A := ModuleCat.{u} R)

local notation "Fiber" => pointStalk (R := R) P

/-- Taking the stalk at a point of the small étale site is linear on
module sheaf morphisms. -/
theorem smallEtaleStalkLinear : (Fiber).Linear R := by
  constructor
  intro F G f r
  change (P.presheafFiber (A := ModuleCat.{u} R)).map (r • f).hom =
    r • (P.presheafFiber (A := ModuleCat.{u} R)).map f.hom
  apply P.presheafFiber_hom_ext
  intro U x
  rw [P.toPresheafFiber_naturality, Linear.comp_smul, P.toPresheafFiber_naturality]
  change (r • f.hom.app (op U)) ≫ _ = _
  rw [Linear.smul_comp]

/-- The image of a scalar-power cokernel transition on a stalk is
surjective and its kernel is the image of the same scalar power. -/
theorem stalkTransition_surjective_ker {a : R} {L : ℕᵒᵖ ⥤ ModuleSheaf X R} {r : ℕ → ℕ}
    (hL : IsPowerCokernelSystem a L r) {n m : ℕ} (h : n ≤ m) :
    let g := ((Fiber).map (L.map (homOfLE h).op)).hom
    Function.Surjective g ∧ LinearMap.ker g = (Ideal.span {a} ^ r n) • ⊤ := by
  have : (Fiber).Linear R := smallEtaleStalkLinear P
  have hP := IsPowerCokernelSystem.map Fiber
    (fun _ A => by rw [Functor.map_smul, (Fiber).map_id A]) hL
  obtain ⟨w, ⟨hc⟩⟩ := hP n m h
  let g := (L ⋙ Fiber).map (homOfLE h).op
  let s := ShortComplex.mk (a ^ r n • 𝟙 ((L ⋙ Fiber).obj (op m))) g w
  have hs : s.Exact := s.exact_of_g_is_cokernel hc
  have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker s).mp hs
  have he : Epi g := Cofork.IsColimit.epi hc
  refine ⟨(ModuleCat.epi_iff_surjective g).mp he, ?_⟩
  change LinearMap.ker g.hom = _
  change LinearMap.range (a ^ r n • 𝟙 ((L ⋙ Fiber).obj (op m))).hom = LinearMap.ker g.hom at hr
  rw [← hr]
  ext x
  exact (mem_principalPower_smul_top a (r n) x).symm

end Langlands.Cohomology
