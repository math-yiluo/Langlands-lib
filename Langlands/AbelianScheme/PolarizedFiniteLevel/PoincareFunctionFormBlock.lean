import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareResidueBlock
import Langlands.AbelianScheme.ArtinianHodgeFunctionFree
import Langlands.Algebra.ResidueSurjectiveBijective
import Langlands.Algebra.TensorContractionBlocks

/-! # Perfectness of the function–form block of the Poincaré cross tensor -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.Scheme Langlands.SchemeModule Langlands.Algebra

attribute [local instance] Ideal.Quotient.field

variable (P : Prerequisites.{u}) {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] (A : AbelianScheme (Spec (CommRingCat.of R))) (Wt : DualWitness A)
  (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (V : Scheme.AffineOpenCover.{u} (Wt.dual P).X.left) [Finite V.I₀]

/-- If a tensor of first de Rham classes refines to the first Chern class of the
Poincaré bundle and is decomposed into a part with closed forms on the first
factor and a part `v` with closed forms on the second, then the function block
of `v` is perfect, provided the closed forms of the dual and the function
cohomology have equal rank. -/
theorem tensorContraction_bijective_functionFormBlock
    (t : H1 A.X.hom U ⊗[R] H1 (Wt.dual P).X.hom V)
    (ht : RefinesToFirstChern (A.X ⊗ (Wt.dual P).X).hom
      (productAffineCover (abelianProductIsPullback A (Wt.dual P)) U V) (Wt.poincare P)
      (crossCupH1 (πP := (A.X ⊗ (Wt.dual P).X).hom) rfl
        (abelianProductIsPullback A (Wt.dual P)) U V t))
    (u : closedForms A.X.hom U ⊗[R] H1 (Wt.dual P).X.hom V)
    (v : H1 A.X.hom U ⊗[R] closedForms (Wt.dual P).X.hom V)
    (hdec : t = (closedFormClass A.X.hom U).rTensor _ u +
      (closedFormClass (Wt.dual P).X.hom V).lTensor _ v)
    (hrank : Module.finrank R (closedForms (Wt.dual P).X.hom V) =
      Module.finrank R (structureH1 A.X.hom U)) :
    Function.Bijective (tensorContraction ((toStructureH1 A.X.hom U).rTensor _ v)) := by
  let I := IsLocalRing.maximalIdeal R
  let W' := Wt.pullback P (quotientBaseMap I)
  obtain ⟨U', hfin, γ, hγ, hτ⟩ := exists_residueCover_crossResidue_eq P I A Wt W' U V t ht u v hdec
  have := hfin
  obtain ⟨hGfin, hGfree⟩ := closedForms_finite_free (Wt.dual P) V
  have : Module.Free R (structureH1 A.X.hom U) := structureH1_free_artinian A U
  have : Module.Finite R (structureH1 A.X.hom U) := structureH1_finite A.X.hom U
  apply tensorContraction_bijective_of_comm
  let e := structureH1ResidueEquiv A U U'
  have : FiniteDimensional (R ⧸ I) (structureH1 (scalarStructure A.X.hom (R ⧸ I)) U') := by
    have h := Module.Finite.equiv e
    exact h
  have hF : Module.finrank (R ⧸ I) (structureH1 (scalarStructure A.X.hom (R ⧸ I)) U') =
      Module.finrank R (structureH1 A.X.hom U) := by
    have h1 := e.finrank_eq
    have h2 : Module.finrank (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField R ⊗[R] structureH1 A.X.hom U) =
        Module.finrank R (structureH1 A.X.hom U) := Module.finrank_baseChange
    exact h1.symm.trans h2
  let bG := Module.Free.chooseBasis R (closedForms (Wt.dual P).X.hom V)
  refine bijective_of_reduction_surjective_of_addHom I
    (bG.toDualEquiv.finrank_eq.symm.trans hrank) hF _ (residueStructureMap U U' γ hγ)
    (residueStructureMap_smul U U' γ hγ) ?_
  intro y
  let Φ := dualTangentStructureH1Equiv (quotientBaseChange I A) W'.hasDual P.preservation U'
  let τ := Φ.symm y
  let c := residueTangentPoint P I A Wt W' τ
  let hc := residueTangentPoint_hom P I A Wt W' τ
  let τ₀ := originChart P I A Wt W' V
  let hτ₀ := residueTangentPoint_originChart P I A Wt W' V τ
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ R I).toLinearMap
    (closedFormPointValue V c hc τ₀ hτ₀) Ideal.Quotient.mk_surjective
  refine ⟨φ, ?_⟩
  have key : ∀ x : structureH1 A.X.hom U ⊗[R] closedForms (Wt.dual P).X.hom V,
      residueStructureMap U U' γ hγ (tensorContraction (TensorProduct.comm R _ _ x) φ) =
        crossResidue U V U' γ hγ c hc τ₀ hτ₀ x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul q ω =>
      rw [TensorProduct.comm_tmul, tensorContraction_tmul, residueStructureMap_smul,
        crossResidue_tmul]
      exact congrArg (· • residueStructureMap U U' γ hγ q) (LinearMap.congr_fun hφ ω)
    | add x y hx hy =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy]
      exact (map_add _ x y).symm
  exact (key _).trans ((hτ τ).trans (Φ.apply_symm_apply y))

end Langlands.AbelianScheme.PolarizedFiniteLevel
