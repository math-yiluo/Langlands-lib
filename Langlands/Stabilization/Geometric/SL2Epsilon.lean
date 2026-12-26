import Langlands.Stabilization.Geometric.SL2TorusTrace
import Langlands.Stabilization.Geometric.TorusEpsilon
import Langlands.Stabilization.Geometric.OrbitalSupportProof

/-! # The diagonal epsilon test in the split SL₂ trace formula -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme SpecialLinear.BinaryUpper
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

/-- On a torus the invariant orbital expansion can only involve the
ordinary elliptic generators. -/
theorem OrbitalLevis.elliptic_of_torus {A : CoefficientCase.{u,v,w,r} F}
    (R : OrbitalLevis A) (i : A.G.Index) (ht : IsTorus (A.G.component i).G)
    (h : R.InvariantGenerated) (x : A.D.Γ) (hx : A.C.a x ≠ 0) : x ∈ A.D.Γell := by
  have hp : R.ProperGenerated := by
    intro q
    rw [CoefficientCase.properSum_of_torus i ht]
    exact zero_mem _
  have hΓ := ((orbitalSupport R).2.2.2.2 h hp).2.1 x hx
  exact hΓ.elim id fun ⟨j, _⟩ => ((R.isEmpty_of_torus i ht).false j).elim

namespace SL2ParabolicData

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {TV : GeometricTests ζ V} {P : ParabolicTerms.{u,v,w,r} TV}
    (K : SL2ParabolicData P)

theorem diagonal_isTorus : IsTorus ((P.term K.M).M.component K.m).G :=
  (IsSplitTorus.of_iso K.torus
    (Diagonalizable.isSplitTorus (CommRingCat.of F) (AddEquiv.refl DiagonalLattice.{u}))).isTorus

variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H TV.space} (D : ProductEvaluation p X)
    (C J : ∀ i, Submodule ℂ (H i))
    (E : EpsilonData (P.places K.M K.m) J (P.term K.M).basis.Γ)
    (N : (P.term K.M).basis.RegularNormalization)
    (Y : TraceExpansion (P.term K.M).toCase ↥(P.places K.M K.m))
    (L : E.onOrbits.LocalLifts C Y.tests
      (fun c => (P.term K.M).basis.invariant ((P.term K.M).basis.orbital c)))

/-- The epsilon transform on actual tests of the diagonal torus. -/
def diagonalEpsilon : twoPlaceZero p C Set.univ J →ₗ[ℂ] (P.term K.M).tests.space :=
  E.torusTest K.diagonal_isTorus K.singleM N C D L

theorem diagonalEpsilon_cuspidal (f : twoPlaceZero p C Set.univ J) :
    K.diagonalEpsilon D C J E N Y L f ∈ TraceProducts.cuspidal Y.tests :=
  E.torusTest_cuspidal K.diagonal_isTorus K.singleM N C D L f

variable (hg : Y.levis.InvariantGenerated)
    (hb : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) →
      ∀ x ∈ (P.term K.M).basis.Γell, ∃ o, K.Binary (p := p) J E f o x)
    (f : twoPlaceZero p C Set.univ J)

include hg hb

theorem diagonal_summands :
    P.endoscopicTerm K.M f - P.invariantTerm K.M f =
      (P.term K.M).coefficients.invariantTerm .orbital (K.diagonalEpsilon D C J E N Y L f) := by
  funext x
  rw [Pi.sub_apply, ParabolicTerms.endoscopicTerm, ParabolicTerms.invariantTerm, K.coefficients,
    ← mul_sub]
  change _ = (P.term K.M).coefficients.a x * (P.term K.M).basis.invariant x _
  by_cases hx : (P.term K.M).coefficients.a x = 0
  · rw [hx, zero_mul, zero_mul]
  have hmem : x ∈ (P.term K.M).basis.Γell :=
    Y.levis.elliptic_of_torus K.m K.diagonal_isTorus hg x hx
  have h : ((P.term K.M).endoscopicWeighted x - (P.term K.M).weighted x).domRestrict
      (twoPlaceZero p C Set.univ J) =
      ((LinearMap.proj x).comp (E.localized D)).domRestrict (twoPlaceZero p C Set.univ J) := by
    rw [D.twoPlaceZero_eq C J]
    apply ProductEvaluation.ext_products
    rintro g ⟨hc, hj⟩
    obtain ⟨o, ho⟩ := hb g hc hj x hmem
    exact K.difference sl2GeometricFactor D J E g hj o x ho
  have hd : (P.term K.M).endoscopicWeighted x f - (P.term K.M).weighted x f =
      E.localized D f x := DFunLike.congr_fun h f
  rw [hd]
  obtain ⟨c, _, rfl⟩ := hmem
  exact congrArg (_ * ·) (E.torusTest_apply K.diagonal_isTorus K.singleM N C D L f c).symm

variable (hi : (Function.support (P.invariantTerm K.M f)).Finite)

include hi

include D N L in
theorem finite_endoscopicTerm : (Function.support (P.endoscopicTerm K.M f)).Finite := by
  have h := (((geometricExpansion (P.term K.M).coefficients).1 .orbital Y.support).2.2.2.1
    (K.diagonalEpsilon D C J E N Y L f)).1
  rw [sub_eq_iff_eq_add.mp (K.diagonal_summands D C J E N Y L hg hb f)]
  exact (h.union hi).subset (Function.support_add _ _)

variable (hy : Y.InvariantInput)

include hy

theorem diagonal_trace :
    P.endoscopicPar f - P.invariantPar f =
      (1 / 2 : ℂ) * Y.trace.invariant (K.diagonalEpsilon D C J E N Y L f) := by
  have he := K.finite_endoscopicTerm D C J E N Y L hg hb f hi
  have h := K.diagonal_summands D C J E N Y L hg hb f
  have hf := (((geometricExpansion (P.term K.M).coefficients).1 .orbital Y.support).2.2.2.1
    (K.diagonalEpsilon D C J E N Y L f)).1
  rw [ParabolicTerms.endoscopicPar, ParabolicTerms.invariantPar, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem K.M (Finset.mem_univ _) (fun R _ hn => (hn (K.unique R)).elim),
    K.weylRatio sl2GeometricFactor, ← mul_sub, ← finsum_sub_distrib he hi,
    Y.invariant_of_torus K.m K.diagonal_isTorus hy]
  exact congrArg (_ * ·) ((finsum_congr fun x => congrFun h x).trans
    (CoefficientFamilies.invariantForm_of_finite _ _ _ hf).symm)

/-- The places, Weyl factor and (3.13) on the two-place intersection.
The coordinates of the hat trace are those of the constructed test. -/
theorem diagonal_application :
    P.places K.M K.m = Finset.univ.filter (fun v : V => v.val.isRight) ∧
    P.weylRatio K.M = 1 / 2 ∧
    P.endoscopicPar f - P.invariantPar f =
      (1 / 2 : ℂ) * Y.hatInvariant
        (LinearMap.pi (P.term K.M).basis.invariant (K.diagonalEpsilon D C J E N Y L f)) := by
  refine ⟨K.places sl2GeometricFactor, K.weylRatio sl2GeometricFactor, ?_⟩
  let g := K.diagonalEpsilon D C J E N Y L f
  have hf := (((geometricExpansion (P.term K.M).coefficients).1 .orbital Y.support).2.2.2.1 g).1
  rw [K.diagonal_trace D C J E N Y L hg hb f hi hy,
    Y.hatInvariant_apply geometricExpansion hy (LinearMap.pi (P.term K.M).basis.invariant g)
      ⟨g, K.diagonalEpsilon_cuspidal D C J E N Y L f, fun _ => rfl⟩,
    Y.invariant_of_torus K.m K.diagonal_isTorus hy]
  exact congrArg (_ * ·) (CoefficientFamilies.invariantForm_of_finite _ _ _ hf)

end SL2ParabolicData
end Langlands.Stabilization.Geometric
