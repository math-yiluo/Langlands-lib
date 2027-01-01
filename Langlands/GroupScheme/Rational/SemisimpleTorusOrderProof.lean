import Langlands.GroupScheme.Rational.SemisimpleTorusOrderStatement
import Langlands.GroupScheme.Rational.SimpleRootFrobenius
import Langlands.GroupScheme.Rational.TorusOrderProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.SplitSemisimplicity
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Lie.DynamicPointCount

/-! # The torus factor for semisimple groups over finite fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme
namespace SemisimpleTorusOrder

/-- A full-rank independent family permuted by an endomorphism determines
the determinant even if it spans a proper sublattice. -/
theorem determinant_of_permuted_family
    {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {I : Type*} [Fintype I] {r : ℕ} (hr : Module.finrank ℤ M = r)
    (hI : Fintype.card I = r) (v : I → M) (hv : LinearIndependent ℤ v)
    (F : M →ₗ[ℤ] M) (τ : Equiv.Perm I) (hF : ∀ t, F (v t) = v (τ t)) (q : ℕ) :
    ∃ σ : Equiv.Perm (Fin r), (Function.fixedPoints σ).ncard = (Function.fixedPoints τ).ncard ∧
      LinearMap.det (q • LinearMap.id - F) = Matrix.det (q • 1 - σ.permMatrix ℤ) := by
  let e := (Fintype.equivFinOfCardEq hI).symm
  let σ : Equiv.Perm (Fin r) := e.trans (τ.trans e.symm)
  have he (i : Fin r) : e (σ i) = τ (e i) := e.apply_symm_apply _
  refine ⟨σ, ?_, ?_⟩
  · refine Nat.card_congr (e.subtypeEquiv fun i => ?_)
    change σ i = i ↔ τ (e i) = e i
    rw [← he, e.injective.eq_iff]
  let b := Module.finBasisOfFinrankEq ℤ M hr
  let g := b.constr ℤ (v ∘ e)
  let U := b.constr ℤ (b ∘ σ)
  have hg : LinearMap.det g ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr (b.injective_constr_of_linearIndependent (hv.comp e e.injective)))
  have hcomm : (q • LinearMap.id - F).comp g = g.comp (q • LinearMap.id - U) := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_nsmul, g, U, Module.Basis.constr_basis,
      Function.comp_apply, hF, he]
  have hdet : LinearMap.det (q • LinearMap.id - F) = LinearMap.det (q • LinearMap.id - U) := by
    apply mul_right_cancel₀ hg
    rw [← LinearMap.det_comp, hcomm, LinearMap.det_comp, mul_comm]
  have hmat : (LinearMap.toMatrix b b U).transpose = σ.permMatrix ℤ := by
    ext i j
    simp [U, LinearMap.toMatrix_apply, Equiv.toPEquiv_apply, Finsupp.single_apply]
  rw [hdet, ← LinearMap.det_toMatrix b, ← Matrix.det_transpose, map_sub, map_nsmul,
    LinearMap.toMatrix_id, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hmat]

end SemisimpleTorusOrder

open SimpleRootFiber SemisimpleTorusOrder

set_option maxHeartbeats 1600000 in
/-- For a semisimple group the linear coefficient of the torus determinant
is controlled by the same simple roots as the first-order Bruhat term. -/
theorem semisimpleTorusOrder : SemisimpleTorusOrderStatement.{u} := by
  classical
  intro k _ _ G _ hG S T _ i hi j hj hc ν hν
  let : Fintype k := Fintype.ofFinite k
  let : Smooth G.X.hom := hG.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  have hjc := hj.2.1
  let : LocallyOfFiniteType T.toGrp.X.hom := hjc.locallyOfFiniteType
  obtain ⟨s, _, hs⟩ := hi.1.factorInClosedSubgroup hjc ((range_le_torusCentralizer i).trans hc.2.ge)
  subst i
  let f : S ⟶ T := Additive.ofMul s
  have hself : torusCentralizer j = SubgroupFunctor.range j :=
    le_antisymm ((torusCentralizer_le_of_factor j (s ≫ j) s rfl).trans hc.2.ge)
      (range_le_torusCentralizer j)
  obtain ⟨K, _, _, _, _, hK⟩ := torusFiniteGaloisSplitting k T.toGrp hj.1
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  let b := algebraBaseMap k K
  let G' := (GroupScheme.baseChange b).obj G
  let T' := (CommGroupScheme.baseChange b).obj T
  let j' : T'.toGrp ⟶ G' := (GroupScheme.baseChange b).map j
  have hGK : IsSemisimple G' := hG.baseChange_of_algebraicExtension (K := K)
  have hred := hGK.isConnectedReductive
  let : IsAffineHom G'.X.hom := hred.isAffineHom
  have hjK : IsMaximalTorus (T := T') j' :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K hj.1 hjc hself
  let : IsAffineHom T'.toGrp.X.hom := hjK.2.1.isAffineHom
  obtain ⟨J, hJ, P, hP, hPred⟩ := rootDatumExistence K G' hred T' hK j' hjK
  let : Fintype J := Fintype.ofFinite J
  let : P.IsReduced := hPred
  have hreg := regular_root_pairing k K f j hP hi hc hK ν hν
  let B := IsRootDatumOf.regularCocharacterBase k K (P := P)
    (cocharacterLattice.baseChange b T (ν ≫ f)) hreg
  let τ := IsRootDatumOf.descendedRegularCocharacterSimpleAction k K j hP (ν ≫ f) hreg
    (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
  let F := characterLattice.galoisRepresentation k K T
    (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
  obtain ⟨hfree, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite
    (T := T') hK
  have hr : Module.finrank ℤ (characterLattice T') = Lie.dimension T.toGrp :=
    (IsSplitTorus.finrank_characterLattice_eq_lieDimension (T := T') hK).trans
      (TorusExistence.finrank_lieKernel_baseChange T.toGrp K)
  have hv : LinearIndependent ℤ (fun t : B.support => P.root t) := B.linearIndepOn_root
  have hI : Fintype.card B.support = Lie.dimension T.toGrp := by
    have hspan := finrank_span_eq_card hv
    change Module.finrank ℤ (Submodule.span ℤ (Set.range (P.root ∘ ((↑) : B.support → J)))) =
      Fintype.card B.support at hspan
    have heq : Submodule.span ℤ (Set.range (P.root ∘ ((↑) : B.support → J))) =
        P.rootSpan ℤ := by rw [Set.range_comp, Subtype.range_coe, B.span_root_support]
    rw [heq] at hspan
    exact hspan.symm.trans (((Submodule.finiteQuotient_iff (P.rootSpan ℤ)).mp
      ((splitSemisimpleRootDatum K G' hred T' hK j' hjK J P hP).1.mp hGK)).trans hr)
  obtain ⟨σ, hfix, hdet⟩ := determinant_of_permuted_family hr hI _ hv F τ
    (fun t => (IsRootDatumOf.descendedRegularCocharacterSimpleAction_root
      k K j hP (ν ≫ f) hreg _ t).symm) (Fintype.card k)
  refine ⟨σ, hfix.trans (simple_fixed_count k K f j hP hi hc hK ν hν hjc hred hjK), ?_⟩
  rw [torusOrder k K T hK, Nat.card_eq_fintype_card, hdet]

end Langlands.GroupScheme
