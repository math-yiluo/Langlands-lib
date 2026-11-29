import Langlands.Representation.Aubert.General.RationalSameLeviGenericIsoFromIrreducibilityProof
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.CuspidalSupport.BernsteinLeviInertiaProjection
import Langlands.Representation.CuspidalSupport.ContragredientIrreducibilityFromInputsProof
import Langlands.Representation.CuspidalSupport.InducedProgeneratorMaximalOppositeReduction
import Langlands.Representation.CuspidalSupport.RationalConjugateInertia
import Langlands.Representation.CuspidalSupport.RationalNormKernelEndDomainProof
import Langlands.Representation.Exponents.MaximalLeviBlockStatementsFromInputsProof
import Langlands.Representation.Exponents.MaximalLeviReducibilityFromJointBasisProof
import Langlands.Representation.CuspidalSupport.RationalCompactRestrictionInertiaDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalSummandEndCenterReduction
import Langlands.Representation.Exponents.SupercuspidalFiniteTypeNoetherianReduction
import Langlands.Representation.Filtration.RepresentationLength
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Comparing two inductions by their maps to irreducible Levi quotients -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme CuspidalSupport Plancherel

section Adjunction

variable {C D : Type*} [Category C] [Category D]
  {L : D ⥤ C} {R : C ⥤ D} {A : C}

private theorem isIso_of_section_of_endDomain [Preadditive C] [IsDomain (End A)]
    (s t : A ⟶ A) (ht : t ≫ s = 𝟙 A) : IsIso s := by
  have h : End.of s * End.of t = 1 := congrArg End.of ht
  exact ⟨t, congrArg End.asHom (mul_eq_one_comm.mp h), ht⟩

/-- If the counit's source has a projection to a projective `A` representing
maps into a class of objects containing `A`, induction induces a Hom bijection
from `A` to every object of that class. -/
private theorem homMap_bijective_of_inertialProjection [Preadditive C] [R.Faithful]
    [Projective A] [IsDomain (End A)] (adj : L ⊣ R) (S : C → Prop) (hA : S A)
    (p : L.obj (R.obj A) ⟶ A)
    (hp : ∀ X, S X → Function.Bijective (fun b : A ⟶ X => p ≫ b))
    (X : C) (hX : S X) : Function.Bijective (fun b : A ⟶ X => R.map b) := by
  obtain ⟨s, hs⟩ := (hp A hA).surjective (adj.counit.app A)
  change p ≫ s = adj.counit.app A at hs
  have : Epi (adj.counit.app A) := adj.counit_epi_of_R_faithful A
  obtain ⟨t, ht⟩ := Projective.factors (𝟙 A) (adj.counit.app A)
  have : IsIso s := isIso_of_section_of_endDomain s (t ≫ p) (by rw [Category.assoc, hs, ht])
  have hS : Function.Bijective (fun b : A ⟶ X => s ≫ b) :=
    ⟨fun _ _ h => (cancel_epi s).mp h, fun b => ⟨inv s ≫ b, by simp⟩⟩
  have heq (b : A ⟶ X) : R.map b =
      adj.homEquiv (R.obj A) X (p ≫ s ≫ b) := by
    rw [← Category.assoc, hs, adj.homEquiv_naturality_right, ← adj.homEquiv_symm_id,
      Equiv.apply_symm_apply, Category.id_comp]
  simpa only [Function.comp_def, ← heq] using
    (adj.homEquiv (R.obj A) X).bijective.comp ((hp X hX).comp hS)

/-- The first-adjoint mate of an inertial projection has bijective precomposition
on maps to an induced target when induction is bijective on the corresponding Hom. -/
private theorem precomp_mate_bijective (adj : L ⊣ R) {B : D} {X : C} (p : L.obj B ⟶ A)
    (hp : Function.Bijective (fun b : A ⟶ X => p ≫ b))
    (hmap : Function.Bijective (fun b : A ⟶ X => R.map b)) :
    Function.Bijective (fun b : R.obj A ⟶ R.obj X => adj.homEquiv B A p ≫ b) := by
  apply (Function.Bijective.of_comp_iff _ hmap).mp
  simpa only [Function.comp_def, adj.homEquiv_naturality_right] using
    (adj.homEquiv B X).bijective.comp hp

end Adjunction

section SimpleQuotients

variable {H : Type u} [Group H] [TopologicalSpace H]
  {A : SmoothRep.{0, u, v} ℂ H}

/-- For a finitely generated projective with domain endomorphism ring, an
endomorphism is invertible if it kills no nonzero map to a simple quotient. -/
private theorem isIso_of_precomp_nonzero_on_simpleQuotients [Projective A] [IsDomain (End A)]
    [Module.Finite (MonoidAlgebra ℂ H) A.representation.asModule] (s : A ⟶ A)
    (hs : ∀ (σ : SmoothRep.{0, u, v} ℂ H) (b : A ⟶ σ), σ.IsIrreducible →
      Function.Surjective (SmoothRep.hom b) → b ≠ 0 → s ≫ b ≠ 0) : IsIso s := by
  have hsurj : Function.Surjective (SmoothRep.hom s) := by
    by_contra hn
    let B := SmoothRep.cokernel s
    let p := SmoothRep.cokernelπ s
    have hp : Function.Surjective (SmoothRep.hom p) := SmoothRep.mkQ_surjective _ _
    have : Nontrivial B := by
      rw [← not_subsingleton_iff_nontrivial]
      intro h
      apply hn
      intro x
      have hx : SmoothRep.hom p x = 0 := h.elim _ _
      exact (Submodule.Quotient.mk_eq_zero _).1 hx
    have : Module.Finite (MonoidAlgebra ℂ H) B.representation.asModule :=
      Module.Finite.of_surjective
        (Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom p)) hp
    obtain ⟨σ, q, hσ, hq⟩ := SmoothRep.exists_irreducible_quotient_of_finite B
    have hσnt : Nontrivial σ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) σ.representation.asModule
    have hb : Function.Surjective (SmoothRep.hom (p ≫ q)) := hq.comp hp
    have hb0 : p ≫ q ≠ 0 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : σ)
      obtain ⟨y, hy⟩ := hb x
      intro h
      exact hx (hy.symm.trans (congrArg (fun f => SmoothRep.hom f y) h))
    exact hs σ (p ≫ q) hσ hb hb0 (by rw [← Category.assoc, SmoothRep.comp_cokernelπ, zero_comp])
  have : Epi s := (SmoothRep.epi_iff_surjective _).mpr hsurj
  obtain ⟨t, ht⟩ := Projective.factors (𝟙 A) s
  exact isIso_of_section_of_endDomain s t ht

end SimpleQuotients

section SelfDoubleCoset

variable {k : Type u} [Field k]
  {G P M Q : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {q : Q ⟶ G} {lQ : M ⟶ Q}

/-- A Levi normalizer in the identity double coset for a maximal parabolic
lies in the Levi, using the distinct opposite with the same Levi. -/
private theorem mem_levi_of_normalizer_self_identity
    (hG : IsConnectedReductive G) (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
    (hlevi : lQ ≫ q = l ≫ p)
    (hinf : SubgroupFunctor.range p ⊓ SubgroupFunctor.range q = SubgroupFunctor.range (l ≫ p))
    (hproper : ¬ IsIso p)
    (hmax : ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (j : R ⟶ G) (f : P ⟶ R),
      IsParabolicSubgroup j → f ≫ j = p → IsIso f ∨ IsIso j)
    (hne : SubgroupFunctor.range p ≠ SubgroupFunctor.range q)
    (g : rationalPoints G) (φ : M ≅ M)
    (hφ : φ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso g).hom)
    (hg : DoubleCoset.mk (pointImage p) (pointImage p) g =
      DoubleCoset.mk (pointImage p) (pointImage p) 1) :
    g ∈ pointImage (l ≫ p) := by
  rcases range_swap_or_mem_levi_of_normalizes hG hp hl hq hlQ hlevi hinf hproper hmax
      hne g φ hφ with ⟨hswap, _⟩ | hmem
  · obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.eq.mp hg.symm
    have hgp : g ∈ pointImage p := by
      rw [hxy, mul_one]
      exact (pointImage p).mul_mem hx hy
    obtain ⟨a, rfl⟩ := hgp
    exact (hne ((range_comp_innerIso_of_mem p a).symm.trans hswap)).elim
  · exact hmem

end SelfDoubleCoset

section InertialGrade

open Langlands.AlgebraicGeometry.PointTopology
open scoped BigOperators

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {M : GroupScheme (Spec (CommRingCat.of k))} [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

local instance rankOneGradeLeviTopology : TopologicalSpace (rationalPoints M) :=
  rationalPointTopology k M.X

/-- A finite filtration by irreducibles with a single grade in the chosen
inertia block gives a quotient isomorphic to that grade, provided a projective
object of the block maps nontrivially to the grade. -/
private theorem exists_nonzero_hom_of_single_inertial_grade
    {A ρ σ W : SmoothRep.{0, u, v} ℂ (rationalPoints M)} [Projective A]
    (hdec : IsRationalInertiaCategoryDecomposition M ρ)
    (hA : rationalInertiaBlockProperty M ρ A) (b : A ⟶ σ) (hb : b ≠ 0)
    {n : ℕ} (s : ObjectRepFiltration W.obj n) (j : Fin n) (e : s.smoothGradedObject j ≅ σ)
    (hirr : ∀ i, (s.smoothGradedObject i).IsIrreducible)
    (hother : ∀ i ≠ j, ¬ IsRationalInertiaRelated M ρ (s.smoothGradedObject i)) :
    ∃ q : W ⟶ σ, q ≠ 0 := by
  classical
  let S := SmoothRep.subrepresentation W (s.subrepresentation j.succ)
  let m : S ⟶ W := SmoothRep.subtype W (s.subrepresentation j.succ)
  let d : S ⟶ s.smoothGradedObject j := SmoothRep.ofHom (s.gradedProjection j).hom
  have : Epi d := by
    apply (SmoothRep.epi_iff_surjective d).mpr
    change Function.Surjective (s.gradedProjection j).hom
    exact s.gradedProjection_surjective j
  have : Mono m := (SmoothRep.mono_iff_injective m).mpr (SmoothRep.subtype_injective _ _)
  obtain ⟨a, ha⟩ := Projective.factors (b ≫ e.inv) d
  have ham : a ≫ m ≠ 0 := by
    intro h
    have hzero : a = 0 := (cancel_mono m).mp (by simpa only [zero_comp] using h)
    apply hb
    apply (cancel_mono e.inv).mp
    simpa only [hzero, zero_comp] using ha.symm
  obtain ⟨C, legs, hC, ⟨hc⟩⟩ := hdec.1 W
  let p := SmoothRep.cofanProjection hc true
  have hp : legs true ≫ p = 𝟙 _ := SmoothRep.inj_cofanProjection_self hc true
  have hfac : (a ≫ m) ≫ p ≫ legs true = a ≫ m :=
    SmoothRep.comp_cofanComponent hdec.2 hC hc _ true hA
  have : Nontrivial (C true) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hz
    have hzero : (a ≫ m) ≫ p = 0 :=
      ((SmoothRep.isZero_iff_subsingleton _).mpr hz).eq_of_tgt _ _
    exact ham (by rw [← hfac, ← Category.assoc, hzero, zero_comp])
  have hW : W.HasFiniteLength := by
    apply Module.length_ne_top_iff.mp
    change repLength W.representation ≠ ⊤
    rw [repLength_eq_sum_of_filtration s]
    have hg (i : Fin n) : repLength (s.gradedRepresentation i).ρ = 1 :=
      repLength_eq_one_iff.mpr (hirr i)
    simp [hg]
  have hinc : Function.Injective (SmoothRep.hom (legs true)) := by
    apply Function.LeftInverse.injective (g := SmoothRep.hom p)
    intro x
    exact congrArg (fun f => SmoothRep.hom f x) hp
  have hlen := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (legs true) hinc hW
  obtain ⟨τ, hτ, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hlen
  have hsub : SmoothRep.IsSubquotient τ (C true) := SmoothRep.IsQuotient.isSubquotient ⟨q, hq⟩
  have hτrel : IsRationalInertiaRelated M ρ τ := hC true τ hτ hsub
  obtain ⟨i, hi⟩ := s.exists_smoothGradedObject_subquotient hτ
    (SmoothRep.isSubquotient_iff_exists.mpr ⟨C true, legs true, q, hinc, hq⟩)
  obtain ⟨ei⟩ := NormalHecke.nonempty_iso_of_isSubquotient (hirr i) hτ hi
  have hij : i = j := by
    by_contra h
    exact hother i h (hτrel.trans (.of_iso ei))
  subst i
  have hq0 : q ≠ 0 := by
    have : Nontrivial τ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints M))
      τ.representation.asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : τ)
    obtain ⟨y, rfl⟩ := hq x
    exact fun h => hx (congrArg (fun f => SmoothRep.hom f y) h)
  refine ⟨p ≫ q ≫ ei.hom ≫ e.hom, fun h => hq0 ?_⟩
  have hepi : Epi p := epi_of_epi_fac hp
  exact (cancel_epi p).mp (by simpa only [comp_zero] using
    (cancel_mono (ei.hom ≫ e.hom)).mp (by simp only [Category.assoc, zero_comp]; exact h))

end InertialGrade

open Langlands.AlgebraicGeometry.PointTopology

set_option maxHeartbeats 2500000 in
/-- Compare the inductions from opposite maximal parabolics using the rank-one
irreducibility theorem and the identity grades of their Jacquet filtrations. -/
theorem inducedProgeneratorMaximalOpposite_of_maximalLeviReducibility
    (hThm : MaximalLeviSupercuspidalReducibilityStatement.{u, max u v}) :
    InducedProgeneratorMaximalOppositeStatement.{u, v} := by
  classical
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ _ _ P M N Q U p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ hlevi hinf hproper hmax
  have := hl.isConnectedReductive.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have : Smooth M.X.hom := hl.isConnectedReductive.smooth
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
  have : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
  have : IsTopologicalGroup (rationalPoints M) := rationalPoint_isTopologicalGroup k M
  intro π hπ hsc ρ₀ hρ₀ j hj
  let A := rationalNormKernelSummandInduction M ρ₀
  let iP := leviInductionFunctor.{u, max u v} p l r hp hr hl hmul
  let iQ := leviInductionFunctor.{u, max u v} q lQ rQ hq hrQ hlQ hmulQ
  change Nonempty (iP.obj A ≅ iQ.obj A)
  by_cases heq : SubgroupFunctor.range p = SubgroupFunctor.range q
  · exact ⟨leviInductionIsoOfRangeEq p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ
      heq.symm hlevi A⟩
  let ρ := rationalInertiaBaseLift M π
  let e : π.representation.Equiv ρ.representation := SmoothRep.universeLiftEquiv.{u} π
  let IsInertialNormalizer : (M ⟶ G) → Prop := fun i =>
    ∃ (g : rationalPoints G) (φ : M ≅ M),
      φ.hom ≫ i = i ≫ (G.innerIso g).hom ∧ g ∉ pointImage i ∧
        ∃ ψ : unramifiedCharacters
            (fun χ : rationalCharacters M => (rationalNormCharacters M χ).toMul),
          ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ (m : rationalPoints M) (x : ρ),
            T (ρ.representation m x) =
              (((ψ : rationalPoints M →ₜ* ℂˣ) (rationalPoints.map φ.hom m) : ℂˣ) : ℂ) •
                ρ.representation (rationalPoints.map φ.hom m) (T x)
  by_cases hnorm : IsInertialNormalizer (l ≫ p)
  · obtain ⟨g, φ, hφ, hg, ψ, T, hT⟩ := hnorm
    let S := e.toLinearEquiv.trans (T.trans e.toLinearEquiv.symm)
    refine ⟨inducedProgeneratorIso_of_inertialNormalizer hG p l r hp hl hr hmul
      q lQ rQ hq hlQ hrQ hmulQ hlevi hinf hproper hmax heq g φ
      (by simpa only [Category.assoc] using hφ) hg π hπ ρ₀ hρ₀ j hj ψ S fun m x => ?_⟩
    apply e.toLinearEquiv.injective
    have he (m : rationalPoints M) (x : π) :
        e.toLinearEquiv (π.representation m x) = ρ.representation m (e.toLinearEquiv x) :=
      e.toIntertwiningMap.isIntertwining _ _ m x
    have hS (y : π) : e.toLinearEquiv (S y) = T (e.toLinearEquiv y) :=
      e.toLinearEquiv.apply_symm_apply _
    rw [map_smul, hS, he m x, he _ (S x), hS]
    exact hT m (e.toLinearEquiv x)
  obtain ⟨hproperQ, hmaxQ⟩ := maximal_of_commonLevi hG hp hl hq hlQ hlevi hproper hmax
  have hnormQ : ¬ IsInertialNormalizer (lQ ≫ q) := by
    rwa [hlevi]
  have hno (g : rationalPoints G) (φ : M ≅ M)
      (hφ : φ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso g).hom)
      (hg : g ∉ pointImage (l ≫ p)) :
      ¬ IsRationalInertiaRelated M ρ
        (rationalInertiaBaseLift M (SmoothRep.pullback (ambientIsoPointsEquiv φ) π)) := by
    rintro ⟨ψ, ⟨E⟩⟩
    let T : ρ ≃ₗ[ℂ] ρ := (SmoothRep.equivOfIso E).toLinearEquiv
    have hφ' : (l ≫ p) ≫ (G.innerIso g).hom = φ.hom ≫ (l ≫ p) := hφ.symm
    refine hnorm ⟨g⁻¹, φ.symm, (comp_innerIso_inv_hom hφ').symm, fun h =>
      hg ((pointImage (l ≫ p)).inv_mem_iff.mp h), ψ, T, fun m x => ?_⟩
    have hm : rationalPoints.map φ.hom (rationalPoints.map φ.inv m) = m :=
      (ambientIsoPointsEquiv φ).apply_symm_apply m
    have h := (SmoothRep.equivOfIso E).toIntertwiningMap.isIntertwining _ _
      (rationalPoints.map φ.inv m) x
    change T (ρ.representation (rationalPoints.map φ.hom (rationalPoints.map φ.inv m)) x) =
      (((ψ : rationalPoints M →ₜ* ℂˣ) (rationalPoints.map φ.inv m) : ℂˣ) : ℂ) •
        ρ.representation (rationalPoints.map φ.inv m) (T x) at h
    rwa [hm] at h
  have hnoQ (g : rationalPoints G) (φ : M ≅ M)
      (hφ : φ.hom ≫ lQ ≫ q = lQ ≫ q ≫ (G.innerIso g).hom)
      (hg : g ∉ pointImage (lQ ≫ q)) :
      ¬ IsRationalInertiaRelated M ρ
        (rationalInertiaBaseLift M (SmoothRep.pullback (ambientIsoPointsEquiv φ) π)) :=
    hno g φ (by simpa only [← Category.assoc lQ q, hlevi, Category.assoc] using hφ)
      (by simpa only [hlevi] using hg)
  have hρ : ρ.IsIrreducible := (SmoothRep.isIrreducible_universeLift_iff π).mpr hπ
  have hscρ : IsSupercuspidal ρ := by
    intro R L V t a b ht ha hb hmul' htproper
    apply (jacquet_subsingleton_iff_coinvariants t a b ht ha hb hmul' ρ).mpr
    have hzero := (jacquet_subsingleton_iff_coinvariants t a b ht ha hb hmul' π).mp
      (hsc R L V t a b ht ha hb hmul' htproper)
    let equiv := Jacquet.Localization.representationEquiv (pointImage (b ≫ t)) 1 e
    have : Subsingleton (Jacquet.Localization.Coinvariants π.representation
        (pointImage (b ≫ t)) 1) := by
      simpa only [Jacquet.Localization.Coinvariants, Jacquet.Localization.relations_one,
        Jacquet.Coinvariants, Representation.Coinvariants] using hzero
    have hLift := equiv.symm.injective.subsingleton
    simpa only [Jacquet.Localization.Coinvariants, Jacquet.Localization.relations_one,
      Jacquet.Coinvariants, Jacquet.relations, Representation.Coinvariants] using hLift
  have hA : rationalInertiaBlockProperty M ρ A :=
    rationalSummandInduction_mem_block M hl.isConnectedReductive π hπ ρ₀ hρ₀ j hj
  have : Projective A := projective_rationalNormKernelSummandInduction_of_jointSpecialCompact
    BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence p l hp hl π hsc ρ₀ j hj
  have : IsDomain (End A) := rationalNormKernelEnd_isDomain k M hl.isConnectedReductive ρ₀ hρ₀
  have : Module.Finite (MonoidAlgebra ℂ (rationalPoints M)) A.representation.asModule :=
    finite_rationalNormKernelSummandInduction M ρ₀ hρ₀
  have : T2Space (rationalPoints M) := rationalPoint_t2Space k M
  have hdec : IsRationalInertiaCategoryDecomposition M ρ :=
    rationalCompactRestrictionInertiaDecomposition k M hl.isConnectedReductive ρ hρ
      (compactRestriction_of_isSupercuspidal parabolicDynamic standardCocharacter relativeRootSystem
        BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence hl.isConnectedReductive ρ hscρ)
  let rP := leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul
  let rQ' := leviJacquetFunctor.{u, max u v} q lQ rQ hq hrQ hlQ hmulQ
  let adjP : rP ⊣ iP := leviFirstAdjointnessAdjunction p l r hp hl hr hmul
  let adjQ : rQ' ⊣ iQ := leviFirstAdjointnessAdjunction q lQ rQ hq hlQ hrQ hmulQ
  have : iP.Faithful := leviInductionFunctor_faithful p l r hp hr hl hmul
  have : iQ.Faithful := leviInductionFunctor_faithful q lQ rQ hq hrQ hlQ hmulQ
  have : iP.Additive := leviInductionFunctor_additive p l r hp hr hl hmul
  have : iQ.Additive := leviInductionFunctor_additive q lQ rQ hq hrQ hlQ hmulQ
  have : rQ'.Additive := adjQ.left_adjoint_additive
  have hinfQ : SubgroupFunctor.range q ⊓ SubgroupFunctor.range p = SubgroupFunctor.range (lQ ≫ q) := by
    rw [hlevi, ← hinf]
    apply SubgroupFunctor.ext
    intro T
    simp only [SubgroupFunctor.inf_carrier, inf_comm]
  let selfP := commonLeviJacquetInertialProjection hG p l r hp hl hr hmul p l r hp hl hr hmul
    rfl (mem_levi_of_normalizer_self_identity hG hp hl hq hlQ hlevi hinf hproper hmax heq)
    π hπ hsc ρ₀ hρ₀ j hj hno
  let selfQ := commonLeviJacquetInertialProjection hG q lQ rQ hq hlQ hrQ hmulQ
    q lQ rQ hq hlQ hrQ hmulQ rfl
    (mem_levi_of_normalizer_self_identity hG hq hlQ hp hl hlevi.symm hinfQ hproperQ hmaxQ (Ne.symm heq))
    π hπ hsc ρ₀ hρ₀ j hj hnoQ
  have hmapP (X) (hX : rationalInertiaBlockProperty M ρ X) :
      Function.Bijective (fun b : A ⟶ X => iP.map b) :=
    homMap_bijective_of_inertialProjection adjP (rationalInertiaBlockProperty M ρ) hA
      selfP.1 selfP.2.property.2 X hX
  have hmapQ (X) (hX : rationalInertiaBlockProperty M ρ X) :
      Function.Bijective (fun b : A ⟶ X => iQ.map b) :=
    homMap_bijective_of_inertialProjection adjQ (rationalInertiaBlockProperty M ρ) hA
      selfQ.1 selfQ.2.property.2 X hX
  let projP := mixedJacquetInertialProjection hG q lQ rQ hq hlQ hrQ hmulQ
    p l r hp hl hr hmul hlevi.symm hinfQ hproperQ hmaxQ (Ne.symm heq)
    π hπ hsc ρ₀ hρ₀ j hj hnoQ
  let projQ := mixedJacquetInertialProjection hG p l r hp hl hr hmul
    q lQ rQ hq hlQ hrQ hmulQ hlevi hinf hproper hmax heq π hπ hsc ρ₀ hρ₀ j hj hno
  let f : iP.obj A ⟶ iQ.obj A := adjQ.homEquiv (iP.obj A) A projQ.1
  let g : iQ.obj A ⟶ iP.obj A := adjP.homEquiv (iQ.obj A) A projP.1
  have hf (X) (hX : rationalInertiaBlockProperty M ρ X) :
      Function.Injective (fun b : iQ.obj A ⟶ iQ.obj X => f ≫ b) :=
    (precomp_mate_bijective adjQ projQ.1 (projQ.2.property.2 X hX) (hmapQ X hX)).injective
  have hg (X) (hX : rationalInertiaBlockProperty M ρ X) :
      Function.Injective (fun b : iP.obj A ⟶ iP.obj X => g ≫ b) :=
    (precomp_mate_bijective adjP projP.1 (projP.2.property.2 X hX) (hmapP X hX)).injective
  have hIso (σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) (hσ : σ.IsIrreducible)
      (hrel : IsRationalInertiaRelated M ρ σ) : Nonempty (iP.obj σ ≅ iQ.obj σ) := by
    have htwist := (inertiaRelated_iff_twistIntertwiner ρ σ).mp hrel
    have hirrP : (iP.obj σ).IsIrreducible :=
      (maximalLeviBlock_irreducible_detection hThm k G hG P M N p l r hp hl hr hmul
        hproper hmax ρ hρ hscρ hnorm).1 σ htwist
    have hirrQ : (iQ.obj σ).IsIrreducible :=
      (maximalLeviBlock_irreducible_detection hThm k G hG Q M U q lQ rQ hq hlQ hrQ hmulQ
        hproperQ hmaxQ ρ hρ hscρ hnormQ).1 σ htwist
    have hscσ : IsSupercuspidal σ := by
      obtain ⟨χ, ⟨eχ⟩⟩ := hrel
      exact isSupercuspidal_of_iso eχ (properJacquet_subsingleton_unramifiedTwist χ ρ hscρ)
    obtain ⟨m, s, j₀, ⟨e₀⟩, hother⟩ := exists_commonLeviJacquetFiltration.{u, v} hG
      p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ hlevi
      (mem_levi_of_normalizer_identity_doubleCoset hG hp hl hq hlQ hlevi hinf hproper hmax heq) σ hscσ
    have hirr (i : Fin m) : (s.smoothGradedObject i).IsIrreducible := by
      by_cases hi : i = j₀
      · subst i
        exact SmoothRep.isIrreducible_of_iso e₀.symm hσ
      · obtain ⟨_, φ, _, _, ⟨ei⟩⟩ := hother i hi
        exact SmoothRep.isIrreducible_of_iso ei.symm
          ((isIrreducible_comp_continuousMulEquiv_iff σ.representation (ambientIsoPointsEquiv φ)).mpr hσ)
    have hdisjoint (i : Fin m) (hi : i ≠ j₀) :
        ¬ IsRationalInertiaRelated M ρ (s.smoothGradedObject i) := by
      intro h
      obtain ⟨w, φ, hφ, hw, ⟨ei⟩⟩ := hother i hi
      have hpull : IsRationalInertiaRelated M (rationalIsoPullback φ ρ) (rationalIsoPullback φ σ) :=
        hrel.rationalIsoPullback φ
      let elift : rationalIsoPullback φ ρ ≅
          rationalInertiaBaseLift M (SmoothRep.pullback (ambientIsoPointsEquiv φ) π) :=
        SmoothRep.mkIso (equivOfRepresentationEq rfl)
      exact hno w φ hφ hw ((h.trans (.of_iso ei)).trans (hpull.symm.trans (.of_iso elift)))
    obtain ⟨b, hb⟩ := exists_nonzero_rationalNormKernelSummandInduction M π ρ₀ j hρ₀ hj σ hrel
    obtain ⟨f₀, hf₀⟩ := exists_nonzero_hom_of_single_inertial_grade hdec hA b hb s j₀ e₀ hirr hdisjoint
    let F : iP.obj σ ⟶ iQ.obj σ := adjQ.homEquiv _ _ f₀
    exact SmoothRep.nonempty_iso_of_isIrreducible_of_ne_zero hirrP hirrQ F
      (fun h => hf₀ ((adjQ.homEquiv _ _).injective (h.trans (adjQ.homAddEquiv_zero _ _).symm)))
  obtain ⟨s, hs⟩ := (hmapP A hA).surjective (f ≫ g)
  have hsIso : IsIso s := by
    apply isIso_of_precomp_nonzero_on_simpleQuotients s
    intro σ b hσ hsurj hb hzero
    have hsub : SmoothRep.IsSubquotient σ A := SmoothRep.IsQuotient.isSubquotient ⟨b, hsurj⟩
    have hblock := rationalInertiaBlockProperty_of_isSubquotient hA hsub
    obtain ⟨E⟩ := hIso σ hσ (hA σ hσ hsub)
    have hcomp : (f ≫ g) ≫ iP.map b = 0 := by rw [← hs, ← iP.map_comp, hzero, Functor.map_zero]
    have htransport : f ≫ ((g ≫ iP.map b) ≫ E.hom) = f ≫ 0 := by
      simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using
        congrArg (fun z => z ≫ E.hom) hcomp
    have hgzero : g ≫ iP.map b = 0 := by
      apply (cancel_mono E.hom).mp
      simpa only [Limits.zero_comp] using hf σ hblock htransport
    have hmapzero : iP.map b = 0 :=
      hg σ hblock (show g ≫ iP.map b = g ≫ 0 by rw [hgzero, Limits.comp_zero])
    apply hb
    apply (hmapP σ hblock).injective
    change iP.map b = iP.map 0
    simpa only [Functor.map_zero] using hmapzero
  obtain ⟨t, ht⟩ := (hmapQ A hA).surjective (g ≫ f)
  have htIso : IsIso t := by
    apply isIso_of_precomp_nonzero_on_simpleQuotients t
    intro σ b hσ hsurj hb hzero
    have hsub : SmoothRep.IsSubquotient σ A := SmoothRep.IsQuotient.isSubquotient ⟨b, hsurj⟩
    have hblock := rationalInertiaBlockProperty_of_isSubquotient hA hsub
    obtain ⟨E⟩ := hIso σ hσ (hA σ hσ hsub)
    have hcomp : (g ≫ f) ≫ iQ.map b = 0 := by rw [← ht, ← iQ.map_comp, hzero, Functor.map_zero]
    have htransport : g ≫ ((f ≫ iQ.map b) ≫ E.inv) = g ≫ 0 := by
      simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using
        congrArg (fun z => z ≫ E.inv) hcomp
    have hfzero : f ≫ iQ.map b = 0 := by
      apply (cancel_mono E.inv).mp
      simpa only [Limits.zero_comp] using hg σ hblock htransport
    have hmapzero : iQ.map b = 0 :=
      hf σ hblock (show f ≫ iQ.map b = f ≫ 0 by rw [hfzero, Limits.comp_zero])
    apply hb
    apply (hmapQ σ hblock).injective
    change iQ.map b = iQ.map 0
    simpa only [Functor.map_zero] using hmapzero
  have hfg : IsIso (f ≫ g) := hs ▸ inferInstanceAs (IsIso (iP.map s))
  have hgf : IsIso (g ≫ f) := ht ▸ inferInstanceAs (IsIso (iQ.map t))
  have : IsSplitMono f := IsSplitMono.mk'
    ⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : Epi f := epi_of_epi_fac (show g ≫ f = g ≫ f from rfl)
  have := isIso_of_epi_of_isSplitMono f
  exact ⟨asIso f⟩

end Langlands.Aubert.General.RepresentedParabolic
