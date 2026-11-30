import Langlands.Representation.Exponents.LeviSupercuspidalInductionDetection
import Langlands.Representation.Exponents.LeviSupercuspidalInductionSupport
import Langlands.Representation.Exponents.LeviJacquetInductionSupercuspidalFiltrationProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationStatement
import Langlands.Representation.Exponents.LeviJacquetFiniteTypeProof
import Langlands.Representation.Exponents.UnramifiedTwistRadicals
import Langlands.Representation.Aubert.General.JacquetGeneratedVanishing
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Langlands.Representation.Classification.HeadDetectingCount
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Exponents.LeviJacquetNonSupercuspidalReduction
import Langlands.Representation.Geometric.RepresentedGeometricLemmaProof
import Langlands.Representation.Exponents.LeviFrobeniusReciprocityProof
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.Filtration.LengthCriterionProof

/-! # Induction sends the supercuspidal inertia block of a Levi into its Bernstein block

Supporting conditional lemmas for Renard VII.1.3, Corollary (iii): every object of `M(F)`
all of whose irreducible subquotients are unramified twists of a supercuspidal `ρ` induces
to a representation of `G(F)` all of whose irreducible subquotients are subquotients of
the induction of such a twist.
-/

noncomputable section

universe u v uG uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A nonzero finitely generated smooth representation has an irreducible quotient. -/
theorem exists_irreducible_quotient_of_moduleFinite (A : SmoothRep.{0, uG, uV} ℂ G)
    [Nontrivial A] [Module.Finite (MonoidAlgebra ℂ G) A.representation.asModule] :
    ∃ (C : SmoothRep.{0, uG, uV} ℂ G) (q : A ⟶ C),
      C.IsIrreducible ∧ Function.Surjective (hom q) := by
  classical
  have hco : IsCoatomic (Subrepresentation A.representation) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := A.representation)).isCoatomic_iff.mpr inferInstance
  rcases hco.eq_top_or_exists_le_coatom ⊥ with h | ⟨T, hT, _⟩
  · exfalso
    obtain ⟨v, hv⟩ := exists_ne (0 : A)
    apply hv
    have hmem : v ∈ (⊥ : Subrepresentation A.representation) := by
      rw [h]
      exact Submodule.mem_top
    exact hmem
  · exact ⟨quotient A T, mkQ A T,
      RenardIrreducibleExistence.quotient_isIrreducible_of_isCoatom A T hT, mkQ_surjective A T⟩

/-- A nonzero intertwiner out of a finitely generated smooth representation has an
irreducible quotient of its source that is a subquotient of its target. -/
theorem exists_irreducible_quotient_subquotient_of_nonzero_of_moduleFinite
    {A B : SmoothRep.{0, uG, uV} ℂ G}
    [Module.Finite (MonoidAlgebra ℂ G) A.representation.asModule]
    (f : A ⟶ B) (hf : hom f ≠ 0) :
    ∃ C : SmoothRep.{0, uG, uV} ℂ G,
      C.IsIrreducible ∧ IsQuotient C A ∧ IsSubquotient C B := by
  let I := image f
  let q : A.representation.IntertwiningMap I.representation :=
    { toLinearMap := (hom f).toLinearMap.rangeRestrict
      isIntertwining' := fun g => by
        ext v
        exact Subtype.ext
          (Representation.IntertwiningMap.isIntertwining _ _ (hom f) g v) }
  have hq : Function.Surjective q := by
    rintro ⟨_, v, hv⟩
    exact ⟨v, Subtype.ext hv⟩
  let qg := Representation.IntertwiningMap.equivLinearMapAsModule _ _ q
  have : Module.Finite (MonoidAlgebra ℂ G) I.representation.asModule :=
    Module.Finite.of_surjective qg hq
  have : Nontrivial I := by
    by_contra h
    have : Subsingleton I := not_nontrivial_iff_subsingleton.mp h
    apply hf
    ext v
    exact congrArg Subtype.val (Subsingleton.elim (q v) 0)
  obtain ⟨C, r, hC, hr⟩ := exists_irreducible_quotient_of_moduleFinite I
  refine ⟨C, hC, ⟨ofHom q ≫ r, hr.comp hq⟩, ?_⟩
  exact smoothSubquotientTransitivity ℂ G _ _ _
    (IsQuotient.isSubquotient ⟨r, hr⟩)
    (subrepresentation_isSubrepresentation (hom f).range).isSubquotient

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]

/-- A smooth representation of `G(F)` all of whose irreducible subquotients are
supercuspidal is supercuspidal, given Renard VI.5.2. If a proper normalized Jacquet module
were nonzero, the cyclic subrepresentation of some vector would have a nonzero, finitely
generated Jacquet module, hence an irreducible quotient `π`; Frobenius reciprocity gives a
nonzero map to `i_P π`, whose image has an irreducible quotient that is a supercuspidal
subquotient of `i_P π`. -/
theorem isSupercuspidal_of_forall_irreducible_isSubquotient
    (h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v})
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (X : SmoothRep.{0, u, max u v} ℂ (rationalPoints G)),
      (∀ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), σ.IsIrreducible →
        SmoothRep.IsSubquotient σ X → IsSupercuspidal σ) →
      IsSupercuspidal X := by
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ X hX P M U p l r hp hl hr hmul hproper
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  classical
  -- the cyclic subrepresentation generated by each vector
  let N : X → Submodule (MonoidAlgebra ℂ (rationalPoints G)) X.representation.asModule :=
    fun x => Submodule.span (MonoidAlgebra ℂ (rationalPoints G))
      {X.representation.asModuleEquiv.symm x}
  let S : X → Subrepresentation X.representation := fun x => Subrepresentation.ofSubmodule' (N x)
  let B : X → SmoothRep.{0, u, max u v} ℂ (rationalPoints G) :=
    fun x => SmoothRep.subrepresentation X (S x)
  have hxS : ∀ x : X, x ∈ S x := fun x => by
    change X.representation.asModuleEquiv.symm x ∈ N x
    exact Submodule.subset_span (Set.mem_singleton _)
  have hfin : ∀ x : X, Module.Finite (MonoidAlgebra ℂ (rationalPoints G))
      (B x).representation.asModule := by
    intro x
    let j : (B x).representation.asModule →ₗ[MonoidAlgebra ℂ (rationalPoints G)] N x :=
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (SmoothRep.hom (SmoothRep.subtype X (S x)))).codRestrict (N x) (fun w => w.property)
    have hj : Function.Bijective j :=
      ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h),
        fun w => ⟨⟨w.val, w.property⟩, rfl⟩⟩
    have : Module.Finite (MonoidAlgebra ℂ (rationalPoints G)) (N x) :=
      Module.Finite.span_of_finite _ (Set.finite_singleton _)
    exact Module.Finite.equiv (LinearEquiv.ofBijective j hj).symm
  change Subsingleton (Jacquet.Localization.Coinvariants X.representation
    (pointImage (r ≫ p)) 1)
  refine Jacquet.Localization.subsingleton_coinvariants_of_iSup_range_eq_top
    X.representation (fun x => (B x).representation) (pointImage (r ≫ p)) 1
    (fun x => SmoothRep.hom (SmoothRep.subtype X (S x))) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    exact Submodule.mem_iSup_of_mem x ⟨⟨x, hxS x⟩, rfl⟩
  · intro x
    by_contra hnt
    have : Nontrivial ((leviJacquetFunctor p l r hp hr hl hmul).obj (B x)) :=
      not_subsingleton_iff_nontrivial.mp hnt
    have := hfin x
    have : Module.Finite (MonoidAlgebra ℂ (rationalPoints M))
        ((leviJacquetFunctor p l r hp hr hl hmul).obj (B x)).representation.asModule :=
      leviJacquetFiniteType.{u, max u v} k G hG P M U p l r hp hl hr hmul (B x) (hfin x)
    obtain ⟨π, q, hπ, hq⟩ := SmoothRep.exists_irreducible_quotient_of_moduleFinite
      ((leviJacquetFunctor p l r hp hr hl hmul).obj (B x))
    obtain ⟨E, -⟩ := leviFrobeniusReciprocity.{u, max u v, max u v} k G hG P M U p l r hp hl hr
      hmul (B x) π
    have hπnt : Nontrivial π := by
      have : π.representation.IsIrreducible := hπ
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints M)) π.representation.asModule
    have hF : SmoothRep.hom (SmoothRep.ofHom (E.symm (SmoothRep.hom q)) :
        B x ⟶ (leviInductionFunctor p l r hp hr hl hmul).obj π) ≠ 0 := by
      intro h0
      rw [SmoothRep.hom_ofHom] at h0
      have hq0 : SmoothRep.hom q = 0 := by
        rw [← E.apply_symm_apply (SmoothRep.hom q), h0, map_zero]
      obtain ⟨y, hy⟩ := exists_ne (0 : π)
      obtain ⟨z, rfl⟩ := hq y
      exact hy (by rw [hq0]; rfl)
    obtain ⟨τ, hτ, hτq, hτi⟩ :=
      SmoothRep.exists_irreducible_quotient_subquotient_of_nonzero_of_moduleFinite _ hF
    have hτX : SmoothRep.IsSubquotient τ X :=
      smoothSubquotientTransitivity ℂ (rationalPoints G) _ _ _ hτq.isSubquotient
        (SmoothRep.subrepresentation_isSubrepresentation (S x)).isSubquotient
    exact h52 k G hG P M U p l r hp hl hr hmul hproper π τ hτ hτi (hX τ hτ hτX)

section Twist

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

local instance blockTwistPointTopology : TopologicalSpace (rationalPoints H) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints H)] [NonarchimedeanGroup (rationalPoints H)]

/-- A representation `σ` carried by a linear isomorphism `T : ρ ≃ σ` that intertwines the
twist of `ρ` by an unramified character `ψ` with `σ` has all proper normalized Jacquet
modules zero when `ρ` does. -/
theorem properJacquet_subsingleton_of_unramifiedTwist_linearEquiv
    (ρ σ : SmoothRep.{0, u, v} ℂ (rationalPoints H))
    (hρ : ∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
      (p' : P' ⟶ H) (l' : M' ⟶ P') (r' : U' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj ρ))
    (ψ : Plancherel.unramifiedCharacters
      (fun c : rationalCharacters H => (Plancherel.rationalNormCharacters H c).toMul))
    (T : ρ ≃ₗ[ℂ] σ)
    (hT : ∀ (m : rationalPoints H) (x : ρ),
      (((ψ : rationalPoints H →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
        σ.representation m (T x)) :
    ∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
      (p' : P' ⟶ H) (l' : M' ⟶ P') (r' : U' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj σ) := by
  intro P' M' U' p' l' r' hp' hl' hr' hmul' hproper
  have h := properJacquet_subsingleton_unramifiedTwist ψ ρ hρ P' M' U' p' l' r' hp' hl' hr'
    hmul' hproper
  let E : (ρ.twist (ψ : rationalPoints H →ₜ* ℂˣ).toMonoidHom
      (Plancherel.unramifiedCharacter_isOpen_ker _ ψ)).representation.Equiv σ.representation :=
    Representation.Equiv.mk T (fun m => LinearMap.ext fun x => by
      change T ((((ψ : rationalPoints H →ₜ* ℂˣ) m : ℂˣ) : ℂ) • ρ.representation m x) = _
      rw [map_smul]
      exact hT m x)
  let e := (jacquetFunctor p' l' r' hp' hr' hl' hmul').mapIso (SmoothRep.mkIso E)
  exact (SmoothRep.equivOfIso e).toLinearEquiv.toEquiv.symm.subsingleton

end Twist

section Block

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]

/-- Induction maps the block of `M(F)` into the block of `G(F)`, in subquotient form; this is
the first conjunct of part (iii) of `MaximalLeviBlockStatements`, which Renard VII.1.3,
Corollary (iii), uses without separate proof. Let `ρ` be a
supercuspidal representation of the Levi `M(F)` and `X` a smooth representation of `M(F)`
all of whose irreducible subquotients are unramified twists of `ρ`. Then every irreducible
subquotient of `i_P^G X` is a subquotient of `i_P^G σ` for some unramified twist `σ` of
`ρ`. Conditional on Renard VI.5.2 (`h52`) and VI.5.4 (`hassoc`); VI.5.3 (ii) is derived
from VI.5.2 and the proved geometric lemma. -/
theorem leviInduction_subquotient_isSubquotient_twist
    (h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v})
    (hassoc : LeviSupercuspidalInductionAssociationStatement.{u, max u v})
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M U : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r)),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ ρ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
        (∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
          (p' : P' ⟶ M) (l' : M' ⟶ P') (r' : U' ⟶ P')
          (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
          (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
          (hmul' : IsIso (subgroupMultiplication l' r')),
          ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj ρ)) →
        ∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
          (∀ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
            σ.IsIrreducible → SmoothRep.IsSubquotient σ X →
              ∃ ψ : Plancherel.unramifiedCharacters
                  (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
                ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
                  (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
                    σ.representation m (T x)) →
          ∀ τ : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), τ.IsIrreducible →
            SmoothRep.IsSubquotient τ ((leviInductionFunctor p l r hp hr hl hmul).obj X) →
              ∃ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
                (∃ ψ : Plancherel.unramifiedCharacters
                    (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
                  ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
                    (((ψ : rationalPoints M →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) =
                      σ.representation m (T x)) ∧
                SmoothRep.IsSubquotient τ ((leviInductionFunctor p l r hp hr hl hmul).obj σ) := by
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M U p l r hp hl hr hmul
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro ρ hρsc X hX τ hτ hsub
  have hns : LeviJacquetInductionNoSupercuspidalStatement.{u, max u v} :=
    leviJacquetInductionNoSupercuspidal_of_geometricLemma representedGeometricLemma h52
  -- `X` is supercuspidal, since its irreducible subquotients are twists of `ρ`
  have hXsc : IsSupercuspidal X :=
    isSupercuspidal_of_forall_irreducible_isSubquotient h52 M hl.isConnectedReductive X
      (fun σ hσ hσX => by
        obtain ⟨ψ, T, hT⟩ := hX σ hσ hσX
        exact properJacquet_subsingleton_of_unramifiedTwist_linearEquiv ρ σ hρsc ψ T hT)
  -- detection along a parabolic with Levi conjugate to `M`
  obtain ⟨Q', L', U', q', l', r', hq', hl', hr', hmul', hconj, -, σ, hσ, hσsc, hσq, hσP⟩ :=
    exists_conjugateLevi_supercuspidal_jacquetQuotient hns hG p l r hp hl hr hmul X hXsc τ hτ
      hsub
  have := hl'.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints L') := leviPointTopology l' hl'
  have := leviPoints_locallyCompactSpace q' l' hq' hl'
  have := leviPoints_nonarchimedeanGroup q' l' hq' hl'
  -- `τ ↪ i_{Q'} σ` by Frobenius reciprocity
  have hτI' : SmoothRep.IsSubquotient τ ((leviInductionFunctor q' l' r' hq' hr' hl' hmul').obj σ) := by
    obtain ⟨t, ht⟩ := hσq
    obtain ⟨E, -⟩ := leviFrobeniusReciprocity.{u, max u v, max u v} k G hG Q' L' U' q' l' r' hq'
      hl' hr' hmul' τ σ
    have hσnt : Nontrivial σ := by
      have : σ.representation.IsIrreducible := hσ
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints L')) σ.representation.asModule
    have hF : E.symm (SmoothRep.hom t) ≠ 0 := by
      intro h0
      have hq0 : SmoothRep.hom t = 0 := by
        rw [← E.apply_symm_apply (SmoothRep.hom t), h0, map_zero]
      obtain ⟨y, hy⟩ := exists_ne (0 : σ)
      obtain ⟨z, rfl⟩ := ht y
      exact hy (by rw [hq0]; rfl)
    have : τ.representation.IsIrreducible := hτ
    exact SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom (E.symm (SmoothRep.hom t)),
      (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right hF⟩
  -- the filtration of `r_{Q'} i_P X` by conjugates of `X` (VI.5.3 (iii))
  obtain ⟨⟨m, c, z, φ', e, -, hφ', he, s, hgr⟩, -⟩ :=
    leviJacquetInductionSupercuspidalFiltration.{u, max u v} k G hG P M U Q' L' U' p l r hp hl hr
      hmul q' l' r' hq' hl' hr' hmul' hconj X hXsc
  obtain ⟨j, hj⟩ := ObjectRepFiltration.exists_smoothGradedObject_subquotient
    (A := (leviJacquetFunctor q' l' r' hq' hr' hl' hmul').obj
      ((leviInductionFunctor p l r hp hr hl hmul).obj X)) s hσ hσP
  obtain ⟨Ej⟩ := hgr j
  have hσpull : SmoothRep.IsSubquotient σ (SmoothRep.pullback (e j) X) :=
    SmoothRep.IsSubquotient.of_iso_right hj (SmoothRep.mkIso Ej)
  -- the corresponding subquotient `σ₀` of `X`
  let σ₀ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M) := SmoothRep.pullback (e j).symm σ
  have hiso : SmoothRep.pullback (e j) σ₀ ≅ σ :=
    SmoothRep.mkIso (equivOfRepresentationEq (by
      ext x v
      change σ.representation ((e j).symm (e j x)) v = σ.representation x v
      rw [(e j).symm_apply_apply]))
  have hσ₀X : SmoothRep.IsSubquotient σ₀ X :=
    (SmoothRep.isSubquotient_pullback_iff (e j)).mp
      (SmoothRep.IsSubquotient.of_iso_left hiso.symm hσpull)
  have hσ₀ : σ₀.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff σ.representation (e j).symm).mpr hσ
  obtain ⟨ψ, T, hT⟩ := hX σ₀ hσ₀ hσ₀X
  have hσ₀sc := properJacquet_subsingleton_of_unramifiedTwist_linearEquiv ρ σ₀ hρsc ψ T hT
  -- association of `(Q', σ)` with `(P, σ₀)` and VI.5.4
  have hmap : ∀ y : rationalPoints L', (e j).symm (rationalPoints.map (φ' j).hom y) = y := by
    intro y
    rw [← he j y, (e j).symm_apply_apply]
  obtain ⟨⟨n, hn⟩, htfae⟩ := hassoc k G hG Q' L' U' P M U q' l' r' hq' hl' hr' hmul' p l r hp
    hl hr hmul σ σ₀ hσ hσsc hσ₀ hσ₀sc
  obtain ⟨⟨n₀, hn₀⟩, -⟩ := hassoc k G hG P M U P M U p l r hp hl hr hmul p l r hp hl hr hmul
    σ₀ σ₀ hσ₀ hσ₀sc hσ₀ hσ₀sc
  have h13 := htfae.out 1 3
  have hJH := h13.mp (by
    exact ⟨z j, φ' j, hφ' j, LinearEquiv.refl ℂ σ, fun y x => by
      change σ.representation y x =
        σ.representation ((e j).symm (rationalPoints.map (φ' j).hom y)) x
      rw [hmap]⟩)
  exact ⟨σ₀, ⟨ψ, T, hT⟩,
    Classification.HeadDetectingCount.isSubquotient_of_haveSameJordanHolderFactors
      (LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength hn)
      (LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength hn₀) hJH hτ hτI'⟩

end Block

end Langlands.Aubert.General.RepresentedParabolic
