import Langlands.Covering.KazhdanPatterson.KPCuspidalSupportStatement
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements
import Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderStatement
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Exponents.LeviAssociationElementary
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Aubert.QuasicuspidalEigenvalue
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Langlands.Representation.CompactCoefficient.IsotypicTransport
import Langlands.Representation.Filtration.JordanHolderTransportProof
import Langlands.Representation.Induction.Equivalences

/-! # Reduction of the cuspidal support theorem for covers of `GL_r` to the theory inside
covered standard Levis -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement refinedParabolic)
open NormalizedTwoCocycle.Extension (projection inl)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

namespace CuspidalSupportReduction

section Transport

universe uG uH uV

variable {G : Type uG} {H : Type uH} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] (e : H ≃ₜ* G)

/-- An intertwiner between pullbacks along a continuous group isomorphism is an intertwiner
between the original representations, with the same linear map. -/
def unpullbackHom {A B : SmoothRep.{0, uG, uV} ℂ G}
    (f : (SmoothRep.pullbackFunctor e).obj A ⟶ (SmoothRep.pullbackFunctor e).obj B) :
    A ⟶ B :=
  SmoothRep.ofHom (SmoothRep.mapOfPullback e (SmoothRep.hom f))

theorem unpullbackHom_apply {A B : SmoothRep.{0, uG, uV} ℂ G}
    (f : (SmoothRep.pullbackFunctor e).obj A ⟶ (SmoothRep.pullbackFunctor e).obj B) (x : A) :
    SmoothRep.hom (unpullbackHom e f) x = SmoothRep.hom f x :=
  rfl

theorem isIrreducible_pullback_iff (A : SmoothRep.{0, uG, uV} ℂ G) :
    ((SmoothRep.pullbackFunctor e).obj A).IsIrreducible ↔ A.IsIrreducible :=
  isIrreducible_comp_continuousMulEquiv_iff A.representation e

theorem isSubrepresentation_pullback {A B : SmoothRep.{0, uG, uV} ℂ G}
    (h : SmoothRep.IsSubrepresentation A B) :
    SmoothRep.IsSubrepresentation ((SmoothRep.pullbackFunctor e).obj A)
      ((SmoothRep.pullbackFunctor e).obj B) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(SmoothRep.pullbackFunctor e).map f, hf⟩

theorem isSubrepresentation_of_pullback {A B : SmoothRep.{0, uG, uV} ℂ G}
    (h : SmoothRep.IsSubrepresentation ((SmoothRep.pullbackFunctor e).obj A)
      ((SmoothRep.pullbackFunctor e).obj B)) :
    SmoothRep.IsSubrepresentation A B := by
  obtain ⟨f, hf⟩ := h
  exact ⟨unpullbackHom e f, hf⟩

theorem isSubquotient_pullback {A B : SmoothRep.{0, uG, uV} ℂ G}
    (h : SmoothRep.IsSubquotient A B) :
    SmoothRep.IsSubquotient ((SmoothRep.pullbackFunctor e).obj A)
      ((SmoothRep.pullbackFunctor e).obj B) := by
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  exact SmoothRep.isSubquotient_iff_exists.mpr
    ⟨(SmoothRep.pullbackFunctor e).obj C, (SmoothRep.pullbackFunctor e).map i,
      (SmoothRep.pullbackFunctor e).map q, hi, hq⟩

theorem isSubrepresentation_of_iso_right {A B B' : SmoothRep.{0, uG, uV} ℂ G}
    (h : SmoothRep.IsSubrepresentation A B) (i : B ≅ B') :
    SmoothRep.IsSubrepresentation A B' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ≫ i.hom, ?_⟩
  rw [SmoothRep.hom_comp]
  exact (SmoothRep.hom_hom_injective i).comp hf

theorem haveSameJordanHolderFactors_of_pullback {A B : SmoothRep.{0, uG, uV} ℂ G}
    (h : HaveSameJordanHolderFactors
      (SmoothRep.toRep.obj ((SmoothRep.pullbackFunctor e).obj A))
      (SmoothRep.toRep.obj ((SmoothRep.pullbackFunctor e).obj B))) :
    HaveSameJordanHolderFactors (SmoothRep.toRep.obj A) (SmoothRep.toRep.obj B) :=
  Classification.TwoFactorCommutativity.haveSameJordanHolderFactors_of_comp e.toMulEquiv h

theorem haveSameJordanHolderFactors_of_iso {A A' B B' : SmoothRep.{0, uG, uV} ℂ G}
    (h : HaveSameJordanHolderFactors (SmoothRep.toRep.obj A) (SmoothRep.toRep.obj B))
    (i : A ≅ A') (j : B ≅ B') :
    HaveSameJordanHolderFactors (SmoothRep.toRep.obj A') (SmoothRep.toRep.obj B') :=
  haveSameJordanHolderFactors_transport h (SmoothRep.equivOfIso i) (SmoothRep.equivOfIso j)

theorem exists_nonzero_hom_of_pullback_iso {A B : SmoothRep.{0, uG, uV} ℂ G}
    {A' B' : SmoothRep.{0, uH, uV} ℂ H}
    (i : (SmoothRep.pullbackFunctor e).obj A ≅ A') (j : (SmoothRep.pullbackFunctor e).obj B ≅ B')
    (h : ∃ (f : A' ⟶ B') (x : A'), SmoothRep.hom f x ≠ 0) :
    ∃ (f : A ⟶ B) (x : A), SmoothRep.hom f x ≠ 0 := by
  obtain ⟨f, x, hx⟩ := h
  refine ⟨unpullbackHom e (i.hom ≫ f ≫ j.inv), SmoothRep.hom i.inv x, fun h0 => hx ?_⟩
  have hx' : SmoothRep.hom i.hom (SmoothRep.hom i.inv x) = x := by
    have h := congrArg (fun φ => SmoothRep.hom φ x) i.inv_hom_id
    simpa only [SmoothRep.hom_comp, SmoothRep.hom_id, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.id_apply] using h
  have h1 : SmoothRep.hom j.inv (SmoothRep.hom f (SmoothRep.hom i.hom (SmoothRep.hom i.inv x))) =
      0 := h0
  rw [hx'] at h1
  apply SmoothRep.hom_hom_injective j.symm
  rw [Iso.symm_hom, map_zero]
  exact h1

theorem nontrivial_of_pullback_iso {A : SmoothRep.{0, uG, uV} ℂ G}
    {A' B' : SmoothRep.{0, uH, uV} ℂ H} (i : (SmoothRep.pullbackFunctor e).obj A ≅ A')
    (f : A' ⟶ B') (x : A') (hx : SmoothRep.hom f x ≠ 0) : Nontrivial A := by
  refine ⟨⟨SmoothRep.hom i.inv x, 0, fun h0 => hx ?_⟩⟩
  have hx0 : x = 0 := SmoothRep.hom_hom_injective i.symm (h0.trans (map_zero _).symm)
  rw [hx0, map_zero]

theorem isSubrepresentation_of_pullback_iso {A X : SmoothRep.{0, uG, uV} ℂ G}
    {X' : SmoothRep.{0, uH, uV} ℂ H}
    (h : SmoothRep.IsSubrepresentation ((SmoothRep.pullbackFunctor e).obj A) X')
    (i : (SmoothRep.pullbackFunctor e).obj X ≅ X') : SmoothRep.IsSubrepresentation A X :=
  isSubrepresentation_of_pullback e (isSubrepresentation_of_iso_right h i.symm)

theorem isSubrepresentation_pullback_iso {A X : SmoothRep.{0, uG, uV} ℂ G}
    {X' : SmoothRep.{0, uH, uV} ℂ H} (h : SmoothRep.IsSubrepresentation A X)
    (i : (SmoothRep.pullbackFunctor e).obj X ≅ X') :
    SmoothRep.IsSubrepresentation ((SmoothRep.pullbackFunctor e).obj A) X' :=
  isSubrepresentation_of_iso_right (isSubrepresentation_pullback e h) i

theorem isSubquotient_pullback_iso {A X : SmoothRep.{0, uG, uV} ℂ G}
    {X' : SmoothRep.{0, uH, uV} ℂ H} (h : SmoothRep.IsSubquotient A X)
    (i : (SmoothRep.pullbackFunctor e).obj X ≅ X') :
    SmoothRep.IsSubquotient ((SmoothRep.pullbackFunctor e).obj A) X' :=
  (isSubquotient_pullback e h).of_iso_right i

theorem haveSameJordanHolderFactors_of_pullback_iso {A B : SmoothRep.{0, uG, uV} ℂ G}
    {A' B' : SmoothRep.{0, uH, uV} ℂ H}
    (h : HaveSameJordanHolderFactors (SmoothRep.toRep.obj A') (SmoothRep.toRep.obj B'))
    (i : (SmoothRep.pullbackFunctor e).obj A ≅ A') (j : (SmoothRep.pullbackFunctor e).obj B ≅ B') :
    HaveSameJordanHolderFactors (SmoothRep.toRep.obj A) (SmoothRep.toRep.obj B) :=
  haveSameJordanHolderFactors_of_pullback e (haveSameJordanHolderFactors_of_iso h i.symm j.symm)

end Transport

section Comparison

universe uG uV

open ClosedSemidirect (Triple trivialRadicalCharacter)

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A subgroup containing every element, identified with the whole group. -/
def univSubgroupEquiv (L : Subgroup G) (hL : ∀ x, x ∈ L) : L ≃ₜ* G where
  toFun x := x
  invFun x := ⟨x, hL x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The Levi projection of a closed Levi decomposition is the projection of the associated
semidirect decomposition. -/
theorem triple_projection_eq (T : Triple G) (p : T.P) :
    T.isSemidirectDecomposition.projection p = T.projection p := by
  obtain ⟨⟨u, m⟩, rfl⟩ := T.combine_bijective.surjective p
  rw [T.isSemidirectDecomposition.projection_eq_iff]
  simp only [ClosedSemidirect.Triple.projection_combine, ClosedSemidirect.Triple.combine_val]
  have h := Subgroup.le_normalizer_iff.mp T.normalizes ((m : G)⁻¹) (T.M.inv_mem m.2) (u : G) u.2
  simpa only [inv_inv, mul_assoc] using h

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- With a unimodular radical, the inducing representation of the closed-semidirect normalized
induction (trivial radical character) is that of the general normalized induction. -/
theorem covariance_eq_inducingRepresentation (T : Triple G)
    (hδ : Aubert.General.IsUnimodularModulus T.U T.closed_U)
    (A : SmoothRep.{0, uG, uV} ℂ T.M) (p : T.P) :
    (trivialRadicalCharacter T).covariance T.halfModulus A.representation p =
      Aubert.General.inducingRepresentation T.isSemidirectDecomposition T.closed_U A p := by
  apply LinearMap.ext
  intro v
  rw [ClosedSemidirect.Character.covariance_apply]
  change _ = ((HaarModulus.closedHalfCharacter T.U T.closed_U T.P
      T.isSemidirectDecomposition.le_normalizer p : ℂˣ) : ℂ) •
    A.representation (T.isSemidirectDecomposition.projection p) v
  rw [Aubert.General.closedHalfCharacter_eq_comp_projection T.isSemidirectDecomposition _ hδ,
    MonoidHom.comp_apply,
    triple_projection_eq]
  have hinf : (trivialRadicalCharacter T).inflation p = 1 := rfl
  rw [hinf, Units.val_one, one_mul]
  rfl

/-- With a unimodular radical, closed-semidirect normalized induction with the trivial radical
character is isomorphic to the general normalized induction. -/
def closedSemidirectInductionIso (T : Triple G)
    (hδ : Aubert.General.IsUnimodularModulus T.U T.closed_U)
    (A : SmoothRep.{0, uG, uV} ℂ T.M) :
    (trivialRadicalCharacter T).normalizedInductionFunctor.obj A ≅
      (Aubert.General.normalizedInductionFunctor T.isSemidirectDecomposition T.closed_U).obj A :=
  SmoothRep.mkIso (Induction.smoothInducedEquiv T.P
    (Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun p => by
      ext v
      change (trivialRadicalCharacter T).covariance T.halfModulus A.representation p v =
        Aubert.General.inducingRepresentation T.isSemidirectDecomposition T.closed_U A p v
      rw [covariance_eq_inducingRepresentation T hδ A p]))

/-- Normalized induction to a closed subgroup containing every element, read on the whole
group. -/
def leviInductionUnivIso {P M U L : Subgroup G} (hLc : IsClosed (L : Set G)) (hL : ∀ x, x ∈ L)
    (hML : M ≤ L) (h : Aubert.General.IsSemidirectDecomposition P M U)
    (h' : Aubert.General.IsSemidirectDecomposition (P.subgroupOf L) (M.subgroupOf L)
      (U.subgroupOf L))
    (hU : IsClosed (U : Set G)) (A : SmoothRep.{0, uG, uV} ℂ M) :
    (SmoothRep.pullbackFunctor (univSubgroupEquiv L hL)).obj
        ((Aubert.General.normalizedInductionFunctor h hU).obj A) ≅
      (Aubert.General.leviNormalizedInductionFunctor hLc hML h' hU).obj A := by
  letI := hLc.locallyCompactSpace
  have heq : Aubert.General.GroupTransport.subgroupEquiv (univSubgroupEquiv L hL)
      (P := M) (Q := M.subgroupOf L) (fun _ => Iff.rfl) =
        Aubert.General.subgroupOfContinuousEquiv hML := by
    ext x
    rfl
  refine Aubert.General.GroupTransport.inductionIsoApp h h' (univSubgroupEquiv L hL)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) hU
    (hU.preimage continuous_subtype_val) A ≪≫ eqToIso ?_
  rw [heq]
  rfl

end Comparison

section Genuine

universe uA uG uV

open ClosedSemidirect (Triple trivialRadicalCharacter)

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [IsTopologicalGroup G]
  (T : Triple G) (ι : A →* G) (ε : FaithfulCoefficientCharacter A)
  (hM : ∀ a, ι a ∈ T.M) (hc : ∀ a, ι a ∈ Subgroup.center G)

include hc in
/-- If a nonzero genuine representation embeds into the normalized induction of an irreducible
representation `ρ` of the Levi, then `ρ` is genuine: the coefficients act on `ρ` through the
same character. -/
theorem genuine_of_injective_induced (ρ : SmoothRep.{0, uG, uV} ℂ T.M) (hρ : ρ.IsIrreducible)
    (π : SmoothRep.{0, uG, max uG uV} ℂ G) (hπ : genuineSmoothProperty ι ε π)
    (hπ0 : Nontrivial π)
    (f : π ⟶ (trivialRadicalCharacter T).normalizedInductionFunctor.obj ρ)
    (hf : Function.Injective (SmoothRep.hom f)) :
    genuineSmoothProperty (ι.codRestrict T.M hM) ε ρ := by
  let χ := trivialRadicalCharacter T
  let W : Subrepresentation ρ.representation :=
    { toSubmodule := ⨅ a : A, LinearMap.ker
        (ρ.representation (ι.codRestrict T.M hM a) - (ε.val a : ℂ) • LinearMap.id)
      apply_mem_toSubmodule := by
        intro m v hv
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
        intro a
        have hcomm : ι.codRestrict T.M hM a * m = m * ι.codRestrict T.M hM a :=
          Subtype.ext ((Subgroup.mem_center_iff.mp (hc a) (m : G)).symm)
        rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hv a,
          map_smul] }
  have hmem : ∀ v, v ∈ W.toSubmodule ↔
      ∀ a, ρ.representation (ι.codRestrict T.M hM a) v = (ε.val a : ℂ) • v := by
    intro v
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  obtain ⟨v, hv⟩ := exists_ne (0 : π)
  have hfv : SmoothRep.hom f v ≠ 0 := fun h => hv (hf (h.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ : ∃ x, χ.eval T.halfModulus ρ.representation (SmoothRep.hom f v) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hfv
    apply Subtype.ext
    apply Subtype.ext
    funext y
    exact hcon y
  have hw : χ.eval T.halfModulus ρ.representation (SmoothRep.hom f v) x ∈ W.toSubmodule := by
    rw [hmem]
    intro a
    have h1 := χ.normalizedInductionFunctor_covariant_P ρ (SmoothRep.hom f v)
      (T.sectionM (ι.codRestrict T.M hM a)) x
    rw [χ.inflation_sectionM, T.projection_sectionM, halfModulus_coefficient T ι hM hc a,
      Units.val_one, one_mul, one_smul] at h1
    have hcx : ((T.sectionM (ι.codRestrict T.M hM a) : T.P) : G) * x = x * ι a :=
      (Subgroup.mem_center_iff.mp (hc a) x).symm
    have hint := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) (ι a) v
    rw [hπ a v, map_smul] at hint
    rw [← h1, hcx]
    change χ.eval T.halfModulus ρ.representation
        ((χ.normalizedInductionFunctor.obj ρ).representation (ι a) (SmoothRep.hom f v)) x = _
    rw [← hint]
    rfl
  have hWtop : W = ⊤ := by
    rcases hρ.eq_bot_or_eq_top W with hbot | htop
    · exfalso
      apply hx
      rw [hbot] at hw
      exact (Submodule.mem_bot ℂ).mp hw
    · exact htop
  intro a w
  have hw' : w ∈ W.toSubmodule := by
    rw [hWtop]
    exact Submodule.mem_top
  exact (hmem w).mp hw' a

end Genuine

section Irreducible

universe uG uV

/-- An irreducible smooth representation is nonzero. -/
theorem nontrivial_of_isIrreducible {G : Type uG} [Group G] [TopologicalSpace G]
    {A : SmoothRep.{0, uG, uV} ℂ G} (h : A.IsIrreducible) : Nontrivial A := by
  have : IsSimpleModule (MonoidAlgebra ℂ G) A.representation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule A.representation).mp h
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) A.representation.asModule

end Irreducible

section Shapes

variable {F : Type*} [Field F] {r : ℕ}

theorem exists_kpRootShape_eq (B : BlockShape r) : ∃ I, kpRootShape r I = B :=
  ⟨_, kpRootShape_leviRootSubsetEquiv r B⟩

/-- Fewer simple roots give more blocks. -/
theorem kpRootShape_length_lt {I J : Finset (Fin (r - 1))} (hJI : J ⊂ I) :
    (kpRootShape r I).length < (kpRootShape r J).length := by
  have hI := (kpRootShape r I).cuts_card
  have hJ := (kpRootShape r J).cuts_card
  rw [kpRootShape_cuts] at hI hJ
  have hlt : Iᶜ.card < Jᶜ.card := Finset.card_lt_card (Finset.compl_ssubset_compl.mpr hJI)
  omega

/-- A refinement with a proper refined parabolic flattens to the standard shape of a proper
subset of the simple roots. -/
theorem exists_ssubset_of_refinedParabolic_ne_top (I : Finset (Fin (r - 1)))
    (S : BlockRefinement (kpRootShape r I))
    (hS : refinedParabolic F (kpRootShape r I) S ≠ ⊤) :
    ∃ J, J ⊂ I ∧ (kpRootShape r I).flatten S = kpRootShape r J := by
  have hJ : kpRootShape r (BlockShape.leviRootSubsetEquiv r ((kpRootShape r I).flatten S)) =
      (kpRootShape r I).flatten S :=
    kpRootShape_leviRootSubsetEquiv r _
  refine ⟨_, ?_, hJ.symm⟩
  have hsub : (kpRootShape r I).cuts ⊆
      (kpRootShape r (BlockShape.leviRootSubsetEquiv r ((kpRootShape r I).flatten S))).cuts := by
    rw [hJ]
    exact Aubert.cuts_subset_flatten _ S
  rw [kpRootShape_cuts, kpRootShape_cuts] at hsub
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.compl_subset_compl.mp hsub, fun hEq => ?_⟩
  have hlt := (kpRootShape r I).length_lt_flatten S F hS
  rw [← hJ, hEq] at hlt
  exact lt_irrefl _ hlt

/-- The standard shape of a proper subset of the simple roots is the flattening of a refinement
with a proper refined parabolic. -/
theorem exists_refinement_of_ssubset {I J : Finset (Fin (r - 1))} (hJI : J ⊂ I) :
    ∃ S : BlockRefinement (kpRootShape r I),
      refinedParabolic F (kpRootShape r I) S ≠ ⊤ ∧
        (kpRootShape r I).flatten S = kpRootShape r J := by
  obtain ⟨S, hS⟩ :=
    Aubert.exists_refinement_of_cuts_subset _ _ (kpRootShape_cuts_subset hJI.subset)
  refine ⟨S, fun htop => ?_, hS⟩
  have hw := Aubert.eq_wholeRefinement_of_refinedParabolic_eq_top (kpRootShape r I) S htop
  have hlen : ((kpRootShape r I).flatten S).length = (kpRootShape r I).length := by
    rw [hw]
    change ∑ _i : Fin (kpRootShape r I).length, 1 = _
    simp
  rw [hS] at hlen
  have := kpRootShape_length_lt hJI
  omega

end Shapes

section Cover

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The covered standard Levi with all simple roots is the whole cover. -/
theorem mem_kpStandardLevi_univ (x : σ.Extension) :
    x ∈ kpStandardLevi σ (Finset.univ : Finset (Fin (r - 1))) := by
  rw [mem_kpStandardLevi, mem_leviSubgroup_iff_blockIndex]
  intro a b hab
  exfalso
  apply hab
  rw [Geometric.blockIndex_eq_iff_cut_sides]
  intro i hi
  rw [kpRootShape_cuts, Finset.compl_univ] at hi
  simp at hi

/-- The lifted radical attached to a refinement of the shape with roots `I` that flattens to the
shape with roots `J` is the lifted radical of `J` inside `M̃_I`. -/
theorem kpLeviRefinedRadical_eq {I J : Finset (Fin (r - 1))}
    (S : BlockRefinement (kpRootShape r I))
    (hS : (kpRootShape r I).flatten S = kpRootShape r J) :
    kpLeviRefinedRadical σ D hn (kpRootShape r I) S =
      (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ I) := by
  unfold kpLeviRefinedRadical kpStandardUnipotent
  rw [hS]
  rfl

/-- The normalized Jacquet module along `Ũ_J ∩ M̃_I` vanishes exactly when the coinvariants
of `Ũ_J ∩ M̃_I` vanish. -/
theorem subsingleton_kpLeviJacquet_iff {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    Subsingleton ((kpLeviJacquet.{u, u} σ D hn hJI).obj ρ) ↔
      Subsingleton (Jacquet.Coinvariants ρ.representation
        ((kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ I))) := by
  let : TopologicalSpace σ.Extension := D.topology
  show Subsingleton (Jacquet.Localization.Coinvariants ρ.representation
    ((kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ I)) 1) ↔ _
  exact (Submodule.quotEquivOfEq _ _
    (Jacquet.Localization.relations_one ρ.representation _)).toEquiv.subsingleton_congr

/-- Standard cuspidality on `M̃_I` is quasicuspidality on the covered Levi of shape
`kpRootShape r I`. -/
theorem isKPStandardCuspidal_iff (I : Finset (Fin (r - 1)))
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsKPStandardCuspidal σ D hn I ρ ↔
      IsKPLeviQuasicuspidal σ D hn (kpRootShape r I) ρ.representation := by
  constructor
  · intro h S hS
    obtain ⟨J, hJI, hflat⟩ := exists_ssubset_of_refinedParabolic_ne_top I S hS
    rw [kpLeviRefinedRadical_eq σ D hn S hflat]
    exact (subsingleton_kpLeviJacquet_iff σ D hn hJI.subset ρ).mp (h J hJI)
  · intro h J hJI
    obtain ⟨S, hS, hflat⟩ := exists_refinement_of_ssubset (F := F) hJI
    have hsub := h S hS
    rw [kpLeviRefinedRadical_eq σ D hn S hflat] at hsub
    exact (subsingleton_kpLeviJacquet_iff σ D hn hJI.subset ρ).mpr hsub

end Cover

end CuspidalSupportReduction

section Reduction

universe u

open CuspidalSupportReduction
open ClosedSemidirect (trivialRadicalCharacter)

/-- Kaplan–Lapid–Zou, Proposition 5.6, from the parabolic geometry, the basic cuspidal theory
and the Jordan–Hölder comparison inside covered standard Levis, applied to the covered Levi with
all simple roots. -/
theorem kpCuspidalSupport_of_leviTheory
    (geometry : KPLeviParabolicGeometryStatement.{u})
    (cuspidalTheory : KPLeviCuspidalTheoryStatement.{u})
    (jordanHolder : KPLeviCuspidalJordanHolderStatement.{u}) :
    KPCuspidalSupportStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨-, compactLimit, -, -⟩ := geometry F r n σ D hn
  obtain ⟨existsEmbedding, -, associate_of_commonSubquotient, nonzeroHom_of_associate⟩ :=
    cuspidalTheory F r n σ D hn Finset.univ
  have sameFactors_of_associate := jordanHolder F r n σ D hn Finset.univ
  let L := kpStandardLevi σ (Finset.univ : Finset (Fin (r - 1)))
  have hL : ∀ x, x ∈ L := mem_kpStandardLevi_univ σ
  let e : L ≃ₜ* σ.Extension := univSubgroupEquiv L hL
  have hδ : ∀ I : Finset (Fin (r - 1)), Aubert.General.IsUnimodularModulus
      (kpStandardUnipotent σ D hn I) (kpStandardUnipotent_isClosed σ D hn I) := fun I =>
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
      (isLimitOfCompactSubgroups_of_continuousMulEquiv
        (Aubert.General.subgroupOfContinuousEquiv (fun x _ => hL x))
        (compactLimit I Finset.univ (Finset.subset_univ I)))
  have hΨ : ∀ (I : Finset (Fin (r - 1))) (A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      Nonempty ((SmoothRep.pullbackFunctor e).obj
          ((trivialRadicalCharacter
            (kpParabolicTriple σ D hn (kpRootShape r I))).normalizedInductionFunctor.obj A) ≅
        (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj A) := fun I A =>
    ⟨(SmoothRep.pullbackFunctor e).mapIso
        (closedSemidirectInductionIso (kpParabolicTriple σ D hn (kpRootShape r I)) (hδ I) A) ≪≫
      leviInductionUnivIso (kpStandardLevi_isClosed σ D hn Finset.univ) hL
        (kpStandardLevi_mono σ (Finset.subset_univ I))
        (kpStandard_isSemidirectDecomposition σ D hn I)
        (kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ I))
        (kpStandardUnipotent_isClosed σ D hn I) A⟩
  have hInd : ∀ (B : BlockShape r) (ρ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
      ((kpNormalizedInduction σ D hn ε B).obj ρ).obj =
        (trivialRadicalCharacter (kpParabolicTriple σ D hn B)).normalizedInductionFunctor.obj
          ρ.obj := fun _ _ => rfl
  refine ⟨fun π hπ => ?_, fun B C ρ ρ' hρ hρc hρ' hρ'c => ?_⟩
  · have hτ : ((SmoothRep.pullbackFunctor e).obj π.obj).IsIrreducible :=
      (isIrreducible_pullback_iff e π.obj).mpr hπ
    obtain ⟨I, hIK, ρ, hρ, hρc, hsub⟩ := existsEmbedding _ hτ
    obtain ⟨Ψ⟩ := hΨ I ρ
    obtain ⟨f, hf⟩ := isSubrepresentation_of_pullback_iso e hsub Ψ
    have hgen := genuine_of_injective_induced (kpParabolicTriple σ D hn (kpRootShape r I))
      (inl σ) ε (fun a => (leviCoefficientInclusion σ (kpRootShape r I) a).property)
      σ.inl_mem_center ρ hρ π.obj π.property (nontrivial_of_isIrreducible hπ) f hf
    refine ⟨kpRootShape r I, ⟨ρ, hgen⟩, hρ, (isKPStandardCuspidal_iff σ D hn I ρ).mp hρc,
      ?_, ?_⟩
    · rw [hInd]
      exact ⟨f, hf⟩
    intro C ρ' hρ' hρ'c hsub'
    obtain ⟨I', rfl⟩ := exists_kpRootShape_eq C
    rw [hInd] at hsub'
    obtain ⟨Ψ'⟩ := hΨ I' ρ'.obj
    have hsubτ' : SmoothRep.IsSubquotient ((SmoothRep.pullbackFunctor e).obj π.obj)
        ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I')).obj ρ'.obj) :=
      (isSubrepresentation_pullback_iso e hsub' Ψ').isSubquotient
    obtain ⟨g, -, ⟨w, hw⟩, hg, ⟨iso⟩⟩ := associate_of_commonSubquotient
      I I' (Finset.subset_univ I) (Finset.subset_univ I') ρ ρ'.obj _ hρ hρc hρ'
      ((isKPStandardCuspidal_iff σ D hn I' ρ'.obj).mpr hρ'c) hτ hsub.isSubquotient hsubτ'
    exact ⟨w, g, hw, hg, ⟨iso.symm⟩⟩
  · obtain ⟨I, rfl⟩ := exists_kpRootShape_eq B
    obtain ⟨I', rfl⟩ := exists_kpRootShape_eq C
    have hc := (isKPStandardCuspidal_iff σ D hn I ρ.obj).mpr hρc
    have hc' := (isKPStandardCuspidal_iff σ D hn I' ρ'.obj).mpr hρ'c
    obtain ⟨Ψ⟩ := hΨ I ρ.obj
    obtain ⟨Ψ'⟩ := hΨ I' ρ'.obj
    rw [hInd, hInd]
    have hHom : KPCuspidalDataAssociated σ D (kpRootShape r I) (kpRootShape r I') ρ.obj ρ'.obj →
        ∃ (f : (trivialRadicalCharacter (kpParabolicTriple σ D hn
              (kpRootShape r I))).normalizedInductionFunctor.obj ρ.obj ⟶
            (trivialRadicalCharacter (kpParabolicTriple σ D hn
              (kpRootShape r I'))).normalizedInductionFunctor.obj ρ'.obj)
          (x : (trivialRadicalCharacter (kpParabolicTriple σ D hn
              (kpRootShape r I))).normalizedInductionFunctor.obj ρ.obj),
          SmoothRep.hom f x ≠ 0 := by
      rintro ⟨w, g, hw, hg, ⟨iso⟩⟩
      exact exists_nonzero_hom_of_pullback_iso e Ψ Ψ'
        (nonzeroHom_of_associate I I' (Finset.subset_univ I) (Finset.subset_univ I') ρ.obj ρ'.obj
          hρ hc g (hL g) ⟨w, hw⟩ hg ⟨iso.symm⟩)
    have hFactors : KPCuspidalDataAssociated σ D (kpRootShape r I) (kpRootShape r I')
        ρ.obj ρ'.obj →
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((trivialRadicalCharacter (kpParabolicTriple σ D hn
            (kpRootShape r I))).normalizedInductionFunctor.obj ρ.obj))
          (SmoothRep.toRep.obj ((trivialRadicalCharacter (kpParabolicTriple σ D hn
            (kpRootShape r I'))).normalizedInductionFunctor.obj ρ'.obj)) := by
      rintro ⟨w, g, hw, hg, ⟨iso⟩⟩
      exact haveSameJordanHolderFactors_of_pullback_iso e
        (sameFactors_of_associate I I' (Finset.subset_univ I) (Finset.subset_univ I') ρ.obj ρ'.obj hρ hc g
          (hL g) ⟨w, hw⟩ hg ⟨iso.symm⟩) Ψ Ψ'
    have hAssoc : (∃ D' : SmoothRep.{0, u, u} ℂ σ.Extension, D'.IsIrreducible ∧
        SmoothRep.IsSubquotient D' ((trivialRadicalCharacter (kpParabolicTriple σ D hn
          (kpRootShape r I))).normalizedInductionFunctor.obj ρ.obj) ∧
        SmoothRep.IsSubquotient D' ((trivialRadicalCharacter (kpParabolicTriple σ D hn
          (kpRootShape r I'))).normalizedInductionFunctor.obj ρ'.obj)) →
        KPCuspidalDataAssociated σ D (kpRootShape r I) (kpRootShape r I') ρ.obj ρ'.obj := by
      rintro ⟨D', hD', h1, h2⟩
      obtain ⟨g, -, ⟨w, hw⟩, hg, ⟨iso⟩⟩ := associate_of_commonSubquotient I I' (Finset.subset_univ I)
        (Finset.subset_univ I') ρ.obj ρ'.obj _ hρ hc hρ' hc'
        ((isIrreducible_pullback_iff e D').mpr hD')
        (isSubquotient_pullback_iso e h1 Ψ) (isSubquotient_pullback_iso e h2 Ψ')
      exact ⟨w, g, hw, hg, ⟨iso.symm⟩⟩
    have hg1 : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔
        (1 : σ.Extension)⁻¹ * x * 1 ∈ kpStandardLevi σ I := fun x => by simp
    have hiso : Nonempty (ρ.obj ≅ (conjugationFunctor 1 hg1).obj ρ.obj) :=
      ⟨(Aubert.General.conjugationFunctorOneIso (L := kpStandardLevi σ I) hg1 ρ.obj).symm⟩
    have hSelf := nonzeroHom_of_associate I I (Finset.subset_univ I) (Finset.subset_univ I) ρ.obj ρ.obj
      hρ hc 1 (hL 1) (KPWeylAssociate.one σ I) hg1 hiso
    obtain ⟨f₀, x₀, hx₀⟩ := hSelf
    have hX := nontrivial_of_pullback_iso e Ψ f₀ x₀ hx₀
    have htfae := @Aubert.General.RepresentedParabolic.association_tfae_of_implications
      σ.Extension _ _ _ _ hX _ hHom hFactors hAssoc
    have h12 := htfae.out 1 2
    have h13 := htfae.out 1 3
    have h14 := htfae.out 1 4
    tfae_have 1 ↔ 2 := h13
    tfae_have 1 ↔ 3 := h14
    tfae_have 1 ↔ 4 := h12
    tfae_finish

end Reduction

end Langlands.KazhdanPatterson
