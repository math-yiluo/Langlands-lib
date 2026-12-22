import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction
import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof
import Langlands.Representation.Aubert.General.RationalSupportInduction
import Langlands.Representation.Aubert.General.RationalLeviCuspidalityTransportProof
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Aubert.General.SharpSupportRetentionReduction
import Langlands.Representation.Category.ConstituentSerre
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Langlands.Representation.Aubert.General.CuspidalityTransport
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.GroupScheme.Rational.StandardLeviStandardFamiliesProof
import Langlands.GroupScheme.Dynamic.LieProof

/-! # Standard Jacquet modules preserve the Aubert rank -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped Classical

namespace Langlands.SmoothRep

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- Evaluation of a finite sum of intertwiners. -/
theorem hom_sum_apply {A B : SmoothRep.{0, uG, uV} ℂ G} {ι : Type*} (s : Finset ι)
    (f : ι → (A ⟶ B)) (x : A) :
    hom (∑ j ∈ s, f j) x = ∑ j ∈ s, hom (f j) x := by
  let φ : (A ⟶ B) →+ B :=
    { toFun := fun g => hom g x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum φ f s

/-- After an additive endofunctor, the projections onto the components of a
finite decomposition are jointly injective. -/
theorem map_blockProj_jointlyInjective {I : Type*} [Fintype I] [DecidableEq I]
    {P : I → ObjectProperty (SmoothRep.{0, uG, uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)
    (F : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uG, uV} ℂ G) [F.Additive]
    (X : SmoothRep.{0, uG, uV} ℂ G) (x : F.obj X)
    (hx : ∀ q, hom (F.map (blockProj hP q X)) x = 0) : x = 0 := by
  have he : ∑ q, F.map (blockProj hP q X) ≫ F.map (blockIn hP q X) = 𝟙 (F.obj X) := by
    simpa only [Functor.map_sum, Functor.map_comp, F.map_id] using
      congrArg F.map (sum_blockProj_in hP X)
  have hxe := congrArg (fun f => hom f x) he
  simp only [hom_sum_apply, hom_comp, hom_id] at hxe
  rw [show x = (Representation.IntertwiningMap.id (F.obj X).representation) x from rfl, ← hxe]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  change hom (F.map (blockIn hP q X)) (hom (F.map (blockProj hP q X)) x) = 0
  rw [hx q, map_zero]

end Langlands.SmoothRep

universe u v

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

/-- Every irreducible subquotient of `i_{P_K} r_{P_K} X`, for `X` of rank `t`,
lies in a support category `Alg({I})` with `|I| = t`. -/
theorem rationalAubertRank_inductionJacquet_support (K : Finset (aubertRoots hG i ν)) (t : ℕ)
    (X : aubertReps.{u,v} hG) (hX : rationalAubertRank hG i ν hi hν t X)
    (ξ : aubertReps.{u,v} hG) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ξ.IsIrreducible → SmoothRep.IsSubquotient ξ
        ((inductionJacquetFunctor.{u, max (u + 1) v} (decP K) (closedU K)).obj X) →
      ∃ I : Finset (aubertRoots hG i ν), I.card = t ∧ rationalAubertSupport hG i ν hi hν I ξ := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  intro hξ hξX
  let hP := rationalAubertDecomposition.{u,v} hG i ν hi hν
  let F := inductionJacquetFunctor.{u, max (u + 1) v} (decP K) (closedU K)
  obtain ⟨q, hq⟩ := SmoothRep.exists_isSubquotient_of_jointlyInjective
    (fun q => F.map (SmoothRep.blockProj hP q X))
    (SmoothRep.map_blockProj_jointlyInjective hP F X) hξ hξX
  have hsupp : rationalAubertSupport hG i ν hi hν q.out (F.obj (SmoothRep.blockObject hP q X)) :=
    rationalSupportCategoryInductionJacquet.{u,v} k G hG T i hi ν hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM q.out K
      (SmoothRep.blockObject hP q X) (SmoothRep.blockObject_mem hP q X)
  refine ⟨q.out, ?_, IsInSupportCategory.of_isSubquotient hsupp hq⟩
  by_contra hne
  have h0 : SmoothRep.blockIn hP q X = 0 :=
    rationalAubertSupport_hom_zero hG i ν hi hν q.out t hne _
      (SmoothRep.blockObject_mem hP q X) X hX _
  have hid : 𝟙 (F.obj (SmoothRep.blockObject hP q X)) = 0 := by
    rw [← F.map_id, ← SmoothRep.blockIn_proj hP q X, h0, Limits.zero_comp, F.map_zero]
  exact SmoothRep.not_isSubquotient_of_isZero
    ((Limits.IsZero.iff_id_eq_zero _).mpr hid) hξ hq

local notation "decL" => isSemidirectDecomposition_in_levi i ν standardLeviIntersection hG hi hν

/-- If `X` has rank `t`, every irreducible subquotient `τ` of `r_{P_K} X` that is
a subquotient of the induction inside `M_K` of an irreducible cuspidal
representation of the standard sub-Levi with simple roots `J ⊆ K` has
`|J| = t`. -/
theorem rationalAubertRank_jacquet_series_card (K : Finset (aubertRoots hG i ν)) (t : ℕ)
    (X : aubertReps.{u,v} hG) (hX : rationalAubertRank hG i ν hi hν t X) (J : Finset K) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (τ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K))
      (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν (leviIndex K J))),
      τ.IsIrreducible → σ.IsIrreducible →
      IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν) closedU (leviIndex K J)
        (closedM _) (decL _) σ →
      SmoothRep.IsSubquotient τ ((leviNormalizedInductionFunctor (closedM K)
        (levi_le_of_subset i ν standardLeviIntersection hG hi hν _ K (leviIndex_subset K J))
        (decL K J) (closedU (leviIndex K J))).obj σ) →
      SmoothRep.IsSubquotient τ ((jacquetFunctor.{u, max (u + 1) v} (decP K) (closedU K)).obj X) →
      J.card = t := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  intro τ σ hτ hσ hc hτσ hτX
  have : Nontrivial τ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (levi i ν K))
    τ.representation.asModule
  have := nontrivial_normalizedInduction (decP K) (closedU K)
    (continuous_standard_projection i ν standardCocharacter hG hi hν K) τ
  obtain ⟨ξ, hξ, hξτ⟩ := SmoothRep.RenardIrreducibleExistence.exists_irreducible_subquotient
    ((normalizedInductionFunctor (decP K) (closedU K)).obj τ)
  have hξX : SmoothRep.IsSubquotient ξ
      ((inductionJacquetFunctor.{u, max (u + 1) v} (decP K) (closedU K)).obj X) :=
    smoothSubquotientTransitivity ℂ (RationalPoint k G.X) _ _ _ hξτ
      (standardInduction_isSubquotient_of_standardData.{u, v}
        i ν standardCocharacter hG hi hν K (closedU K) hτX)
  obtain ⟨I, hIt, hI⟩ := rationalAubertRank_inductionJacquet_support hG i ν hi hν K t X hX ξ hξ hξX
  have hser : rationalAubertSeries hG i ν hi hν (leviIndex K J) ξ :=
    ⟨hξ, σ, hσ, hc, standardInduction_stages_subquotient_transitive_of_standardData.{u, v}
      i ν standardCocharacter hG hi hν standardLeviIntersection closedU K J (closedM K)
      σ τ ξ hτσ hξτ⟩
  have hJ := rationalAubertSeries_support hG i ν hi hν _ hser
  have hcard := aubertAssociation_card hG i ν hi I (leviIndex K J)
    (exists_isAssociate_of_isInSupportCategory
      (rationalCuspidalSupportAssociation.{u,v} k G hG T i hi ν hν standardCocharacter
        standardLeviIntersection roots normCmp centCmp closedU closedM)
      (fun _ _ _ hn hij σ hσ => isLeviCuspidal_conjugation i ν hG hi hν standardCocharacter
        standardLeviIntersection roots normCmp centCmp closedU closedM hn hij σ hσ)
      (fun _ _ _ hij => rootAssociation_inv i ν normCmp centCmp hij)
      (fun _ _ _ _ _ hik hkj => rootAssociation_mul i ν normCmp centCmp hik hkj) hξ hI hJ)
  rw [← hIt, hcard, card_leviIndex]

end Langlands.Aubert.General.RationalPointFamily

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

section RootSets

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G₁ G₂ : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G₁.X.hom] [IsAffineHom G₂.X.hom]
  (i₁ : T.toGrp ⟶ G₁) (i₂ : T.toGrp ⟶ G₂) (ω : cocharacterLattice T)

theorem exists_mem_of_rootSet_eq {A : Finset (SimpleRoot i₁ ω)} {B : Finset (SimpleRoot i₂ ω)}
    (h : rootSet i₁ ω A = rootSet i₂ ω B) (a : SimpleRoot i₁ ω) (ha : a ∈ A) :
    ∃ hb : (a : characterLattice T) ∈ simpleRelativeRoots i₂ ω,
      (⟨a, hb⟩ : SimpleRoot i₂ ω) ∈ B := by
  have hmem : (a : characterLattice T) ∈ rootSet i₂ ω B := h ▸ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hba⟩ := hmem
  refine ⟨hba ▸ b.property, ?_⟩
  have hbeq : b = ⟨a, hba ▸ b.property⟩ := Subtype.ext hba
  exact hbeq ▸ hb

/-- Finite sets of simple roots of two tori with the same character lattice and
the same characters, matched elementwise by their characters. -/
def rootSetEquiv {A : Finset (SimpleRoot i₁ ω)} {B : Finset (SimpleRoot i₂ ω)}
    (h : rootSet i₁ ω A = rootSet i₂ ω B) : A ≃ B where
  toFun a := ⟨⟨a.1.1, (exists_mem_of_rootSet_eq i₁ i₂ ω h a.1 a.2).1⟩,
    (exists_mem_of_rootSet_eq i₁ i₂ ω h a.1 a.2).2⟩
  invFun b := ⟨⟨b.1.1, (exists_mem_of_rootSet_eq i₂ i₁ ω h.symm b.1 b.2).1⟩,
    (exists_mem_of_rootSet_eq i₂ i₁ ω h.symm b.1 b.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rootSetEquiv_apply_val {A : Finset (SimpleRoot i₁ ω)} {B : Finset (SimpleRoot i₂ ω)}
    (h : rootSet i₁ ω A = rootSet i₂ ω B) (a : A) :
    ((rootSetEquiv i₁ i₂ ω h a : SimpleRoot i₂ ω) : characterLattice T) =
      ((a : SimpleRoot i₁ ω) : characterLattice T) := rfl

/-- The matching preserves the characters of every sub-Levi index. -/
theorem rootSet_leviIndex_map_rootSetEquiv {A : Finset (SimpleRoot i₁ ω)}
    {B : Finset (SimpleRoot i₂ ω)} (h : rootSet i₁ ω A = rootSet i₂ ω B) (S : Finset A) :
    rootSet i₁ ω (leviIndex A S) =
      rootSet i₂ ω (leviIndex B (S.map (rootSetEquiv i₁ i₂ ω h).toEmbedding)) := by
  ext α
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    exact ⟨_, Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ ha'), rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb'
    exact ⟨_, Finset.mem_map_of_mem _ ha, rfl⟩

end RootSets

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

section Chart

variable [IsAffineHom G.X.hom] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]

local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
include hG hi hν in
/-- The simple roots of the standard Levi scheme of `K` have the characters of `K`. -/
theorem leviChart_simple : simpleRelativeRoots (iL) ν = rootSet i ν K :=
  (standardLeviStandardFamilies dynamicLie standardCocharacter k G hG T i hi ν hν
    (rootSet i ν K) (rootSet_subset i ν K) (Standard.leviScheme i ν (rootSet i ν K))
    (aubertLeviScheme_isConnectedReductive hG i ν hi hν K) (Standard.leviHom i ν (rootSet i ν K))
    (Standard.isRepresentedBy_leviHom i ν (rootSet i ν K))
    (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν K))).1

local instance leviChartAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance leviChartTopology : TopologicalSpace (RationalPoint k G.X) := pointTopology
local instance leviChartLeviAffine : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
local instance leviChartLeviTopology :
    TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
  pointTopology

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
include hG hi hν in
/-- In the rational point chart of the standard Levi scheme of `K`, the intrinsic
standard parabolic, Levi and unipotent subgroups of a simple-root subset `S` are
the restrictions of the ambient ones of any ambient subset `A` with the same
characters. -/
theorem leviChart_mem (S : Finset (SimpleRoot (iL) ν)) (A : Finset (SimpleRoot i ν))
    (hA : rootSet i ν A = rootSet (iL) ν S)
    (z : RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :
    (z ∈ parabolic (iL) ν S ↔
      (leviRationalPointHomeomorph i ν K z : RationalPoint k G.X) ∈ parabolic i ν A) ∧
    (z ∈ levi (iL) ν S ↔
      (leviRationalPointHomeomorph i ν K z : RationalPoint k G.X) ∈ levi i ν A) ∧
    (z ∈ unipotent (iL) ν S ↔
      (leviRationalPointHomeomorph i ν K z : RationalPoint k G.X) ∈ unipotent i ν A) := by
  have hS : rootSet (iL) ν S ⊆ rootSet i ν K :=
    (rootSet_subset (iL) ν S).trans (leviChart_simple hG i ν hi hν K).subset
  obtain ⟨hp, hl, hu⟩ := (standardLeviStandardFamilies dynamicLie standardCocharacter k G hG T
    i hi ν hν (rootSet i ν K) (rootSet_subset i ν K) (Standard.leviScheme i ν (rootSet i ν K))
    (aubertLeviScheme_isConnectedReductive hG i ν hi hν K) (Standard.leviHom i ν (rootSet i ν K))
    (Standard.isRepresentedBy_leviHom i ν (rootSet i ν K))
    (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν K))).2.2 _ hS
  refine ⟨?_, ?_, ?_⟩
  · change z ∈ (standardParabolic (iL) ν (rootSet (iL) ν S)).rationalPoints ↔
      (leviRationalPointHomeomorph i ν K z : RationalPoint k G.X) ∈
        (standardParabolic i ν (rootSet i ν A)).rationalPoints
    have hp' : standardParabolic (iL) ν (rootSet (iL) ν S) =
        (standardParabolic i ν (rootSet (iL) ν S)).comap (Standard.leviHom i ν (rootSet i ν K)) := hp
    rw [hA, hp']
    rfl
  · change z ∈ (standardLevi (iL) ν (rootSet (iL) ν S)).rationalPoints ↔
      (leviRationalPointHomeomorph i ν K z : RationalPoint k G.X) ∈
        (standardLevi i ν (rootSet i ν A)).rationalPoints
    have hl' : standardLevi (iL) ν (rootSet (iL) ν S) =
        (standardLevi i ν (rootSet (iL) ν S)).comap (Standard.leviHom i ν (rootSet i ν K)) := hl
    rw [hA, hl']
    rfl
  · change z ∈ (standardUnipotent (iL) ν (rootSet (iL) ν S)).rationalPoints ↔
      (leviRationalPointHomeomorph i ν K z : RationalPoint k G.X) ∈
        (standardUnipotent i ν (rootSet i ν A)).rationalPoints
    have hu' : standardUnipotent (iL) ν (rootSet (iL) ν S) =
        (standardUnipotent i ν (rootSet (iL) ν S)).comap (Standard.leviHom i ν (rootSet i ν K)) := hu
    rw [hA, hu']
    rfl

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
  [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
include hG hi hν in
/-- A cuspidal series presentation of a representation of the rational points of
the standard Levi scheme of `K`, at the intrinsic simple roots `J'`, becomes a
presentation inside `M_K` by an irreducible cuspidal representation of the
ambient standard sub-Levi whose simple roots have the characters of `J'`. -/
theorem leviChart_series
    (hPL : ∀ S, IsSemidirectDecomposition (parabolic (iL) ν S) (levi (iL) ν S)
      (unipotent (iL) ν S))
    (hUL : ∀ S, IsClosed (unipotent (iL) ν S :
      Set (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)))
    (J' : Finset (SimpleRoot (iL) ν))
    (hML : IsClosed (levi (iL) ν J' :
      Set (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)))
    (hLL : ∀ S : Finset J', IsSemidirectDecomposition
      ((parabolic (iL) ν (leviIndex J' S)).subgroupOf (levi (iL) ν J'))
      ((levi (iL) ν (leviIndex J' S)).subgroupOf (levi (iL) ν J'))
      ((unipotent (iL) ν (leviIndex J' S)).subgroupOf (levi (iL) ν J')))
    (hU : ∀ A, IsClosed (unipotent i ν A : Set (RationalPoint k G.X)))
    (hM : ∀ A, IsClosed (levi i ν A : Set (RationalPoint k G.X)))
    (hL : ∀ (A : Finset (SimpleRoot i ν)) (S : Finset A), IsSemidirectDecomposition
      ((parabolic i ν (leviIndex A S)).subgroupOf (levi i ν A))
      ((levi i ν (leviIndex A S)).subgroupOf (levi i ν A))
      ((unipotent i ν (leviIndex A S)).subgroupOf (levi i ν A)))
    (τ : SmoothRep.{0, u, max (u + 1) v} ℂ
      (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X))
    (hτ : IsInCuspidalSeries.{u, u, max (u + 1) v} (parabolic (iL) ν) (levi (iL) ν)
      (unipotent (iL) ν) hPL hUL J' hML hLL τ) :
    let J := J'.map (leviSimpleRootEquivOfEq i (iL) ν K
      (leviChart_simple hG i ν hi hν K)).toEmbedding
    ∃ σ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν (leviIndex K J)),
      σ.IsIrreducible ∧
      IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν) hU (leviIndex K J)
        (hM _) (hL _) σ ∧
      SmoothRep.IsSubquotient (SmoothRep.pullback (leviRationalPointHomeomorph i ν K).symm τ)
        ((leviNormalizedInductionFunctor (hM K)
          (levi_le_of_subset i ν standardLeviIntersection hG hi hν _ K (leviIndex_subset K J))
          (hL K J) (hU (leviIndex K J))).obj σ) := by
  intro J
  obtain ⟨-, σ', hσ', hc', hτσ'⟩ := hτ
  let I := leviIndex K J
  have hIr : rootSet i ν I = rootSet (iL) ν J' :=
    rootSet_leviIndex_map_leviSimpleRootEquivOfEq i (iL) ν K (leviChart_simple hG i ν hi hν K) J'
  have hle : levi i ν I ≤ levi i ν K :=
    levi_le_of_subset i ν standardLeviIntersection hG hi hν _ K (leviIndex_subset K J)
  have hback (x : levi i ν K) :
      ((leviRationalPointHomeomorph i ν K ((leviRationalPointHomeomorph i ν K).symm x) : levi i ν K) : RationalPoint k G.X) = (x : RationalPoint k G.X) :=
    congrArg (fun y : levi i ν K => (y : RationalPoint k G.X)) ((leviRationalPointHomeomorph i ν K).apply_symm_apply x)
  have hPP' (x : levi i ν K) :
      x ∈ (parabolic i ν I).subgroupOf (levi i ν K) ↔ (leviRationalPointHomeomorph i ν K).symm x ∈ parabolic (iL) ν J' := by
    have h := (leviChart_mem hG i ν hi hν K J' I hIr ((leviRationalPointHomeomorph i ν K).symm x)).1
    rw [hback] at h
    exact h.symm
  have hMM' (x : levi i ν K) :
      x ∈ (levi i ν I).subgroupOf (levi i ν K) ↔ (leviRationalPointHomeomorph i ν K).symm x ∈ levi (iL) ν J' := by
    have h := (leviChart_mem hG i ν hi hν K J' I hIr ((leviRationalPointHomeomorph i ν K).symm x)).2.1
    rw [hback] at h
    exact h.symm
  have hUU' (x : levi i ν K) :
      x ∈ (unipotent i ν I).subgroupOf (levi i ν K) ↔ (leviRationalPointHomeomorph i ν K).symm x ∈ unipotent (iL) ν J' := by
    have h := (leviChart_mem hG i ν hi hν K J' I hIr ((leviRationalPointHomeomorph i ν K).symm x)).2.2
    rw [hback] at h
    exact h.symm
  let b := GroupTransport.subgroupEquiv (leviRationalPointHomeomorph i ν K).symm hMM'
  let a := (subgroupOfContinuousEquiv hle).symm
  let χ := a.trans b
  have hχ (x : levi i ν I) :
      ((χ x : levi (iL) ν J') : RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) =
        (leviRationalPointHomeomorph i ν K).symm (a x) := rfl
  have hax (x : levi i ν I) :
      ((leviRationalPointHomeomorph i ν K ((leviRationalPointHomeomorph i ν K).symm (a x)) : levi i ν K) : RationalPoint k G.X) = (x : RationalPoint k G.X) :=
    (hback (a x)).trans (subgroupOfContinuousEquiv_symm_apply hle x)
  refine ⟨SmoothRep.pullback χ σ', ?_, ?_, ?_⟩
  · exact (isIrreducible_comp_continuousMulEquiv_iff σ'.representation χ).mpr hσ'
  · let ψ := rootSetEquiv i (iL) ν hIr
    have hfu (S : Finset I) : ψ.finsetCongr S = Finset.univ ↔ S = Finset.univ := by
      have hu : ψ.finsetCongr Finset.univ = Finset.univ :=
        Finset.eq_univ_of_forall fun y => by
          rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv]
          exact Finset.mem_univ _
      constructor
      · intro h
        exact ψ.finsetCongr.injective (h.trans hu.symm)
      · intro h
        rw [h, hu]
    let f : {S : Finset I // S ≠ Finset.univ} → {S : Finset J' // S ≠ Finset.univ} :=
      fun S => ⟨ψ.finsetCongr S.1, fun h => S.2 ((hfu S.1).mp h)⟩
    have hf : Function.Surjective f := by
      intro T
      refine ⟨⟨ψ.finsetCongr.symm T.1, fun h => T.2 ?_⟩,
        Subtype.ext (ψ.finsetCongr.apply_symm_apply T.1)⟩
      rw [← ψ.finsetCongr.apply_symm_apply T.1, h]
      exact (hfu _).mpr rfl
    have hroot (S : Finset I) :
        rootSet i ν (leviIndex I S) = rootSet (iL) ν (leviIndex J' (ψ.finsetCongr S)) := by
      rw [Equiv.finsetCongr_apply]
      exact rootSet_leviIndex_map_rootSetEquiv i (iL) ν hIr S
    have hMM'' (S : {S : Finset I // S ≠ Finset.univ}) (x : levi i ν I) :
        x ∈ (levi i ν (leviIndex I S.1)).subgroupOf (levi i ν I) ↔
          χ x ∈ (levi (iL) ν (leviIndex J' (f S).1)).subgroupOf (levi (iL) ν J') := by
      have h := (leviChart_mem hG i ν hi hν K _ _ (hroot S.1) ((leviRationalPointHomeomorph i ν K).symm (a x))).2.1
      rw [hax] at h
      exact h.symm
    have hUU'' (S : {S : Finset I // S ≠ Finset.univ}) (x : levi i ν I) :
        x ∈ (unipotent i ν (leviIndex I S.1)).subgroupOf (levi i ν I) ↔
          χ x ∈ (unipotent (iL) ν (leviIndex J' (f S).1)).subgroupOf (levi (iL) ν J') := by
      have h := (leviChart_mem hG i ν hi hν K _ _ (hroot S.1) ((leviRationalPointHomeomorph i ν K).symm (a x))).2.2
      rw [hax] at h
      exact h.symm
    let := (hM I).locallyCompactSpace
    let := hML.locallyCompactSpace
    exact (isCuspidalFor_pullback_iff χ f hf hMM'' hUU'' σ').mpr hc'
  · let := (hM K).locallyCompactSpace
    have h1 := hτσ'.pullback (leviRationalPointHomeomorph i ν K).symm
    let iso1 := GroupTransport.inductionIsoApp (hPL J') (hL K J) (leviRationalPointHomeomorph i ν K).symm hPP' hMM' hUU' (hUL J')
      ((hU I).preimage continuous_subtype_val) σ'
    let iso2 : SmoothRep.pullback b σ' ≅
        SmoothRep.pullback (subgroupOfContinuousEquiv hle) (SmoothRep.pullback χ σ') :=
      SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ σ') fun g => by
        ext w
        change σ'.representation (b g) w =
          σ'.representation (b ((subgroupOfContinuousEquiv hle).symm
            (subgroupOfContinuousEquiv hle g))) w
        rw [ContinuousMulEquiv.symm_apply_apply])
    exact h1.of_iso_right (iso1 ≪≫ (normalizedInductionFunctor (hL K J)
      ((hU I).preimage continuous_subtype_val)).mapIso iso2)

end Chart

/-- The normalized Jacquet module along the standard parabolic `P_K` of a
finite-length representation of rank `t`, transported to the rational points of
the standard Levi scheme of `K`, has finite length and rank `t` there. -/
theorem rationalStandardJacquet_rank (K : Finset (aubertRoots hG i ν)) (t : ℕ)
    (X : aubertReps.{u,v} hG) (ht : rationalAubertRank hG i ν hi hν t X) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    haveI := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
    letI : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
      pointTopology
    X.HasFiniteLength →
    let Y := (SmoothRep.pullbackFunctor (leviRationalPointHomeomorph i ν K)).obj
      ((jacquetFunctor.{u, max (u + 1) v}
        (isSemidirectDecomposition_of_standardCocharacterStatement
          i ν standardCocharacter hG hi hν K)
        (canonicalStandardUnipotent_isClosed hG i ν hi hν K)).obj X)
    Y.HasFiniteLength ∧
      rationalAubertRank (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
        (leviAubertTorus hG i ν K) ν (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
        (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) t Y := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  have hM := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  let := hM.isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  let : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left :=
    isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
  let : Smooth (Standard.leviScheme i ν (rootSet i ν K)).X.hom := hM.smooth
  let : LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    rationalPoint_locallyCompactSpace k _
  let : NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup _
  intro hX Y
  refine ⟨SmoothRep.pullbackFunctor_preservesFiniteLength _ _
    (canonicalStandardJacquet_preservesFiniteLength hG i ν hi hν K X hX), ?_⟩
  intro τ hτ hτY
  obtain ⟨J', hJ'⟩ := rationalAubertSeries_exists hM (leviAubertTorus hG i ν K) ν
    (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
    (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) τ hτ
  obtain ⟨σ, hσ, hc, hτσ⟩ := leviChart_series hG i ν hi hν K _ _ J' _ _
    (canonicalStandardUnipotent_isClosed hG i ν hi hν) (canonicalStandardLevi_isClosed i ν)
    (isSemidirectDecomposition_in_levi i ν standardLeviIntersection hG hi hν) τ hJ'
  have hτ₀ := (isIrreducible_comp_continuousMulEquiv_iff τ.representation
    (leviRationalPointHomeomorph i ν K).symm).mpr hτ
  have hτ₀X := (hτY.pullback (leviRationalPointHomeomorph i ν K).symm).of_iso_right
    (SmoothRep.pullbackSymmIso (leviRationalPointHomeomorph i ν K) _)
  have hcard := rationalAubertRank_jacquet_series_card hG i ν hi hν K t X ht _ _ σ hτ₀ hσ hc
    hτσ hτ₀X
  exact ⟨J', by rw [← hcard, Finset.card_map], hJ'⟩

end Langlands.Aubert.General.RationalPointFamily
