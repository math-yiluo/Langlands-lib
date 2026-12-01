import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.Representation.CuspidalSupport.BernsteinCentralProjectorReduction
import Langlands.Representation.CuspidalSupport.BernsteinSupportUniquenessFromDecomposition
import Langlands.Representation.CuspidalSupport.CentralProjectorSupport
import Langlands.Representation.CuspidalSupport.FiniteTypeCenterAdmissibleStatement
import Langlands.Representation.CuspidalSupport.FiniteTypeComponentCharacterizationStatement
import Langlands.Representation.CuspidalSupport.RationalSummandEndCenterReduction
import Langlands.Representation.CuspidalSupport.StandardRepresentativeFixedVectorCriterionProof
import Langlands.Representation.Families.RenardFamilyGeneration
import Langlands.Representation.Jacquet.StandardIwahoriVisibilityReduction

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.BruhatTits.SpecialCompact
open scoped CategoryTheory.MonObj Pointwise

universe uF uV

namespace Langlands.CuspidalSupport

open SmoothRep

private theorem finite_centralOperatorSupport_of_finiteType
    {H : Type uF} [Group H] [TopologicalSpace H] {I : Type*}
    (A : SmoothRep.{0, uF, uV} ℂ H)
    (e : I → CatCenter (SmoothRep.{0, uF, uV} ℂ H))
    (hfinite : Module.Finite (MonoidAlgebra ℂ H) A.representation.asModule)
    (hpoint : ∀ v : A, (Function.support fun index => hom ((e index).app A) v).Finite) :
    (centralOperatorSupport A e).Finite := by
  classical
  obtain ⟨generators, hspan⟩ := hfinite.fg_top
  refine (Set.finite_iUnion fun v : generators => hpoint v.val).subset ?_
  intro index hindex
  by_contra hnone
  let action := Representation.IntertwiningMap.equivLinearMapAsModule
    A.representation A.representation (hom ((e index).app A))
  have hker : (⊤ : Submodule (MonoidAlgebra ℂ H) A.representation.asModule) ≤
      LinearMap.ker action := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro v hv
    apply LinearMap.mem_ker.mpr
    change hom ((e index).app A) v = 0
    by_contra hnonzero
    exact hnone (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hnonzero⟩)
  apply hindex
  ext v
  have hv : A.representation.asModuleEquiv.symm v ∈ LinearMap.ker action :=
    hker Submodule.mem_top
  exact LinearMap.mem_ker.mp hv

private theorem moduleFinite_of_centerGenerators
    {H : Type uF} [Group H] [TopologicalSpace H]
    (A : SmoothRep.{0, uF, uV} ℂ H) (K : Subgroup H)
    (hgen : Jacquet.fixedVectorGenerated K A)
    {n : ℕ} (vectors : Fin n → A)
    (hspan : ∀ v : A, v ∈ fixedVectors A.representation K →
      ∃ z : Fin n → CatCenter (SmoothRep.{0, uF, uV} ℂ H),
        v = ∑ j, hom ((z j).app A) (vectors j)) :
    Module.Finite (MonoidAlgebra ℂ H) A.representation.asModule := by
  classical
  let N := Submodule.span (MonoidAlgebra ℂ H)
    (Set.range fun j => A.representation.asModuleEquiv.symm (vectors j))
  let S := Subrepresentation.ofSubmodule' N
  have hS : S = ⊤ := hgen S (by
    intro v hv
    obtain ⟨z, hz⟩ := hspan v hv
    rw [hz]
    apply Submodule.sum_mem
    intro j _
    apply Renard.AlgebraicFamily.center_mem_subrepresentation A S (z j)
    change A.representation.asModuleEquiv.symm (vectors j) ∈ N
    exact Submodule.subset_span (Set.mem_range_self j))
  have hN : N = ⊤ := by
    apply top_unique
    intro v _
    change A.representation.asModuleEquiv v ∈ S
    rw [hS]
    trivial
  have hfg : N.FG :=
    Submodule.fg_span
      (Set.finite_range fun j => A.representation.asModuleEquiv.symm (vectors j))
  rw [hN] at hfg
  exact Module.Finite.of_fg_top hfg

section Local

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local instance componentCharacterizationAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance componentCharacterizationT2 : T2Space F :=
  Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
local instance componentCharacterizationTopology : TopologicalSpace (rationalPoints G) :=
  pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

private def constituentInertialClasses
    (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)) :
    Set (BernsteinInertialClass.{uF, max uF uV} i ν family) :=
  {s | ∃ π : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G),
    IsSubquotient π τ ∧ IsBernsteinInertialSupport i ν family s π}

private theorem constituentInertialClasses_finite_of_finiteType
    (hDecomp : BernsteinDecompositionStatement.{uF, max uF uV})
    (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G))
    (hfinite : Module.Finite (MonoidAlgebra ℂ (rationalPoints G)) τ.representation.asModule) :
    (constituentInertialClasses i ν family τ).Finite := by
  obtain ⟨e, -, hidentity, -, hpoint⟩ :=
    bernsteinCentralIdempotent_of_decomposition hDecomp F G T i ν family
  refine (finite_centralOperatorSupport_of_finiteType τ e hfinite
    (fun v => (hpoint τ v).1)).subset ?_
  rintro s ⟨π, hπτ, hπs⟩
  obtain ⟨_, -, hirr, -⟩ := id hπs
  have hblock : bernsteinBlockProperty i ν family s π := by
    rw [bernsteinBlockProperty_iff_saturated]
    intro σ hσ hσπ
    obtain ⟨f⟩ := NormalHecke.nonempty_iso_of_isSubquotient hirr hσ hσπ
    exact hπs.of_iso f.symm
  let : Representation.IsIrreducible π.representation := hirr
  let : Nontrivial π :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints G)) π.representation.asModule
  exact mem_centralOperatorSupport_of_subquotient e s hπτ (hidentity s π hblock)

private theorem exists_compactOpen_detecting_finite_support
    (huniq : BernsteinInertialSupportUniquenessStatement.{uF, uV} i ν family)
    (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G))
    (hfinite : (constituentInertialClasses i ν family τ).Finite) :
    ∃ K : OpenSubgroup (rationalPoints G), IsCompact (K : Set (rationalPoints G)) ∧
      ∀ π : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G),
        π.IsIrreducible → IsSubquotient π τ →
        ∃ v : π, v ∈ fixedVectors π.representation K.toSubgroup ∧ v ≠ 0 := by
  classical
  let classes := constituentInertialClasses i ν family τ
  let : Finite classes := hfinite
  choose witness _ hwsupp using fun s : classes => s.property
  have hnonzero (s : classes) : ∃ v : witness s, v ≠ 0 := by
    obtain ⟨_, -, hirr, -⟩ := id (hwsupp s)
    let : Representation.IsIrreducible (witness s).representation := hirr
    let : Nontrivial (witness s) := IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (rationalPoints G)) (witness s).representation.asModule
    exact exists_ne 0
  choose vector hvector using hnonzero
  choose J hJ using fun s => (witness s).isSmooth (vector s)
  have hneighborhood : (⋂ s : classes, (J s : Set (rationalPoints G))) ∈
      𝓝 (1 : rationalPoints G) :=
    Filter.iInter_mem.mpr fun s => (J s).isOpen.mem_nhds (J s).one_mem
  have := family.maximalSplitTorus.isSplitSubtorus.mono
  obtain ⟨D, point, _, _, _, -, -, -, _, -, -, -, hproducts, -, -, -, B, hB, hBJ⟩ :=
    jointSpecialCompactBasisExistence F G family.connectedReductive T i family.maximalSplitTorus
      ν family.genericCocharacter
  let K₀ := D.specialCompactSubgroup point
  obtain ⟨Ksub, hKB, hKs⟩ := hB.2.mem_iff.mp hneighborhood
  obtain ⟨hKK₀, hnormal, hopen, hcompact⟩ := hB.1 Ksub hKB
  let K : OpenSubgroup (rationalPoints G) := ⟨Ksub, hopen⟩
  have hnormalizer : K₀ ≤ Subgroup.normalizer K.toSubgroup :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hKK₀).mp hnormal
  have hIwasawa (g : rationalPoints G) :
      ∃ m ∈ standardLeviPoints i ν ∅,
        ∃ n ∈ standardUnipotentPoints i ν ∅, ∃ k ∈ K₀, g = m * n * k := by
    have hg : g ∈ (standardParabolicPoints i ν ∅ : Set (rationalPoints G)) *
        (K₀ : Set (rationalPoints G)) := by
      rw [← (hproducts.2.2.1 ∅ (Set.empty_subset _)).1]
      trivial
    obtain ⟨p, hp, k, hk, heq⟩ := Set.mem_mul.mp hg
    have hp' : p ∈ parabolic i ν ∅ := by simpa [parabolic, rootSet] using hp
    obtain ⟨m, hm, n, hn, hmn⟩ := exists_mul_of_mem_parabolic family.connectedReductive
      family.maximalSplitTorus family.genericCocharacter standardCocharacter ∅ hp'
    exact ⟨m, by simpa [levi, rootSet] using hm, n, by simpa [unipotent, rootSet] using hn,
      k, hk, heq.symm.trans (congrArg (· * k) hmn)⟩
  have hIwahori (L : Set (characterLattice T)) (hL : L ⊆ simpleRelativeRoots i ν) :
      HasIwahoriIntersectionDecomposition K.toSubgroup (standardLeviPoints i ν L)
        (standardUnipotentPoints i ν L) (standardOppositeUnipotentPoints i ν L) := by
    obtain ⟨-, _, _, -, hmembers⟩ := hBJ L hL
    exact (hmembers Ksub hKB).1
  have hvisibility := Jacquet.bernsteinFixedVectorVisibility_of_uniqueness_of_necessity
    i ν family K
    (fun L hL => (standardCocharacter F G family.connectedReductive T i
      family.maximalSplitTorus ν family.genericCocharacter L hL).1)
    hcompact hIwahori huniq
    (fun a => (representativeFixedVectorCriterion i ν family K hcompact K₀ hnormalizer
      hIwasawa hIwahori a).mp)
  refine ⟨K, hcompact, ?_⟩
  intro π hπ hπτ
  obtain ⟨a, ha⟩ := exists_bernsteinCuspidalDatum_induction_subrepresentation i ν family π hπ
  let s := bernsteinInertialClass i ν family a
  have hπs : IsBernsteinInertialSupport i ν family s π := ⟨a, rfl, hπ, ha.isSubquotient⟩
  let index : classes := ⟨s, π, hπτ, hπs⟩
  have hv : vector index ∈ fixedVectors (witness index).representation K.toSubgroup := by
    intro g
    exact hJ index ⟨g, Set.mem_iInter.mp (hKs g.property) index⟩
  have hw : Nontrivial (fixedVectors (witness index).representation K.toSubgroup) :=
    ⟨⟨⟨vector index, hv⟩, 0, fun heq => hvector index (congrArg Subtype.val heq)⟩⟩
  have := (hvisibility s (witness index) π (hwsupp index) hπs).mp hw
  obtain ⟨v, hv⟩ := exists_ne (0 : fixedVectors π.representation K.toSubgroup)
  exact ⟨v.val, v.property, fun heq => hv (Subtype.ext heq)⟩

end Local

theorem finiteTypeComponentCharacterization_of_inputs
    (hTheorem : RepresentedParabolic.FiniteTypeCenterAdmissibleStatement.{uF, max uF uV})
    (hDecomp : BernsteinDecompositionStatement.{uF, max uF uV}) :
    FiniteTypeComponentCharacterizationStatement.{uF, uV} := by
  intro F _ _ _ _ G _ _ T i ν
  let : TopologicalSpace (rationalPoints G) := pointTopology
  let : T2Space F := Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
  intro _ _ family τ
  constructor
  · intro hfinite
    exact ⟨hTheorem F G family.connectedReductive τ hfinite,
      constituentInertialClasses_finite_of_finiteType i ν family hDecomp τ hfinite⟩
  · rintro ⟨hadmissible, hfinite⟩
    obtain ⟨K, hK, hdetect⟩ := exists_compactOpen_detecting_finite_support i ν family
      (bernsteinInertialSupportUniqueness_of_bernsteinDecomposition i ν family hDecomp) τ hfinite
    obtain ⟨n, vectors, -, hspan⟩ := hadmissible K hK
    have hgen : Jacquet.fixedVectorGenerated K.toSubgroup τ :=
      (compactOpenDetectionConsequences _ τ K hK hdetect).2.1 τ
        (IsQuotient.isSubquotient ⟨𝟙 τ, fun v => ⟨v, rfl⟩⟩)
    exact moduleFinite_of_centerGenerators τ K.toSubgroup hgen vectors
      (fun v hv => hspan v (fun g hg => hv ⟨g, hg⟩))

end Langlands.CuspidalSupport
