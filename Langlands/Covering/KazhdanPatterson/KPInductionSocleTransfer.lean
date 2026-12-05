import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.CoverTwoBlockLengthTwo
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Classification.ArtinianSocleEmbedding
import Langlands.Representation.Classification.FiniteLengthProof
import Langlands.Representation.Classification.NonjuxtaposedSegmentSocleDerivativeStrictMonoProof
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport

/-! # Finite length of cuspidal inductions and transfer of socles and cosocles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u uG uV

section Transfer

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- If `P` has finite length and an irreducible socle `Z`, then `Z` embeds in every nonzero
subrepresentation of `P`. -/
theorem _root_.Langlands.SmoothRep.isSubrepresentation_of_isIrreducibleSocle
    {P Q Z : SmoothRep.{0, uG, uV} ℂ G}
    (h : IsIrreducibleSocle P.representation Z.representation) (hP : P.HasFiniteLength)
    (hQ : Q.IsSubrepresentation P) [Nontrivial Q] : Z.IsSubrepresentation Q := by
  obtain ⟨f, hf⟩ := hQ
  have hQfin : Q.HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective f hf hP
  obtain ⟨j, hj⟩ := h.finiteLengthSubobjectEmbedding hQfin (SmoothRep.hom f) hf
  exact ⟨SmoothRep.ofHom j, hj⟩

/-- If `P` has finite length and an irreducible cosocle `L`, then `L` is a quotient of every
nonzero quotient of `P`. -/
theorem _root_.Langlands.SmoothRep.isQuotient_of_isIrreducibleHead
    {P Q L : SmoothRep.{0, uG, uV} ℂ G}
    (h : IsIrreducibleHead P.representation L.representation) (hP : P.HasFiniteLength)
    (hQ : Q.IsQuotient P) [Nontrivial Q] : L.IsQuotient Q := by
  obtain ⟨f, hf⟩ := hQ
  have hQfin : Q.HasFiniteLength :=
    Classification.NonjuxtaposedStrictMono.hasFiniteLength_of_surjective f hf hP
  obtain ⟨C, hC, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hQfin
  obtain ⟨e⟩ := h.nonempty_equiv_of_quotient_of_surjective (SmoothRep.hom f) hf hC
    (SmoothRep.hom q) hq
  exact ⟨q ≫ SmoothRep.ofHom e.toIntertwiningMap, e.surjective.comp hq⟩

/-- The irreducible socle of `P` is a subrepresentation of `P`. -/
theorem _root_.Langlands.SmoothRep.IsSubrepresentation.of_isIrreducibleSocle
    {P Z : SmoothRep.{0, uG, uV} ℂ G}
    (h : IsIrreducibleSocle P.representation Z.representation) : Z.IsSubrepresentation P := by
  obtain ⟨-, j, hj, -⟩ := h
  exact ⟨SmoothRep.ofHom j, hj⟩

/-- The irreducible cosocle of `P` is a quotient of `P`. -/
theorem _root_.Langlands.SmoothRep.IsQuotient.of_isIrreducibleHead
    {P L : SmoothRep.{0, uG, uV} ℂ G}
    (h : IsIrreducibleHead P.representation L.representation) : L.IsQuotient P := by
  obtain ⟨-, q, hq, -⟩ := h
  exact ⟨SmoothRep.ofHom q, hq⟩

/-- A subrepresentation of `B` is a subrepresentation of every representation isomorphic
to `B`. -/
theorem _root_.Langlands.SmoothRep.IsSubrepresentation.trans_iso
    {A B B' : SmoothRep.{0, uG, uV} ℂ G}
    (h : A.IsSubrepresentation B) (e : B ≅ B') : A.IsSubrepresentation B' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ≫ e.hom, ?_⟩
  rw [SmoothRep.hom_comp]
  exact (SmoothRep.hom_hom_injective e).comp hf

/-- A quotient of `B` is a quotient of every representation isomorphic to `B`. -/
theorem _root_.Langlands.SmoothRep.IsQuotient.trans_iso
    {A B B' : SmoothRep.{0, uG, uV} ℂ G}
    (h : A.IsQuotient B) (e : B ≅ B') : A.IsQuotient B' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e.inv ≫ f, ?_⟩
  rw [SmoothRep.hom_comp]
  exact hf.comp (SmoothRep.hom_hom_surjective e.symm)

end Transfer

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- The normalized induction along a block shape of an irreducible quasicuspidal genuine
representation of the covered Levi has finite length. -/
theorem kpNormalizedInduction_hasFiniteLength_of_quasicuspidal
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (hQC : letI := D.topology; IsKPLeviQuasicuspidal σ D hn B τ.obj.representation) :
    letI := D.topology
    ((kpNormalizedInduction σ D hn ε B).obj τ).obj.HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  let I := BlockShape.leviRootSubsetEquiv r B
  have hI : kpRootShape r I = B := kpRootShape_leviRootSubsetEquiv _ B
  have hcusp := isKPStandardCuspidal_of_shape σ D hn I hI τ.obj hQC
  have hirr : (SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) τ.obj).IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_iff τ.obj.representation
      (kpShapeLeviEquiv σ D I hI).toMonoidHom (kpShapeLeviEquiv σ D I hI).surjective).mpr hτ
  have hfin := (kpLeviCuspidalTheory F r n σ D hn Finset.univ).2.1 I (Finset.subset_univ I) _
    hirr hcusp
  have hfin' := Aubert.General.RepresentedParabolic.hasFiniteLength_of_iso
    (kpNormalizedInductionShapeIso σ D hn ε I hI τ).symm hfin
  exact (FiniteLengthAssembly.finiteLength_comp_surjective_iff _
    (kpWholeLeviEquiv σ D).toMonoidHom (kpWholeLeviEquiv σ D).surjective).mpr hfin'

/-- The normalized induction along a block shape of a nonzero genuine representation of the
covered Levi is nonzero. -/
theorem kpNormalizedInduction_nontrivial (hr : 0 < r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) [Nontrivial τ.obj] :
    letI := D.topology
    Nontrivial ((kpNormalizedInduction σ D hn ε B).obj τ).obj := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  let : TopologicalSpace σ.Extension := D.topology
  let I := BlockShape.leviRootSubsetEquiv (s + 1) B
  have hI : kpRootShape (s + 1) I = B := kpRootShape_leviRootSubsetEquiv _ B
  have : Nontrivial (SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) τ.obj) := by
    change Nontrivial τ.obj
    infer_instance
  have hnt := nontrivial_kpLeviInduction σ D hn (Finset.subset_univ I)
    (SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) τ.obj)
  let e := kpNormalizedInductionShapeIso σ D hn ε I hI τ
  exact (SmoothRep.equivOfIso e.symm).injective.nontrivial

/-- The normalized induction of a metaplectic tensor product of irreducible quasicuspidal
genuine representations has finite length. -/
theorem kpNormalizedInduction_hasFiniteLength_of_tensor
    (κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length,
      letI := (Dᵢ i).topology
      GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ)
    (hQC : ∀ i : Fin B.length,
      letI := (Dᵢ i).topology
      IsKPQuasicuspidal (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (π i).obj.representation) :
    letI := D.topology
    ((kpNormalizedInduction σ D hn ε B).obj τ).obj.HasFiniteLength :=
  kpNormalizedInduction_hasFiniteLength_of_quasicuspidal σ D hn ε B τ hτ.1
    (kpMetaplecticTensor_quasicuspidal hn B σ D κ H c m Dᵢ ε hA hB π ω τ hτ hQC)

end Induction

end Langlands.KazhdanPatterson
