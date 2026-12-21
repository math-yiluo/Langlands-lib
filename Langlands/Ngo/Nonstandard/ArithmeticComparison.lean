import Langlands.Ngo.Nonstandard.PerverseComparison
import Langlands.Ngo.Nonstandard.PerverseTrace
import Langlands.Ngo.Nonstandard.SplitExtension
import Langlands.Ngo.Counting.LisseShift
import Langlands.Ngo.Counting.LisseTruncation
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.Geometry.Perverse.FiniteLengthProof

/-! # Comparing arithmetic semisimplifications over the good open -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

universe u v

open AlgebraicGeometry CategoryTheory ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived
attribute [local instance] SupportCover.lft SupportCover.qc

variable {ℓ : ℕ} [Fact ℓ.Prime] {U X : Scheme.{u}}

/-- Comparison in the arithmetic heart, separately in every perverse degree. -/
def GradedComparison (K L : ℤ → Heart ℓ X) : Prop :=
  ∀ i, CommonSemisimplification (K i) (L i)

section

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ ℓ)]
    (j : U ⟶ X) [IsOpenImmersion j] (hj : PreservesHeart ℓ j)
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    {E : Type u} [Field E] (D : SupportCover.{u,v} ℓ E j)
    (hE : IsFiniteOrGeometric E) (hne : ringChar E ≠ ℓ)
    {K L : ℤ → Heart ℓ X}
    (sK : ∀ i, D.HasSupportedLift (K i)) (sL : ∀ i, D.HasSupportedLift (L i))

include a in
theorem GradedComparison.invariant (h : GradedComparison K L) {A : Type*} [Add A]
    (χ : Heart ℓ X → A) (hi : ∀ {Y Z : Heart ℓ X}, (Y ≅ Z) → χ Y = χ Z)
    (he : ∀ P : ShortComplex (Heart ℓ X), P.ShortExact → χ P.X₂ = χ P.X₁ + χ P.X₃)
    (i : ℤ) : χ (K i) = χ (L i) := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X a
  exact (h i).invariant χ hi he

include a hE hne sK sL

theorem gradedComparison_iff_of_cover :
    GradedComparison K L ↔ GradedComparison (fun i => (restrictHeart ℓ j hj).obj (K i))
      (fun i => (restrictHeart ℓ j hj).obj (L i)) := by
  have hk : IsFiniteOrGeometric k := .inl inferInstance
  have hℓ : ringChar k ≠ ℓ := Fact.out
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle k hk ℓ hℓ X a
  let := abelianMiddle k hk ℓ hℓ U (j ≫ a)
  obtain ⟨_, I, hI⟩ := openIntermediate k hk ℓ hℓ X U a j
  have len (s : D.ι) := finiteLength E hE ℓ hne (D.Z s) (D.b s)
  apply forall_congr'
  intro i
  exact commonSemisimplification_iff hI (D.noBoundarySubquotients hj k hk hE hℓ hne a len (sK i))
    (D.noBoundarySubquotients hj k hk hE hℓ hne a len (sL i))

variable [ConnectedSpace U] [Smooth (j ≫ a)] [QuasiCompact (j ≫ a)]
    (d : ℕ) (t : Spec (.of (AlgebraicClosure k)) ⟶ U) (A B : ℤ → LisseSheaf ℓ U)

/-- The support hypothesis is imposed on the original graded families.
Only the restrictions need semisimplifications realized by shifted lisse models. -/
theorem gradedComparison_of_transverse
    (h : ∀ y, TransverseAt (j ≫ a) y (smoothMonodromy (j ≫ a) ℓ) A B)
    {S T : ℤ → Heart ℓ U} (hS : TransverseModel d (j ≫ a) t A S)
    (hT : TransverseModel d (j ≫ a) t B T)
    (hK : ∀ i, Semisimplification ((restrictHeart ℓ j hj).obj (K i)) (S i))
    (hL : ∀ i, Semisimplification ((restrictHeart ℓ j hj).obj (L i)) (T i)) :
    GradedComparison K L := by
  apply (gradedComparison_iff_of_cover j hj a D hE hne sK sL).mpr
  intro i
  obtain ⟨e⟩ := iso_on_transverse d (j ≫ a) t A B h hS hT i
  exact ⟨T i, (hK i).iso (Iso.refl _) e, hL i⟩

variable [IrreducibleSpace U] [IsAffine U] [IsSeparated (j ≫ a)]
    [SmoothOfRelativeDimension d (j ≫ a)]

/-- Identify the restrictions with shifted lisse sheaves before taking
semisimplifications. -/
theorem gradedComparison_of_shifted
    (hA : ∀ i, Nonempty (((restrictHeart ℓ j hj).obj (K i)).obj ≅ shiftedAdic d (A (i - d))))
    (hB : ∀ i, Nonempty (((restrictHeart ℓ j hj).obj (L i)).obj ≅ shiftedAdic d (B (i - d))))
    (h : ∀ y, TransverseAt (j ≫ a) y (smoothMonodromy (j ≫ a) ℓ) A B) :
    GradedComparison K L := by
  have : Surjective (j ≫ a) := ⟨Function.surjective_to_subsingleton
    (α := U) (β := Spec (.of k)) _⟩
  obtain ⟨x, _⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective (j ≫ a)
    (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  obtain ⟨S, hS, hT⟩ := exists_common_transverseModel d (j ≫ a) x A B h
  apply (gradedComparison_iff_of_cover j hj a D hE hne sK sL).mpr
  intro i
  obtain ⟨e⟩ := hA i
  obtain ⟨f⟩ := hB i
  exact ⟨S i, semisimplification_of_shiftedModel d (j ≫ a) _ x
    (smoothMonodromy_equivalence (j ≫ a) x) e (hS i),
    semisimplification_of_shiftedModel d (j ≫ a) _ x
    (smoothMonodromy_equivalence (j ≫ a) x) f (hT i)⟩

/-- Recover the ordinary grading from lisse restrictions of perverse sheaves. -/
def gradedLisse (K : ℤ → Heart ℓ X)
    (hl : ∀ i, LisseCohomology ℓ ((restrictHeart ℓ j hj).obj (K i)).obj) :
    ℤ → LisseSheaf ℓ U :=
  fun n => lisseOfPerverse d _ (hl (n + d))

/-- For lisse restrictions the transverse calculation already gives a
common semisimplification in the arithmetic perverse heart. -/
theorem gradedComparison_of_lisse
    (hlK : ∀ i, LisseCohomology ℓ ((restrictHeart ℓ j hj).obj (K i)).obj)
    (hlL : ∀ i, LisseCohomology ℓ ((restrictHeart ℓ j hj).obj (L i)).obj)
    (h : ∀ y, TransverseAt (j ≫ a) y (smoothMonodromy (j ≫ a) ℓ)
      (gradedLisse j hj d K hlK) (gradedLisse j hj d L hlL)) : GradedComparison K L := by
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension (j ≫ a) d
  refine gradedComparison_of_shifted j hj a D hE hne sK sL d _ _ ?_ ?_ h
  · intro i
    simp only [gradedLisse, sub_add_cancel]
    exact iso_shiftedAdic d _ (j ≫ a) hd (hlK i)
  · intro i
    simp only [gradedLisse, sub_add_cancel]
    exact iso_shiftedAdic d _ (j ≫ a) hd (hlL i)

omit sK sL

/-- The arithmetic perverse cohomology objects of a bounded constructible complex. -/
def perverseGrading (C : Db ℓ X) : ℤ → Heart ℓ X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  exact fun i => (perverseCohomology ℓ X
    (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X a 0) i).obj C

include d in
/-- Compute both transverse inputs from the ordinary cohomology sheaves
of the restricted complexes. -/
theorem gradedComparison_of_complex (C F : Db ℓ X)
    (sC : ∀ i, D.HasSupportedLift (perverseGrading a C i))
    (sF : ∀ i, D.HasSupportedLift (perverseGrading a F i))
    (hlC : LisseCohomology ℓ ((pull ℓ j).obj C))
    (hlF : LisseCohomology ℓ ((pull ℓ j).obj F))
    (h : ∀ y, TransverseAt (j ≫ a) y (smoothMonodromy (j ≫ a) ℓ)
      (ordinaryLisse _ hlC) (ordinaryLisse _ hlF)) :
    GradedComparison (perverseGrading a C) (perverseGrading a F) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  let hX := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X a 0
  let hU := hasMiddleCut k (.inl inferInstance) ℓ Fact.out U (j ≫ a) 0
  have hp : PreservesHeart ℓ j := fun M =>
    ⟨le_pull ℓ j M.obj 0 M.property.1,
      ge_pull_open ℓ j (openExtensionStable ℓ j) a M.obj 0 M.property.2⟩
  have H (G : Db ℓ X) (hl : LisseCohomology ℓ ((pull ℓ j).obj G)) (i : ℤ) :
      Nonempty (((restrictHeart ℓ j hp).obj (perverseGrading a G i)).obj ≅
        shiftedAdic d (ordinaryLisse _ hl (i - d))) := by
    obtain ⟨e⟩ := perverseCohomology_pull_open j a hX hU G i
    obtain ⟨f⟩ := perverseCohomology_lisse d (j ≫ a) hU _ hl i
    exact ⟨e ≪≫ f⟩
  exact gradedComparison_of_shifted j hp a D hE hne sC sF d _ _ (H C hlC) (H F hlF) h

end

/-- Equality of the trace functions on the good open, also at points
outside the transverse locus. -/
theorem GradedComparison.arithmeticTrace_eq {k : Type u} [Field k] [Fintype k]
    [Fact (ringChar k ≠ ℓ)] (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom] {C F : Db ℓ Y.left}
    (h : GradedComparison (perverseGrading Y.hom C) (perverseGrading Y.hom F))
    (n : ℕ) (y : Y.hom.fieldPoints (FiniteField.galoisExtension k n)) :
    arithmeticTrace ℓ Y n y C = arithmeticTrace ℓ Y n y F :=
  arithmeticTrace_eq_of_perverse ℓ Y n y
    (hasMiddleCut k (.inl inferInstance) ℓ Fact.out Y.left Y.hom 0) C F h

end Langlands.Ngo.Nonstandard
