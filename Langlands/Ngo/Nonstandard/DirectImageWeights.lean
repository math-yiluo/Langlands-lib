import Langlands.Ngo.Nonstandard.PureTrace
import Langlands.Ngo.Nonstandard.ArithmeticComparison
import Langlands.Geometry.Perverse.PureConstituentsProof
import Langlands.Geometry.Perverse.MixedSubquotientsProof
import Langlands.Geometry.Perverse.SimpleMixedPure
import Langlands.Geometry.Perverse.ArithmeticWeightsProof

/-! # Weights of the perverse factors in the paired comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj ZeroObject

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

private theorem end_bounds {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (U V : ObjectProperty C) (hu : ExtensionStable U) (hv : ExtensionStable V)
    (back : ∀ K, U K → U (K⟦(-1 : ℤ)⟧)) (forward : ∀ K, V K → V (K⟦(1 : ℤ)⟧))
    (T : Triangle C) (ht : T ∈ distTriang _) (h₂ : U T.obj₂ ∧ V T.obj₂)
    (h₁ : V T.obj₁) (h₃ : U T.obj₃) :
    (U T.obj₁ ∧ V T.obj₁) ∧ (U T.obj₃ ∧ V T.obj₃) := by
  obtain ⟨_, _, _⟩ := hu
  obtain ⟨_, _, _⟩ := hv
  exact ⟨⟨U.ext_of_isTriangulatedClosed₂ _ (inv_rot_of_distTriang _ ht) (back _ h₃) h₂.1, h₁⟩,
    ⟨h₃, V.ext_of_isTriangulatedClosed₂ _ (rot_of_distTriang _ ht) h₂.2 (forward _ h₁)⟩⟩

private theorem pure_ends (S : ShortComplex (Heart ℓ X.left)) (hs : S.ShortExact)
    (hp : ArithmeticPure ι w X S.X₂.obj) (hc : PureConstituents ι X S.X₂) :
    ArithmeticPure ι w X S.X₁.obj ∧ ArithmeticPure ι w X S.X₃.obj := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  let t := middleTStructure ℓ X.left h
  have := hs.mono_f
  have := hs.epi_g
  have : t.IsLE S.X₁.obj 0 := ⟨S.X₁.property.1⟩
  have : t.IsGE S.X₃.obj 0 := ⟨S.X₃.property.2⟩
  have h₁ : PureConstituents ι X S.X₁ := OnSimpleSubquotients.of_mono hc S.f
  have h₃ : PureConstituents ι X S.X₃ := OnSimpleSubquotients.of_epi hc S.g
  obtain ⟨δ, ht⟩ := (heart_shortExact_iff ℓ h S).mp hs
  have hu : ArithmeticWeightLE ι w X S.X₃.obj := by
    apply (filteredWeightTest k ℓ X ι 0 _ h₃.filtration w).1.mpr
    intro v hv M hM hm f
    have zero := ((perverseOrthogonality k ℓ X 0 S.X₂.obj M ⟨S.X₂.property.1⟩ hM).2
      ι w v hp.1 hm hv).1
    obtain ⟨d, hd⟩ := Triangle.yoneda_exact₃ _ ht f (zero _)
    rw [hd, t.zero_of_isLE_of_isGE d (-1) 0 (by decide)
      (t.isLE_shift S.X₁.obj 0 1 (-1) (by decide)) hM, comp_zero]
  have hl : ArithmeticWeightGE ι w X S.X₁.obj := by
    apply (filteredWeightTest k ℓ X ι 0 _ h₁.filtration w).2.mpr
    intro v hv M hM hm f
    have zero := ((perverseOrthogonality k ℓ X 0 M S.X₂.obj hM ⟨S.X₂.property.2⟩).2
      ι v w hm hp.2 hv).1
    obtain ⟨d, hd⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ ht) f (zero _)
    rw [hd, t.zero_of_isLE_of_isGE d 0 1 (by decide) hM
      (t.isGE_shift S.X₃.obj 0 (-1) 1 (by decide)), zero_comp]
    rfl
  obtain ⟨hu', hv', _⟩ := (arithmeticExtensions k ℓ X).2 ι w
  exact end_bounds (ArithmeticWeightLE ι w X) (ArithmeticWeightGE ι w X) hu' hv'
    (arithmeticWeightLE_back X ι w) (arithmeticWeightGE_forward X ι w) _ ht hp hl hu

/-- Each simple constituent has the weight of its pure perverse object,
provided its simple constituents are pure of some weights. -/
private theorem pure_factors {A : Heart ℓ X.left} (hp : ArithmeticPure ι w X A.obj)
    (hc : PureConstituents ι X A) :
    OnSimpleSubquotients (fun S => ArithmeticPure ι w X S.obj) A := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  intro B S i p hi hp' _
  have h₁ : (ShortComplex.cokernelSequence i).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) hi inferInstance
  have h₂ : (ShortComplex.kernelSequence p).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance hp'
  have hb : ArithmeticPure ι w X B.obj := (pure_ends _ h₁ hp hc).1
  have hbc : PureConstituents ι X B := OnSimpleSubquotients.of_mono hc i
  exact (pure_ends _ h₂ hb hbc).2

/-- A comparison in the arithmetic heart degree by degree. This allows an
isotypic summand without requiring a strict derived group action. -/
def IsGradedSubobject (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (C K : Db ℓ X.left) : Prop :=
  ∀ i, ∃ f : perverseGrading X.hom C i ⟶ perverseGrading X.hom K i, Mono f

omit [IsSeparated X.hom] in
theorem isGradedSubobject_of_retract {C K : Db ℓ X.left} (r : Retract C K) :
    IsGradedSubobject X C K := by
  intro i
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  let F := perverseCohomology ℓ X.left h i
  let b := r.map F
  have hm : Mono b.i := by
    constructor
    intro Z g h e
    have e' := congrArg (fun t => t ≫ b.r) e
    simpa only [Category.assoc, b.retract, Category.comp_id] using e'
  exact ⟨b.i, hm⟩

/-- The upper and lower bounds fix the weight of every constituent, even
if only the existence of unspecified weights is known initially. -/
theorem purePerverseFactors_of_constituents {K : Db ℓ X.left}
    (hp : ArithmeticPure ι w X K) (hc : ∀ i, PureConstituents ι X (perverseGrading X.hom K i)) :
    PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w K := by
  have hf : FilteredPerverseCohomology ι X K := fun i => (hc i).filtration
  have hg := (filteredWeightBounds k ℓ X ι K hf w).2.2.1.mp hp
  exact fun i => pure_factors (hg i) (hc i)

/-- Use the simple mixed purity input only on subquotients of the total image. -/
theorem purePerverseFactors_of_arithmetic (hs : SimpleMixedPureStatement.{u})
    {K : Db ℓ X.left} (hp : ArithmeticPure ι w X K) :
    PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w K := by
  apply purePerverseFactors_of_constituents hp
  have hm : ArithmeticMixed ι X K := ⟨w, hp.1⟩
  intro i A S j p hj hp' hS
  have hm' : ArithmeticMixed ι X (perverseGrading X.hom K i).obj :=
    (mixedTruncation k ℓ ι X K).2.mp hm i
  have ha := (mixedSubquotients k ℓ ι X _ _ j).1 hj hm'
  obtain ⟨v, hv⟩ := (mixedSubquotients k ℓ ι X _ _ p).2 hp' ha
  obtain ⟨v', _, hpure⟩ := hs k ℓ ι X S v hv
  exact ⟨v', hpure⟩

theorem IsGradedSubobject.pureFactors {C K : Db ℓ X.left} (hc : IsGradedSubobject X C K)
    (hp : PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w K) :
    PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w C := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  intro i
  obtain ⟨f, hf⟩ := hc i
  have hK : OnSimpleSubquotients (fun S => ArithmeticPure ι (w + i) X S.obj)
      (perverseGrading X.hom K i) := hp i
  have hC := hK.of_mono f
  exact hC

/-- Proper arithmetic pushforward supplies the required weights on each
graded subobject of the total image. -/
theorem IsGradedSubobject.pureFactors_of_proper (hs : SimpleMixedPureStatement.{u})
    {M : Over (Spec (.of k))} [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (f : M ⟶ X) [IsProper f.left] (r : PushStable ℓ f.left) {A : Db ℓ M.left} {C : Db ℓ X.left}
    (hc : IsGradedSubobject X C ((push ℓ f.left r).obj A)) (hp : ArithmeticPure ι w M A) :
    PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w C := by
  obtain ⟨_, _, h⟩ := (arithmeticWeights k ℓ M).2 X f
  exact hc.pureFactors (purePerverseFactors_of_arithmetic hs (h ι w A hp))

end Langlands.Ngo.Nonstandard
