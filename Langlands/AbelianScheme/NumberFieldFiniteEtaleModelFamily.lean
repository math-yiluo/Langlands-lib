import Langlands.AbelianScheme.NumberFieldAbelianModelProof
import Langlands.AbelianScheme.NumberFieldTraitModel
import Langlands.Global.AdelicSpreadFiniteEtaleMorphisms

/-! # Simultaneous models of smooth proper schemes, abelian schemes, and their arrows -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Global Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

variable {K : Type u} [Field K] [NumberField K]

local notation "𝒪[" S "]" => Set.integer (R := NumberField.RingOfIntegers K) S K
local notation "B[" S "]" => Spec (CommRingCat.of (𝒪[S]))
local notation "η[" S "]" => Spec.map
  (CommRingCat.ofHom (Subring.subtype (Subalgebra.toSubring (𝒪[S]))))
local notation "ιSpec[" h "]" => Spec.map (CommRingCat.ofHom (numberFieldSIntegersMap K h))

/-- A smooth proper model of a number-field scheme over the `S`-integer ring,
with an extension of a given abelian scheme over the generic fibre. -/
structure NumberFieldAbelianModel (S : Finset (FinitePlace K)) (X : Over (Spec (.of K)))
    (A : AbelianScheme X.left) where
  model : Over (B[S])
  genericIso : numberFieldModelGenericFiber K S model ≅ X
  extension : AbelianScheme model.left
  smooth : Smooth model.hom
  proper : IsProper model.hom
  abelianGenericIso :
    (baseChange (genericIso.inv.left ≫ pullback.fst model.hom η[S])).obj extension ≅ A

variable {S T : Finset (FinitePlace K)} {X : Over (Spec (.of K))} {A : AbelianScheme X.left}

/-- Enlarge the exceptional set by base changing both the model and its
abelian scheme. The generic-fibre identification is the composite of the
canonical pullback comparison with the original identification. -/
def NumberFieldAbelianModel.baseChange (M : NumberFieldAbelianModel S X A) (hST : S ⊆ T) :
    NumberFieldAbelianModel T X A := by
  let MT := numberFieldLevelModelBaseChange K hST M.model
  let d := pullback.fst M.model.hom ιSpec[hST]
  let e := numberFieldModelGenericFiberBaseChangeIso K S hST M.model
  let eT := e ≪≫ M.genericIso
  haveI := M.smooth
  haveI := M.proper
  have he : e.hom.left ≫ pullback.fst M.model.hom η[S] = pullback.fst MT.hom η[T] ≫ d :=
    modelPullbackCompIso_hom_left_fst _ _ _ (by rw [← Spec.map_comp]; rfl) M.model
  have hInv : e.inv.left ≫ e.hom.left = 𝟙 _ := ((Over.forget _).mapIso e).inv_hom_id
  have hj : (eT.inv.left ≫ pullback.fst MT.hom η[T]) ≫ d =
      M.genericIso.inv.left ≫ pullback.fst M.model.hom η[S] := by
    change (M.genericIso.inv.left ≫ e.inv.left ≫ pullback.fst MT.hom η[T]) ≫ d = _
    rw [Category.assoc, Category.assoc, ← he, reassoc_of% hInv]
  refine ⟨MT, eT, (Langlands.AbelianScheme.baseChange d).obj M.extension, ?_, ?_, ?_⟩
  · exact MorphismProperty.pullback_snd _ _ inferInstance
  · exact MorphismProperty.pullback_snd _ _ inferInstance
  · exact (baseChangeCompIso _ _ M.extension).symm ≪≫
      eqToIso (congrArg (fun g => (Langlands.AbelianScheme.baseChange g).obj M.extension) hj) ≪≫
      M.abelianGenericIso

/-- A finite family of smooth proper schemes with abelian schemes spreads out
over a single ring of `S`-integers. -/
theorem exists_numberFieldAbelianModelFamily {ι : Type v} [Finite ι]
    (X : ι → Over (Spec (.of K))) (A : ∀ i, AbelianScheme (X i).left)
    [∀ i, Smooth (X i).hom] [∀ i, IsProper (X i).hom] :
    ∃ S : Finset (FinitePlace K), ∀ i, Nonempty (NumberFieldAbelianModel S (X i) (A i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have h (i : ι) : ∃ S, Nonempty (NumberFieldAbelianModel S (X i) (A i)) := by
    obtain ⟨S, M, e, B, hM, hP, ⟨he⟩⟩ := numberFieldAbelianModel K (X i) (A i)
    exact ⟨S, ⟨⟨M, e, B, hM, hP, he⟩⟩⟩
  choose S hS using h
  exact ⟨Finset.univ.biUnion S, fun i =>
    ⟨(hS i).some.baseChange (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))⟩⟩

/-- Over a common ring of `S`-integers, a finite family of schemes and their
abelian schemes admit models with finite étale extensions of any given
finite family of étale arrows between the original schemes. -/
theorem exists_numberFieldAbelianModelFamily_with_etaleArrows {ι : Type v} [Finite ι]
    {α : Type w} [Finite α] (X : ι → Over (Spec (.of K)))
    (A : ∀ i, AbelianScheme (X i).left) [∀ i, Smooth (X i).hom] [∀ i, IsProper (X i).hom]
    (source target : α → ι) (g : ∀ a, X (source a) ⟶ X (target a))
    (hg : ∀ a, Etale (g a).left) :
    ∃ (S : Finset (FinitePlace K)) (M : ∀ i, NumberFieldAbelianModel S (X i) (A i))
      (gS : ∀ a, (M (source a)).model ⟶ (M (target a)).model),
      ∀ a, Etale (gS a).left ∧ IsFinite (gS a).left ∧
        (Over.pullback η[S]).map (gS a) ≫ (M (target a)).genericIso.hom =
          (M (source a)).genericIso.hom ≫ g a := by
  obtain ⟨S, hS⟩ := exists_numberFieldAbelianModelFamily X A
  let M i := (hS i).some
  let P a := (M (source a)).model
  let Q a := (M (target a)).model
  let gη (a : α) := (M (source a)).genericIso.hom ≫ g a ≫ (M (target a)).genericIso.inv
  have hη (a : α) : Etale (gη a).left := by
    let e := (Over.forget _).mapIso (M (source a)).genericIso
    let e' := (Over.forget _).mapIso (M (target a)).genericIso
    change Etale (e.hom ≫ (g a).left ≫ e'.inv)
    have := hg a
    infer_instance
  have : ∀ a, IsProper (P a).hom := fun a => (M (source a)).proper
  have : ∀ a, IsProper (Q a).hom := fun a => (M (target a)).proper
  have : ∀ a, LocallyOfFiniteType (Q a).hom := fun a => inferInstance
  have : ∀ a, IsSeparated (Q a).hom := fun a => inferInstance
  obtain ⟨T, gT, hgT⟩ := exists_numberFieldLevelModelFiniteEtaleMorphisms K S P Q gη hη
  refine ⟨T.val, (fun i => (M i).baseChange T.property), gT, fun a => ⟨(hgT a).1, (hgT a).2.1, ?_⟩⟩
  change (Over.pullback η[T.val]).map (gT a) ≫
      ((numberFieldModelGenericFiberBaseChangeIso K S T.property (Q a)).hom ≫ (M (target a)).genericIso.hom) =
    ((numberFieldModelGenericFiberBaseChangeIso K S T.property (P a)).hom ≫ (M (source a)).genericIso.hom) ≫ g a
  rw [reassoc_of% (hgT a).2.2]
  simp [gη, Category.assoc]

end Langlands.AbelianScheme
