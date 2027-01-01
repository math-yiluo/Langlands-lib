import Langlands.Geometry.Perverse.WeightAmplification
import WeilConjectures.TraceFormula.KunnethVerdier
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleTriangulated

/-! # Arrows under the external square in the middle perverse heart -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry.ProEtale.CondensedRing CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
  [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]

private lemma map_exact (hx : HasMiddleCut ℓ X 0) (hy : HasMiddleCut ℓ Y 0)
    (F : Db ℓ X ⥤ Db ℓ Y) [F.CommShift ℤ] [F.IsTriangulated]
    (hp : ∀ A : Heart ℓ X, heart ℓ Y (F.obj A.obj))
    (S : ShortComplex (Heart ℓ X)) (hs : S.ShortExact) :
    let G := (heart ℓ Y).lift ((heart ℓ X).ι ⋙ F) hp
    Mono (G.map S.f) ∧ Epi (G.map S.g) := by
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ hx S).mp hs
  let G := (heart ℓ Y).lift ((heart ℓ X).ι ⋙ F) hp
  have : G.PreservesZeroMorphisms := by
    constructor
    intro A B
    exact ObjectProperty.hom_ext _ (F.map_zero A.obj B.obj)
  have ht : (S.map G).ShortExact := by
    apply (heart_shortExact_iff ℓ hy _).mpr
    exact ⟨_, F.map_distinguished _ hδ⟩
  exact ⟨ht.mono_f, ht.epi_g⟩

private lemma map_arrow (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] (hx : HasMiddleCut ℓ X 0)
    (hy : HasMiddleCut ℓ Y 0) (F : Db ℓ X ⥤ Db ℓ Y) [F.CommShift ℤ] [F.IsTriangulated]
    (hp : ∀ A : Heart ℓ X, heart ℓ Y (F.obj A.obj)) {A B : Heart ℓ X} (f : A ⟶ B) :
    let G := (heart ℓ Y).lift ((heart ℓ X).ι ⋙ F) hp
    (Mono f → Mono (G.map f)) ∧ (Epi f → Epi (G.map f)) := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X a
  constructor
  · intro hf
    exact (map_exact hx hy F hp (ShortComplex.cokernelSequence f)
      (.mk' (ShortComplex.cokernelSequence_exact _) hf inferInstance)).1
  · intro hf
    exact (map_exact hx hy F hp (ShortComplex.kernelSequence f)
      (.mk' (ShortComplex.kernelSequence_exact _) inferInstance hf)).2

private abbrev shiftOfTriangulated {F : Db ℓ Y ⥤ Db ℓ Y}
    {s : F.CommShift ℤ} (_ : F.IsTriangulated) : F.CommShift ℤ := s

end

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- Preservation of the middle heart by external products on the square of a scheme. -/
def ExternalHeart (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] : Prop :=
  letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (A B : Heart ℓ X.left),
    heart ℓ (X ⨯ X).left (externalProduct ℓ (X := X) (Y := X) A.obj B.obj)

set_option maxHeartbeats 1200000 in
lemma square_arrow (hp : ExternalHeart k ℓ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (A B : Heart ℓ X.left) (f : A ⟶ B) :
    ∃ g : (⟨_, hp X A A⟩ : Heart ℓ (X ⨯ X).left) ⟶ ⟨_, hp X B B⟩,
      (Mono f → Mono g) ∧ (Epi f → Epi g) := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have hx := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  have hy := hasMiddleCut k (.inl inferInstance) ℓ Fact.out (X ⨯ X).left (X ⨯ X).hom 0
  let P := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
    (prod.fst : X ⨯ X ⟶ X)
  let Q := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
    (prod.snd : X ⨯ X ⟶ X)
  let F := P ⋙ (curriedTensor (Db ℓ (X ⨯ X).left)).flip.obj (Q.obj A.obj)
  let G := Q ⋙ (curriedTensor (Db ℓ (X ⨯ X).left)).obj (P.obj B.obj)
  have hr := isTriangulated_boundedConstructible_tensorRight (ℓ := ℓ) (X := X ⨯ X) (Q.obj A.obj)
  have hl := isTriangulated_boundedConstructible_tensorLeft (ℓ := ℓ) (X := X ⨯ X) (P.obj B.obj)
  let sr := shiftOfTriangulated hr
  let sl := shiftOfTriangulated hl
  let L := (heart ℓ (X ⨯ X).left).lift ((heart ℓ X.left).ι ⋙ F) (fun C ↦ hp X C A)
  let R := (heart ℓ (X ⨯ X).left).lift ((heart ℓ X.left).ι ⋙ G) (fun C ↦ hp X B C)
  have hL : (Mono f → Mono (L.map f)) ∧ (Epi f → Epi (L.map f)) :=
    map_arrow k X.hom hx hy F (fun C ↦ hp X C A) f
  have hR : (Mono f → Mono (R.map f)) ∧ (Epi f → Epi (R.map f)) :=
    map_arrow k X.hom hx hy G (fun C ↦ hp X B C) f
  refine ⟨L.map f ≫ R.map f, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact @mono_comp _ _ _ _ _ (L.map f) (hL.1 h) (R.map f) (hR.1 h)
  · exact @epi_comp _ _ _ _ _ (L.map f) (hL.2 h) (R.map f) (hR.2 h)

end Langlands.Geometry.Perverse.WeightAmplification
