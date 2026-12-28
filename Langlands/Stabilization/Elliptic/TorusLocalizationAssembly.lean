import Langlands.Stabilization.Elliptic.AdelicTorusFiniteComparison
import Langlands.Stabilization.Elliptic.LocalComponentEmbedding
import Langlands.Stabilization.Elliptic.AdelicTorusLocalizationProof

/-! # Reducing the torus localization formula to single places -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality TwistedConjugacy
open TransferFactor.Global LocalTorusComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

attribute [local instance] finiteVal finiteLocal finiteChar

/-- The trivial class has value one at a finite place, for every choice of embedding. -/
theorem finite_value_one (hT : IsTorus T.toGrp) (i : Embeddings F)
    (κ : fixedDual (geometricAction F T)) (u : FinitePlace F) (d : ℂˣ)
    (h : PairsAt T i κ (.inr u) 1 d) : d = 1 := by
  have h' := (pairsAt_iff F T hT (.inr u) κ i 1 d).mp h
  have h'' := (finitePairing_spec (FiniteCompletion F u) (atField F (FiniteCompletion F u) T)
    (local_isTorus F (FiniteCompletion F u) T hT) _ 1 d).mp h'
  rw [← h'', map_one, MonoidHom.one_apply]

/-- First cohomology at a complex place is trivial. -/
theorem complex_class_one (w : NumberField.InfinitePlace F) (hw : ¬w.IsReal)
    (y : PlaceH1 T (.inl w)) : y = 1 := by
  have hσ := GaloisCohomology.eq_one_of_isComplex w
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw)
  obtain ⟨z, hz, hzy⟩ := y.property
  have hy : y = lcClass z hz := Subtype.ext hzy.symm
  rw [hy]
  apply lcClass_one 1
  intro s
  have h1 := z.property 1 1
  rw [one_mul, one_smul] at h1
  rw [hσ s, smul_one, inv_one, mul_one]
  exact mul_eq_left.mp h1.symm

open scoped Classical in
/-- The localization formula follows from global duality and realizations of single local
values by adelic cocycles supported at one finite or one real place. -/
theorem torusLocalization_of_places
    (hG : GlobalTorusTateNakayamaStatement)
    (hF : ∀ (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
      IsTorus T.toGrp → ∀ (i : Embeddings F) (κ : fixedDual (geometricAction F T))
      (p : FinitePlace F) (c : LocalTorusH1 F (FiniteCompletion F p) T) (d : ℂˣ),
      PairsAt T i κ (.inr p) (classEquiv F (FiniteCompletion F p) T c) d →
      ∃ a, (Pi.mulSingle p c, 1, a) ∈ graph F T ∧ HasAdelicTorusValue F T a κ d)
    (hR : ∀ (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
      IsTorus T.toGrp → ∀ (i : Embeddings F) (κ : fixedDual (geometricAction F T))
      (w : {w : NumberField.InfinitePlace F // w.IsReal})
      (c : LocalTorusH1 F w.1.Completion T) (d : ℂˣ),
      PairsAt T i κ (.inl w.1) (classEquiv F w.1.Completion T c) d →
      ∃ a, (1, Pi.mulSingle w c, a) ∈ graph F T ∧ HasAdelicTorusValue F T a κ d) :
    TorusLocalizationStatement := by
  intro F _ _ T hT i y x hx κ d hd
  have hg := graph_of_assembled T i hx
  let f : FiniteFamily F T := fun v => (classEquiv F (Completion F (.inr v)) T).symm (x (.inr v))
  let r : RealFamily F T := fun w =>
    (classEquiv F (Completion F (.inl w.1)) T).symm (x (.inl w.1))
  obtain ⟨b, hb, hbf, -, -⟩ := hg
  obtain ⟨S, hS⟩ := (adelicTorusLocalization F T hT).1 b hb
  have hfS : ∀ v ∉ S, f v = 1 := fun v hv => hS v hv _ (hbf v)
  have hxS : ∀ v ∉ S, x (.inr v) = 1 := fun v hv => by
    have h := congrArg (classEquiv F (Completion F (.inr v)) T) (hfS v hv)
    rwa [MulEquiv.apply_symm_apply, map_one] at h
  have hdS : ∀ v ∉ S, d (.inr v) = 1 := fun v hv =>
    finite_value_one T hT i κ v _ (hxS v hv ▸ hd (.inr v))
  have hdC : ∀ w : NumberField.InfinitePlace F, ¬w.IsReal → d (.inl w) = 1 := fun w hw =>
    (complex_value F T hT κ w hw i _).mp (complex_class_one T w hw (x (.inl w)) ▸ hd (.inl w))
  refine ⟨?_, ?_⟩
  · apply Set.Finite.subset (((Set.finite_univ (α := NumberField.InfinitePlace F)).image Sum.inl).union
      (S.finite_toSet.image Sum.inr))
    rintro (w | v) hv
    · exact Or.inl ⟨w, trivial, rfl⟩
    · exact Or.inr ⟨v, by_contra fun h => hv (hdS v h), rfl⟩
  · obtain ⟨-, e, he, -⟩ := hG F T hT
    have hu : ∀ p, ∃ a, (Pi.mulSingle p (f p), 1, a) ∈ graph F T ∧
        HasAdelicTorusValue F T a κ (d (.inr p)) := fun p =>
      hF F T hT i κ p (f p) _ (by
        change PairsAt T i κ (.inr p) ((classEquiv F (Completion F (.inr p)) T)
          ((classEquiv F (Completion F (.inr p)) T).symm (x (.inr p)))) _
        rw [MulEquiv.apply_symm_apply]
        exact hd (.inr p))
    have hv : ∀ w, ∃ a, (1, Pi.mulSingle w (r w), a) ∈ graph F T ∧
        HasAdelicTorusValue F T a κ (d (.inl w.1)) := fun w =>
      hR F T hT i κ w (r w) _ (by
        change PairsAt T i κ (.inl w.1) ((classEquiv F (Completion F (.inl w.1)) T)
          ((classEquiv F (Completion F (.inl w.1)) T).symm (x (.inl w.1)))) _
        rw [MulEquiv.apply_symm_apply]
        exact hd (.inl w.1))
    have h := assemble F T adelicTorusLocalization hT e he S f r hfS (graph_of_assembled T i hx) κ
      (fun p => d (.inr p)) (fun w => d (.inl w.1)) hu hv
    have hprod : (∏ᶠ v, d v) =
        (∏ p ∈ S, d (.inr p)) * ∏ᶠ w : {w : NumberField.InfinitePlace F // w.IsReal}, d (.inl w.1) := by
      rw [← placeValues_prod F (fun p => d (.inr p)) (fun w => d (.inl w.1)) S hdS]
      congr 1
      funext v
      rcases v with w | v
      · by_cases hw : w.IsReal
        · simp [placeValues, hw]
        · simp [placeValues, hw, hdC w hw]
      · rfl
    exact (he y κ _).mp (h.trans hprod.symm)

end Langlands.Stabilization.Elliptic.TorusTransfer
