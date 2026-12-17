import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.CameralNormalizationReduction
import Langlands.Ngo.Hitchin.NormalizedAction
import Langlands.AlgebraicGeometry.EquivariantNormalization
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Etale
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Reduced

/-! # Simultaneous normalization after splitting the cameral family -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

section Split

variable {A X S : Scheme.{u}} {W : Type v} [Group W] {D : Type w} [Group D]
  {φ : D →* MulAut W} {H : GroupScheme X} {P : Over X}

private lemma split_square {Y Z : Over X} (f : Z ⟶ Y) (P : Over X) :
    IsPullback (f ⊗ₘ 𝟙 P).left (fst Z P).left (fst Y P).left f.left := by
  have hf : (f ⊗ₘ 𝟙 P).left ≫ (fst Y P).left = (fst Z P).left ≫ f.left := by
    rw [← Over.comp_left, tensorHom_fst, Over.comp_left]
  refine IsPullback.of_right ?_ hf (IsPullback.of_hasPullback Y.hom P.hom).flip
  change IsPullback ((f ⊗ₘ 𝟙 P).left ≫ (snd Y P).left) (fst Z P).left P.hom (f.left ≫ Y.hom)
  rw [← Over.comp_left, tensorHom_snd, Category.comp_id, Over.w]
  exact (IsPullback.of_hasPullback Z.hom P.hom).flip

/-- A relative group scheme action on a simultaneous normalization induces the
semidirect product action on the normalization after a finite étale splitting. -/
theorem DeckSections.equivariantNormalization [IsFinite P.hom] [Etale P.hom]
    (F : DeckSections P H φ) {Y : Over X} (x : X ⟶ A)
    [LocallyOfFiniteType (Y.hom ≫ x)] [QuasiCompact (Y.hom ≫ x)]
    (ρ : SchemeAction H Y) {a : S ⟶ A}
    (M : RelativeEquivariantNormalization (q := Y.hom) x ρ a) :
    Nonempty (EquivariantNormalizationFamily (y := (Y ⊗ P).hom ≫ x)
      (((Over.map x).mapAut (Y ⊗ P)).comp (F.action ρ)) a) := by
  let Z := Over.mk (M.family.toFamily ≫ Y.hom)
  let f : Z ⟶ Y := Over.homMk M.family.toFamily rfl
  have : IsFinite (fst Y P).left := by rw [Over.fst_left]; infer_instance
  have : Etale (fst Y P).left := by rw [Over.fst_left]; infer_instance
  have he : (fst Y P).left ≫ Y.hom ≫ x = (Y ⊗ P).hom ≫ x := by
    rw [← Category.assoc, Over.w]
  have sq : IsPullback (f ⊗ₘ 𝟙 P).left (fst Z P).left (fst Y P).left M.family.toFamily :=
    split_square f P
  let N := M.family.etaleLift he sq
  have hproj : N.proj = (fst Z P).left ≫ M.family.proj := M.family.etaleLift_proj he sq
  have hto : N.toFamily = (f ⊗ₘ 𝟙 P).left := M.family.etaleLift_toFamily he sq
  let σ := F.action M.action
  have hinv (g : SemidirectProduct W D φ) :
      (underlyingAction σ g).asIso.hom ≫ N.proj = N.proj := by
    rw [hproj]
    change (F.transform M.action g).left ≫ (fst Z P).left ≫ M.family.proj = _
    rw [← Category.assoc, ← Over.comp_left, DeckSections.transform_fst]
    exact M.invariant _ _ _
  refine ⟨N, actionOver N.proj (underlyingAction σ) hinv, ?_⟩
  intro g
  have hf (R : Over X) (w : R ⟶ H.X) (z : R ⟶ Z) :
      M.action.act w z ≫ f = ρ.act w (z ≫ f) :=
    Over.OverMorphism.ext (M.equivariant R w z)
  change (σ g).asIso.hom.left ≫ N.toFamily = N.toFamily ≫ (F.action ρ g).asIso.hom.left
  rw [hto]
  exact congrArg (fun u : Z ⊗ P ⟶ Y ⊗ P => u.left) (F.action_naturality M.action ρ f hf g)

end Split
/-- The geometric input for Ngô's Lemme 5.6.1. Unless the splitting scheme is
empty, the split cameral family is a reduced curve family after any base change,
and a relative cameral normalization gives a simultaneous normalization with
the semidirect product action. -/
theorem splitCameralFamily_geometry (k : Type u) [Field k]
    (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] (hX : StacksIsProjective X.hom)
    (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
    (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (Wₛ : GroupScheme X.left) [IsFinite Wₛ.X.hom] [Etale Wₛ.X.hom]
    (ρ : SchemeAction Wₛ T) (hπ : ρ.IsInvariant π) (a : Parameter X C A)
    (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D] (φ : D →* MulAut W)
    (P : Over X.left) [IsFinite P.hom] [Etale P.hom] (F : DeckSections P Wₛ φ) :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let U := regularBase X rs a
    let y := (splitCameralFamily X rs a π P).hom
    let σ := splitCameralFamilyAction X rs a ρ π hπ P F
    IsEmpty P.left ∨ ((∀ (S : Scheme.{u}) (b : S ⟶ U.left),
      IsReducedCurveFamily (pullback.snd y b)) ∧
      ∀ (N : Scheme.{u}) (p : N ⟶ U.left),
        CameralNormalization X (regularParameter X rs a) ρ π hπ p →
          Nonempty (EquivariantNormalizationFamily σ p)) := by
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let U := regularBase X rs a
  let c := regularParameter X rs a
  have hc := cameralCover_isGenericallyEtaleCurveCover X hX π rs c
    (genericallyRegular_regularParameter X rs a)
  rcases isEmpty_or_nonempty P.left with hP | hP
  · exact Or.inl hP
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have : Surjective P.hom := by
    have hcl : IsClopen (Set.range P.hom) :=
      ⟨P.hom.isClosedMap.isClosed_range, P.hom.isOpenMap.isOpen_range⟩
    exact ⟨Set.range_eq_univ.mp (hcl.eq_univ (Set.range_nonempty P.hom))⟩
  have : IsFinite (splittingCover X P U).hom :=
    inferInstanceAs (IsFinite (pullback.snd P.hom (family X U).hom))
  have : Etale (splittingCover X P U).hom :=
    inferInstanceAs (Etale (pullback.snd P.hom (family X U).hom))
  refine Or.inr ⟨?_, ?_⟩
  · have : IsNoetherian A.left :=
      { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom
        __ := QuasiCompact.compactSpace_of_compactSpace A.hom }
    have : IsNoetherian U.left := by
      change IsNoetherian (genericallyRegular X rs a).toScheme
      exact { toIsLocallyNoetherian := inferInstance
              toCompactSpace := isCompact_iff_compactSpace.mp
                (TopologicalSpace.NoetherianSpace.isCompact (genericallyRegular X rs a : Set A.left)) }
    have : Surjective (splittingCover X P U).hom :=
      inferInstanceAs (Surjective (pullback.snd P.hom (family X U).hom))
    have : Surjective (splitCameralFst X P π c) := by unfold splitCameralFst; infer_instance
    have : IsFinite (splitCameralFst X P π c) := by unfold splitCameralFst; infer_instance
    intro S b
    exact (hc.of_finite_etale (splitCameralFst X P π c)).reducedCurveFamily b
  · intro N p M
    have : QuasiCompact (projection X U) := hc.1.quasiCompact
    exact (F.pullback (family X U).hom).equivariantNormalization
      (projection X U) (cameralAction X c ρ π hπ) M

end Langlands.Ngo.Hitchin

namespace Langlands.AlgebraicGeometry

/-- The defect of the empty family vanishes at every field-valued point. -/
theorem fibrewiseNormalizationDefect_of_isEmpty {U Y : Scheme.{u}} (f : Y ⟶ U)
    {G : Type v} [Group G] (ρ : G →* Aut (Over.mk f)) {L : Type w} [AddCommGroup L]
    (κ : G →* (L ≃ₗ[ℤ] L)) (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ U)
    [IsEmpty Y] : fibrewiseNormalizationDefect f ρ κ K a = 0 := by
  unfold fibrewiseNormalizationDefect
  rcases (fibreNormalizationDefects f ρ κ K a).eq_empty_or_nonempty with h | h
  · rw [h, Nat.sInf_empty]
  obtain ⟨Z, ξ, _, σ, hσ, he⟩ := Nat.sInf_mem h
  have ht : (⊤ : (pullback f a).Opens) = ⊥ :=
    bot_unique fun x _ => isEmptyElim (pullback.fst f a x)
  have : Subsingleton Γ(pullback f a, ⊤) := by rw [ht]; infer_instance
  have : Subsingleton (NormalizationDefectSections (pullback.snd f a) ξ) :=
    Module.subsingleton Γ(pullback f a, ⊤) Γ(normalizationQuotient ξ, ⊤)
  exact he.trans Module.finrank_zero_of_subsingleton

end Langlands.AlgebraicGeometry
