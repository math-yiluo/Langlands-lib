import Hironaka.Resolution.Algebraic.Kol07.Thm36.LastIsoTransport
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36
import Hironaka.Scheme.BlowUpSequence.Pullback
import Langlands.AlgebraicGeometry.ResolutionBoundary
import Langlands.AlgebraicGeometry.ResolutionReduction

/-! # Proof of resolution of singularities over `ℂ` from the Hironaka copy -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

/-- A point on the support of a simple normal crossing divisor, in the sense of the copy's
`AlgebraicGeometry.Scheme.IsSncDivisor`, has a local ring of nonzero Krull dimension: it lies
on a component, so the regular system of parameters at it has a member, and its length is the
Krull dimension. -/
theorem ringKrullDim_stalk_ne_zero_of_isSncDivisor {Y : Scheme.{u}} {Z : Set Y}
    (hZ : Scheme.IsSncDivisor Z) {y : Y} (hy : y ∈ Z) :
    ringKrullDim (Y.presheaf.stalk y) ≠ 0 := by
  obtain ⟨F, hF, hsupp⟩ := hZ
  rw [← hsupp] at hy
  let C : TopologicalSpace.Closeds Y :=
    ⟨⋃ i, ((F.component i).support : Set Y),
      isClosed_iUnion_of_finite fun i ↦ (F.component i).support.isClosed⟩
  have hle : F.support ≤ C :=
    iSup_le fun i ↦ Set.subset_iUnion (fun i ↦ ((F.component i).support : Set Y)) i
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hle hy)
  obtain ⟨n, z, hz, c, -, -⟩ := hF.2 y
  intro h0
  have hn : (n : WithBot ℕ∞) = 0 := hz.2.trans h0
  have hn0 : n = 0 := by exact_mod_cast hn
  subst hn0
  exact (c ⟨i, hi⟩).elim0

/-- A strong resolution `S` of an algebraic `k`-scheme `X` in the sense of the copy
(`AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution`) gives a smooth-locus resolution
of `X` with source the last stage of `S` and map its composite. -/
noncomputable def SmoothLocusResolution.ofStrongResolution {k : Type u} [Field k]
    {X : AlgScheme k} [LocallyOfFinitePresentation (X.left ↘ Spec (.of k))]
    (S : Scheme.BlowUpSequence X.left) (hS : S.IsStrongResolution) :
    SmoothLocusResolution (X.left ↘ Spec (.of k)) :=
  haveI : IsLocallyNoetherian X.left :=
    LocallyOfFiniteType.isLocallyNoetherian (X.left ↘ Spec (.of k))
  haveI : Smooth (S.composite ≫ (X.left ↘ Spec (.of k))) := hS.smooth
  haveI : IsProper S.composite := Scheme.BlowUpSequence.isProper_composite S
  haveI : IsIso (S.composite ∣_ (X.left ↘ Spec (.of k)).smoothLocus) :=
    hS.isIso_restrict_smoothLocus
  SmoothLocusResolution.ofBoundaryDimension (X.left ↘ Spec (.of k)) S.composite
    fun _ hy ↦ ringKrullDim_stalk_ne_zero_of_isSncDivisor hS.isSncDivisor_preimage hy

/-- If `T` is obtained from the pullback of `S` along a flat `h` by deleting the empty
blow-ups, the composites of `T` and `S` form a pullback square over `h`. -/
theorem exists_isPullback_composite_of_eq_eraseEmpty {X Y : Scheme.{u}}
    (S : Scheme.BlowUpSequence X) (h : Y ⟶ X) [Flat h] (T : Scheme.BlowUpSequence Y)
    (e : T = (S.pullback h).eraseEmpty) :
    ∃ i : T.last ⟶ S.last, IsPullback i T.composite S.composite h := by
  subst e
  have H : ∃ g : (S.pullback h).stage (S.pullbackStageIdx h (Fin.last S.length)) ⟶ S.last,
      IsPullback g ((S.pullback h).stageMap (S.pullbackStageIdx h (Fin.last S.length)))
        S.composite h :=
    ⟨_, _root_.AlgebraicGeometry.isPullback_pullbackStageHom S h (Fin.last S.length)⟩
  rw [_root_.AlgebraicGeometry.pullbackStageIdx_last] at H
  obtain ⟨g, hg⟩ := H
  let E := Hironaka.Sequence.eraseEmptyLastIso (S.pullback h)
  have hE : IsPullback E.hom (S.pullback h).eraseEmpty.composite (S.pullback h).composite
      (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Hironaka.Sequence.eraseEmptyLastIso_hom_comp_composite, Category.comp_id]⟩
  refine ⟨E.hom ≫ g, ?_⟩
  simpa using hE.paste_horiz hg

/-- A nonempty affine open of an integral scheme of finite type over a field of characteristic
zero, as an input of the copy's functorial resolution theorem: it is separated and of finite
type over the field, and integral, hence reduced and equidimensional. -/
noncomputable def affineOpenInput {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (U : X.affineOpens)
    [Nonempty U.1.toScheme] : ReducedEquidimensionalScheme k :=
  haveI : QuasiCompact (U.1.ι ≫ f) := inferInstance
  haveI : IsSeparated (U.1.ι ≫ f) := IsSeparated.of_isAffineHom _
  let A : AlgScheme k := MorphismProperty.Over.mk ⊤ (U.1.ι ≫ f) ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral A.left := (isIntegral_of_isOpenImmersion U.1.ι : IsIntegral U.1.toScheme)
  ⟨A, Hironaka.Resolution.isReducedEquidimensional_of_isIntegral (k := k) A.left⟩

/-- **Resolution of singularities over `ℂ`**, a consequence of Kollár's Theorem 36 (Seattle
lecture), clauses (1)–(3), that asserts no functoriality. It is proved by the functorial
resolution of the copy, `AlgebraicGeometry.exists_functorial_resolution`, on the nonempty affine
opens of integral schemes, glued by its commutation with the open inclusions. -/
theorem resolutionOfSingularities : ResolutionOfSingularitiesStatement := by
  obtain ⟨BR, hBR, hSmooth, -⟩ := AlgebraicGeometry.exists_functorial_resolution.{0}
  apply resolutionOfSingularities_of_integral
  intro X _ f _ _
  refine ⟨SmoothLocusResolution.ofNonemptyAffineOpens f
    (fun U _ ↦ SmoothLocusResolution.ofStrongResolution (BR ℂ (affineOpenInput f U))
      (hBR ℂ (affineOpenInput f U))) ?_⟩
  intro U V _ _ hUV
  let h : affineOpenInput f U ⟶ affineOpenInput f V :=
    ObjectProperty.homMk (MorphismProperty.Over.homMk (X.homOfLE hUV)
      (by change X.homOfLE hUV ≫ V.1.ι ≫ f = U.1.ι ≫ f; simp))
  have hs : Smooth (HasUnderlyingScheme.hom h) :=
    inferInstanceAs (Smooth (X.homOfLE hUV))
  have hFlat : Flat (X.homOfLE hUV) := inferInstance
  exact @exists_isPullback_composite_of_eq_eraseEmpty _ _ (BR ℂ (affineOpenInput f V))
    (X.homOfLE hUV) hFlat (BR ℂ (affineOpenInput f U))
    ((hSmooth ℂ).eq_eraseEmpty_pullback h hs)

end Langlands.AlgebraicGeometry
