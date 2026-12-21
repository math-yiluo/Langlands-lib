import Langlands.Ngo.Hitchin.CameralDeltaLoci
import Langlands.Ngo.Hitchin.DeltaFreeDeckProof
import Langlands.Ngo.Hitchin.CameralNormalizationProof
import Langlands.Ngo.Hitchin.CameralNormalizationReduction
import Langlands.AlgebraicGeometry.RadicialStratificationProof
import Langlands.AlgebraicGeometry.FibrewiseDefectSpecializationProof
import Langlands.AlgebraicGeometry.ReducedSubscheme

/-!
# Reduced strata of constant cameral defect

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.6.1–2 and 5.6.5–6 (printed
pp. 100–101), for the split cameral family when the outer group acts freely on the geometric
points of the splitting cover. Constancy on normalization strata comes from
`Langlands.Ngo.defect_on_strata_free`, specialization from
`Langlands.AlgebraicGeometry.fibrewiseDefectSpecialization`, and the reduced structures from
the vanishing ideal of a closed set.
-/

noncomputable section
set_option autoImplicit false

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- A function with finite range and closed upper level sets has reduced level loci:
the reduced induced closed subscheme on `{m ≤ δ}` and, inside it, the open
complement of `{m + 1 ≤ δ}`. -/
theorem hasDeltaLoci_of_isClosed {B : Scheme.{u}} (δ : B → ℕ) (hf : (Set.range δ).Finite)
    (hc : ∀ m : ℕ, IsClosed {b | m ≤ δ b}) : HasDeltaLoci B δ := by
  refine ⟨hf, fun m => ?_⟩
  have hs : deltaStratum (A := B) δ m = {b | m ≤ δ b} ∩ {b | m + 1 ≤ δ b}ᶜ := by
    ext b
    change δ b = m ↔ m ≤ δ b ∧ ¬ m + 1 ≤ δ b
    omega
  refine ⟨hc m, ?_, ?_⟩
  · rw [hs]
    exact (hc m).isLocallyClosed.inter (hc (m + 1)).isOpen_compl.isLocallyClosed
  let Zc : TopologicalSpace.Closeds B := ⟨_, hc m⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Zc
  let i := I.subschemeι
  have hi : Set.range i = {b | m ≤ δ b} := ReducedSubscheme.range_subschemeι_vanishingIdeal Zc
  let O : B.Opens := ⟨_, (hc (m + 1)).isOpen_compl⟩
  let V : I.subscheme.Opens := i ⁻¹ᵁ O
  have hV : Set.range (V.ι ≫ i) = deltaStratum (A := B) δ m := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, hs]
    change i '' (i ⁻¹' (O : Set B)) = _
    rw [Set.image_preimage_eq_range_inter, hi]
    rfl
  refine ⟨I.subscheme, i, V, ReducedSubscheme.isReduced_vanishingIdeal_subscheme Zc,
    inferInstance, hi, hV, ?_⟩
  intro T _ g _
  constructor
  · intro hg
    have hr : Set.range g ⊆ (Zc : Set B) := by
      rintro _ ⟨t, rfl⟩
      show m ≤ δ (g t)
      rw [hg t]
    obtain ⟨g', hg'⟩ := ReducedSubscheme.exists_lift_vanishingIdeal g Zc hr
    have hr' : Set.range g' ⊆ Set.range V.ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      show i (g' t) ∈ (O : Set B)
      rw [← Scheme.Hom.comp_apply, hg']
      show ¬ m + 1 ≤ δ (g t)
      rw [hg t]
      omega
    refine ⟨IsOpenImmersion.lift V.ι g' hr', ?_, ?_⟩
    · dsimp only
      rw [IsOpenImmersion.lift_fac_assoc, hg']
    · intro h hh
      rw [← cancel_mono V.ι, IsOpenImmersion.lift_fac]
      rw [← cancel_mono i, Category.assoc, hh, hg']
  · rintro ⟨h, hh, -⟩ t
    have ht : g t ∈ Set.range (V.ι ≫ i) := ⟨h t, by simp only [← hh, Scheme.Hom.comp_apply]⟩
    rw [hV] at ht
    exact ht

/-- Ngô, Lemme 5.6.1, for the split cameral family when `D` acts freely on the geometric
points of the splitting cover: extension invariance, and constancy of the defect on each
stratum of a radicial stratification of a pullback of a universal normalization space
along an arbitrary map to the regular base. -/
theorem cameralDelta_free_strata (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (hX : StacksIsProjective X.hom)
    (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
    (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (G : GroupScheme X.left) [IsFinite G.X.hom] [Etale G.X.hom]
    (ρ : SchemeAction G T) (hπ : ρ.IsInvariant π) (a : Parameter X C A)
    (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D] (φ : D →* MulAut W)
    (P : Over X.left) [IsFinite P.hom] [Etale P.hom] (F : DeckSections P G φ)
    (L : Type z) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L)) (hW : (Nat.card W : k) ≠ 0)
    (hD : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (CommRingCat.of Ω) ⟶ P.left)
      (d : D), q ≫ (F.deck d).asIso.hom.left = q → d = 1) :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let U := regularBase X rs a
    let Δ := cameralDelta X rs a ρ π hπ P F κ
    DeltaExtensionInvariant U.left Δ ∧
      ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
        (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
        ∀ (B : Scheme.{u}) (r : B ⟶ U.left) (S : RadicialStratification (pullback.snd p r))
          (i : S.strata.Index), ∃ d : ℕ, ∀ b : B, S.strata.label b = i →
            deltaAtPoint U.left Δ (r b) = d := by
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let U := regularBase X rs a
  let y := (splitCameralFamily X rs a π P).hom
  let σ := splitCameralFamilyAction X rs a ρ π hπ P F
  rcases splitCameralFamily_geometry k X hX A T C π rs G ρ hπ a W D φ P F with hp | ⟨hy, hN⟩
  · have : IsEmpty (splitCameralFamily X rs a π P).left :=
      Function.isEmpty (splitCameralSnd X P π (regularParameter X rs a) ≫
        pullback.fst P.hom (family X U).hom)
    have hd (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ U.left) :
        cameralDelta X rs a ρ π hπ P F κ K b = 0 :=
      fibrewiseNormalizationDefect_of_isEmpty y σ κ K b
    exact ⟨fun _ _ _ _ _ _ _ _ => (hd _ _).trans (hd _ _).symm,
      fun _ _ _ _ _ _ _ _ => ⟨0, fun _ _ => hd _ _⟩⟩
  · obtain ⟨he, hs⟩ := Langlands.Ngo.defect_on_strata_free U.hom y σ κ hW hy
      (fun K _ _ b q g hg => splitCameralFamilyAction_stabilizer X rs a ρ π hπ P F hD K b q g hg)
    exact ⟨he, fun N p M hM B r S i => hs N p (fun B c => hN B (c ≫ p) (hM.1 B c).choose)
      B r S i⟩

/-- The target statement, given the specialization of the fibrewise defect. -/
theorem cameralDeltaLoci_of_specialization
    (hsp : FibrewiseDefectSpecializationStatement.{u, max v w, z}) :
    CameralDeltaLociStatement.{u, v, w, z} := by
  intro k _ X _ _ hX A _ _ T C π _ _ _ rs _ G _ _ ρ hπ a W _ _ D _ _ φ P _ _ _ F L _ _ _ κ hW hD
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro U Δ δ
  obtain ⟨he, hs⟩ := cameralDelta_free_strata k X hX A T C π rs G ρ hπ a W D φ P F L κ hW hD
  let c := regularParameter X rs a
  have : Finite (SemidirectProduct W D φ) :=
    Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
  have : AlgebraicGeometry.IsNoetherian A.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom
      __ := QuasiCompact.compactSpace_of_compactSpace A.hom }
  have : AlgebraicGeometry.IsNoetherian U.left := by
    change AlgebraicGeometry.IsNoetherian (genericallyRegular X rs a).toScheme
    exact { toIsLocallyNoetherian := inferInstance
            toCompactSpace := isCompact_iff_compactSpace.mp
              (TopologicalSpace.NoetherianSpace.isCompact (genericallyRegular X rs a : Set A.left)) }
  have : IsFinite (splittingCover X P U).hom :=
    inferInstanceAs (IsFinite (pullback.snd P.hom (family X U).hom))
  have : Surjective (splittingCover X P U).hom :=
    inferInstanceAs (Surjective (pullback.snd P.hom (family X U).hom))
  have : Surjective (splitCameralFst X P π c) := by unfold splitCameralFst; infer_instance
  have : IsFinite (splitCameralFst X P π c) := by unfold splitCameralFst; infer_instance
  have hcover := (cameralCover_isGenericallyEtaleCurveCover X hX π rs c
    (genericallyRegular_regularParameter X rs a)).of_finite_etale (splitCameralFst X P π c)
  have hds := (hsp U.left _ _ (splitCameralCover X P π c).hom (projection X U) hcover _
    (splitCameralAction X c π F ρ hπ) L κ).2
  have key : ∀ (B : Scheme.{u}) (r : B ⟶ U.left) (N : Scheme.{u}) (p : N ⟶ U.left)
      (M : CameralNormalization X c ρ π hπ p), M.IsUniversal →
      ∀ S : RadicialStratification (pullback.snd p r),
        ∃ d : S.strata.Index → ℕ, Antitone d ∧ (∀ b, δ (r b) = d (S.strata.label b)) ∧
          ∀ m : ℕ, IsClosed {b | m ≤ δ (r b)} := by
    intro B r N p M hM S
    choose d hd using hs N p M hM B r S
    have hval (b : B) : δ (r b) = d (S.strata.label b) := hd _ b rfl
    have hout := hds B r S.strata d (by
      intro K _ _ v
      rw [← hval]
      exact deltaAtPoint_closedPoint Δ he K (v ≫ r))
    refine ⟨d, hout.1, hval, fun m => ?_⟩
    simp_rw [hval]
    exact (hout.2 m).1
  obtain ⟨-, N, p, M, hM, -, hft, hqc, -, -, hbij⟩ :=
    cameralNormalizationRepresentability k X hX A T C π rs G ρ hπ a
  have hsnd : pullback.snd p (𝟙 U.left) = pullback.fst p (𝟙 U.left) ≫ p := by
    rw [pullback.condition, Category.comp_id]
  have : LocallyOfFiniteType (pullback.snd p (𝟙 U.left)) := by rw [hsnd]; infer_instance
  have : QuasiCompact (pullback.snd p (𝟙 U.left)) := by rw [hsnd]; infer_instance
  have hbij' : BijectiveOnGeometricPoints (pullback.snd p (𝟙 U.left)) := by
    intro K _ _
    have hiso : Function.Bijective
        (fun x : Spec (CommRingCat.of K) ⟶ pullback p (𝟙 U.left) => x ≫ pullback.fst p _) :=
      ⟨fun x y h => by simpa using congrArg (· ≫ inv (pullback.fst p (𝟙 U.left))) h,
        fun t => ⟨t ≫ inv (pullback.fst p (𝟙 U.left)), by simp⟩⟩
    have := (hbij K).comp hiso
    simpa only [hsnd, Function.comp_def, Category.assoc] using this
  obtain ⟨-, -, -, ⟨S⟩⟩ := radicialStratification _ _ (pullback.snd p (𝟙 U.left)) hbij'
  obtain ⟨d, -, hval, hcl⟩ := key U.left (𝟙 _) N p M hM S
  have hfin : (Set.range δ).Finite :=
    (Set.finite_range d).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, (hval t).symm⟩)
  have hc : ∀ m : ℕ, IsClosed {t | m ≤ δ t} := hcl
  refine ⟨he, fun B r => ⟨hasDeltaLoci_of_isClosed _
    (hfin.subset (by rintro _ ⟨b, rfl⟩; exact ⟨r b, rfl⟩))
    (fun m => (hc m).preimage r.continuous), fun N p M hM S => ?_⟩⟩
  obtain ⟨d, hd, hv, -⟩ := key B r N p M hM S
  exact ⟨d, hd, hv⟩

/-- Ngô, §§5.6.1–2 and 5.6.5–6: reduced loci of constant cameral defect on the generically
regular base and along every map to it, and decrease of the defect along every radicial
stratification of a pulled-back universal normalization space. -/
theorem cameralDeltaLoci : CameralDeltaLociStatement.{u, v, w, z} :=
  cameralDeltaLoci_of_specialization fibrewiseDefectSpecialization

end Langlands.Ngo.Hitchin
