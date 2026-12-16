import Langlands.AlgebraicGeometry.NormalizationGeometricPoints
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
import WeilConjectures.AlgebraicGeometry.Regular
import WeilConjectures.AlgebraicGeometry.DenseCompactification
import WeilConjectures.AlgebraicGeometry.Curve.GenericModelAux
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Geometric points of the two normalization spaces -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u v

namespace Langlands.AlgebraicGeometry
namespace NormalizationGeometricPoints

variable {K : Type u} [Field K] {X Z : Scheme.{u}}

private theorem fibreIso (q : X ⟶ Spec (.of K)) (s : Spec (.of K)) : IsIso (q.fiberι s) := by
  have := isIso_fromSpecResidueField_of_field K s
  change IsIso (pullback.fst q ((Spec (.of K)).fromSpecResidueField s))
  infer_instance

private theorem curve (q : X ⟶ Spec (.of K)) (hq : IsReducedCurveFamily q) :
    IsReduced X ∧ topologicalKrullDim X ≤ 1 := by
  let s := genericPoint (Spec (.of K))
  have := fibreIso q s
  obtain ⟨hr, hd⟩ := hq.2.2 s
  refine ⟨isReduced_of_isOpenImmersion (inv (q.fiberι s)), ?_⟩
  exact (inv (q.fiberι s)).topologicalKrullDim_le_of_locallyQuasiFinite.trans_eq hd

private theorem components (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (U : X.Opens) (_ : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  have : Finite (irreducibleComponents X) := finite_irreducibleComponents_of_isNoetherian
  exact @Set.toFinite _ _ (finite_irreducibleComponents_opens U)

private theorem denseOpen [AlgebraicGeometry.IsNoetherian X] [IsReduced X]
    (ξ : Z ⟶ X) [IsProper ξ] (hξ : IsBirational ξ) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ Dense (ξ ⁻¹' (U : Set X)) ∧ IsIso (ξ ∣_ U) := by
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_locallyOfFiniteType ξ
  have : Finite (irreducibleComponents X) := finite_irreducibleComponents_of_isNoetherian
  have : Finite (irreducibleComponents Z) := finite_irreducibleComponents_of_isNoetherian
  obtain ⟨U, hd, hi⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational ξ hξ
    (.inl inferInstance) (.inl ⟨inferInstance, inferInstance⟩)
  refine ⟨U, hd, (dense_iff_closure_eq.mpr (genericPoints.closure (α := Z))).mono ?_, hi⟩
  exact fun _ hz => scheme_genericPoints_mem_dense_open X U.isOpen hd (hξ.bijOn.mapsTo hz)

private theorem finiteAndNormal {q : X ⟶ Spec (.of K)} (hq : IsReducedCurveFamily q)
    {ξ : Z ⟶ X} (hξ : IsSimultaneousNormalization q ξ) : IsCurveNormalization ξ := by
  have := hq.1.isProper
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType q
  obtain ⟨hr, hd⟩ := curve q hq
  obtain ⟨hp, hb, hc, hs, -⟩ := hξ
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_locallyOfFiniteType ξ
  obtain ⟨U, hu, hv, hi⟩ := denseOpen ξ hb
  have hdim : topologicalKrullDim Z ≤ 1 := calc
    _ ≤ topologicalKrullDim (ξ ⁻¹ᵁ U) := topologicalKrullDim_le_of_dense (ξ ≫ q) _ hv
    _ ≤ topologicalKrullDim U := (ξ ∣_ U).topologicalKrullDim_le_of_locallyQuasiFinite
    _ ≤ topologicalKrullDim X := U.ι.topologicalKrullDim_le_of_locallyQuasiFinite
    _ ≤ 1 := hd
  have : LocallyQuasiFinite ξ := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton ξ fun x => ?_
    by_cases hx : x ∈ U
    · exact ξ.finite_preimage_singleton_of_isFinite_morphismRestrict hx
    · refine (finite_compl_of_dense_of_topologicalKrullDim_le_one hdim hv
        (ξ ⁻¹ᵁ U).isOpen).subset ?_
      intro z hz hzU
      exact hx ((show ξ z = x from hz) ▸ (show ξ z ∈ U from hzU))
  have : IsRegular Z := IsRegular.of_smooth (ξ ≫ q)
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite ξ,
    ⟨fun _ => inferInstance, IsRegular.isIntegrallyClosed_stalk⟩, U, hu, hv, hi⟩

private theorem existsNormalization [IsAlgClosed K] {q : X ⟶ Spec (.of K)}
    (hq : IsReducedCurveFamily q) : ∃ (Z : Scheme.{u}) (ξ : Z ⟶ X),
      IsSimultaneousNormalization q ξ := by
  have := hq.1.isProper
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType q
  obtain ⟨hr, hd⟩ := curve q hq
  let Z := X.normalizationScheme (components X)
  let ξ : Z ⟶ X := X.stacksNormalization (components X)
  have : IsFinite ξ := Scheme.isFinite_normalization
    (isNagataScheme_of_locallyOfFiniteType_over_field K q) (components X)
  have hb : IsBirational ξ := X.isBirational_normalization (components X)
  have hn : IsNormal Z := X.isNormal_normalizationScheme (components X)
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_locallyOfFiniteType ξ
  have : IsRegular Z := IsRegular.of_isIntegrallyClosed_stalk
    (fun z => ⟨hn.stalk_isDomain z, hn.stalk_normal z⟩)
    (ξ.topologicalKrullDim_le_of_locallyQuasiFinite.trans hd)
  obtain ⟨U, hu, -, hi⟩ := denseOpen ξ hb
  refine ⟨Z, ξ, inferInstance, hb, inferInstance, smooth_of_isRegular _, U, hi, fun s => ?_⟩
  have := fibreIso q s
  exact hu.preimage (q.fiberι s).isOpenEmbedding.isOpenMap

/- Lift a target automorphism between two normalizations. The identity gives
comparison over the target. -/
private theorem uniqueLift {q : X ⟶ Spec (.of K)} (hq : IsReducedCurveFamily q)
    {Z' : Scheme.{u}} {ξ : Z ⟶ X} {ξ' : Z' ⟶ X}
    (h : IsSimultaneousNormalization q ξ) (h' : IsSimultaneousNormalization q ξ')
    (b : X ≅ X) : ∃! f : Z ⟶ Z', f ≫ ξ' = ξ ≫ b.hom := by
  have := hq.1.isProper
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType q
  have : IsNormal Z := (finiteAndNormal hq h).2.1
  obtain ⟨hf, hn, -⟩ := finiteAndNormal hq h'
  have : AlgebraicGeometry.IsNoetherian Z' := isNoetherian_of_locallyOfFiniteType ξ'
  obtain ⟨e, he⟩ := Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational
    (components X) ξ'
    (fun U hU => components Z' (ξ' ⁻¹ᵁ U) (ξ'.isCompact_preimage hU))
    (fun U _ => h'.2.1.morphismRestrict U)
  have hg : ∀ η : genericPoints Z, (ξ ≫ b.hom) η.1 ∈ genericPoints X :=
    fun η => b.hom.homeomorph.mem_genericPoints (h.2.1.bijOn.mapsTo η.2)
  obtain ⟨g, hgf, hgu⟩ := Scheme.existsUnique_lift_normalization (components X) (ξ ≫ b.hom) hg
  refine ⟨g ≫ e.inv, ?_, fun f hf => ?_⟩
  · dsimp only
    rw [← he, Category.assoc, e.inv_hom_id_assoc, hgf]
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    apply hgu
    dsimp only at hf ⊢
    rw [Category.assoc, he, hf]

private theorem compareIso {q : X ⟶ Spec (.of K)} (hq : IsReducedCurveFamily q)
    {Z' : Scheme.{u}} {ξ : Z ⟶ X} {ξ' : Z' ⟶ X}
    (h : IsSimultaneousNormalization q ξ) (h' : IsSimultaneousNormalization q ξ')
    (b : X ≅ X) : ∃ e : Z ≅ Z', e.hom ≫ ξ' = ξ ≫ b.hom := by
  obtain ⟨f, hf, -⟩ := uniqueLift hq h h' b
  obtain ⟨g, hg, -⟩ := uniqueLift hq h' h b.symm
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (uniqueLift hq h h (Iso.refl _)).unique
    · rw [Category.assoc, hg, ← Category.assoc, hf]
      simp
    · simp
  · apply (uniqueLift hq h' h' (Iso.refl _)).unique
    · rw [Category.assoc, hf, ← Category.assoc, hg]
      simp
    · simp

variable {Y A B : Scheme.{u}} {y : Y ⟶ A} {a : Spec (.of K) ⟶ A} {p : B ⟶ A}

private theorem compareFamily (ha : IsReducedCurveFamily (pullback.snd y a))
    (M N : NormalizationFamily y a) : ∃ e : M.Z ≅ N.Z, e.hom ≫ N.ξ = M.ξ := by
  simpa using compareIso ha M.normalization N.normalization (Iso.refl _)

private theorem twistedComparison (ha : IsReducedCurveFamily (pullback.snd y a))
    (M N : NormalizationFamily y a) (b : Aut (Over.mk y)) :
    ∃ e : M.Z ≅ N.Z, e.hom ≫ N.proj = M.proj ∧
      e.hom ≫ N.toFamily = M.toFamily ≫ b.asIso.hom.left ∧
      ∀ f : M.Z ⟶ N.Z, f ≫ N.proj = M.proj →
        f ≫ N.toFamily = M.toFamily ≫ b.asIso.hom.left → f = e.hom := by
  let c : pullback y a ≅ pullback y a :=
    (Over.forget _).mapIso ((Over.pullback a).mapIso b.asIso)
  have hc : c.hom ≫ pullback.fst y a = pullback.fst y a ≫ b.asIso.hom.left := by
    change ((Over.pullback a).map b.asIso.hom).left ≫ _ = _
    exact pullback.lift_fst (pullback.fst y a ≫ b.asIso.hom.left) (pullback.snd y a)
      (by rw [Category.assoc, Over.w]; exact pullback.condition)
  have hd : c.hom ≫ pullback.snd y a = pullback.snd y a :=
    Over.w ((Over.pullback a).map b.asIso.hom)
  obtain ⟨e, hf⟩ := compareIso ha M.normalization N.normalization c
  refine ⟨e, ?_, ?_, ?_⟩
  · unfold NormalizationFamily.proj
    rw [← Category.assoc, hf, Category.assoc, hd]
  · unfold NormalizationFamily.toFamily
    rw [← Category.assoc, hf, Category.assoc, hc, Category.assoc]
  · intro g hgp hgf
    refine (uniqueLift ha M.normalization N.normalization c).unique ?_ hf
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hc, ← Category.assoc M.ξ]
      exact hgf
    · rw [Category.assoc, Category.assoc, hd]
      exact hgp

private theorem uniqueAutomorphism (ha : IsReducedCurveFamily (pullback.snd y a))
    (M : NormalizationFamily y a) (b : Aut (Over.mk y)) :
    ∃! e : Aut (Over.mk M.proj),
      e.asIso.hom.left ≫ M.toFamily = M.toFamily ≫ b.asIso.hom.left := by
  obtain ⟨e, hp, hf, hu⟩ := twistedComparison ha M M b
  refine ⟨Aut.of (Over.isoMk e hp), hf, fun d hd => ?_⟩
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact hu _ (Over.w d.asIso.hom) hd

variable {W : Type v} [Group W] {ρ : W →* Aut (Over.mk y)}

private theorem liftAction (ha : IsReducedCurveFamily (pullback.snd y a))
    (M : NormalizationFamily y a) (ρ : W →* Aut (Over.mk y)) :
    Nonempty (EquivariantNormalizationFamily ρ a) := by
  choose e he using fun w : W => (uniqueAutomorphism ha M (ρ w)).exists
  refine ⟨⟨M, ⟨⟨e, ?_⟩, ?_⟩, he⟩⟩
  · apply (uniqueAutomorphism ha M (ρ 1)).unique (he 1)
    simp
  · intro w v
    apply (uniqueAutomorphism ha M (ρ (w * v))).unique (he (w * v))
    simp only [map_mul, Aut.mul_asIso, Iso.trans_hom, Over.comp_left]
    rw [Category.assoc, he, ← Category.assoc, he, Category.assoc]

private theorem intertwines (ha : IsReducedCurveFamily (pullback.snd y a))
    (M N : EquivariantNormalizationFamily ρ a) (e : M.family.Z ≅ N.family.Z)
    (h : e.hom ≫ N.family.ξ = M.family.ξ) (w : W) :
    (M.action w).asIso.hom.left ≫ e.hom = e.hom ≫ (N.action w).asIso.hom.left := by
  have hep : e.hom ≫ N.family.proj = M.family.proj := by
    rw [NormalizationFamily.proj, ← Category.assoc, h]
    rfl
  have hef : e.hom ≫ N.family.toFamily = M.family.toFamily := by
    rw [NormalizationFamily.toFamily, ← Category.assoc, h]
    rfl
  obtain ⟨d, -, -, hu⟩ := twistedComparison ha M.family N.family (ρ w)
  refine (hu _ ?_ ?_).trans (hu _ ?_ ?_).symm
  · rw [Category.assoc, hep]
    exact Over.w (M.action w).asIso.hom
  · rw [Category.assoc, hef, M.equivariant]
  · have hnp : (N.action w).asIso.hom.left ≫ N.family.proj = N.family.proj :=
      Over.w (N.action w).asIso.hom
    rw [Category.assoc, hnp, hep]
  · rw [Category.assoc, N.equivariant, ← Category.assoc, hef]

private theorem precompose {M N : NormalizationFamily y a} {U : NormalizationFamily y p}
    {r : Spec (.of K) ⟶ B} {v : N.Z ⟶ U.Z} (hv : N.IsCartesian U r v)
    (e : M.Z ≅ N.Z) (he : e.hom ≫ N.ξ = M.ξ) : M.IsCartesian U r (e.hom ≫ v) := by
  refine ⟨hv.1, ?_, ?_⟩
  · rw [Category.assoc, hv.2.1, NormalizationFamily.toFamily, ← Category.assoc, he]
    rfl
  · have hpb : IsPullback e.hom M.proj N.proj (𝟙 _) := by
      apply IsPullback.of_horiz_isIso
      constructor
      rw [Category.comp_id, NormalizationFamily.proj, ← Category.assoc, he]
      rfl
    simpa only [Category.id_comp] using hpb.paste_horiz hv.2.2

private theorem ordinaryPoint (ha : IsReducedCurveFamily (pullback.snd y a))
    (U : NormalizationFamily y p) (hU : U.IsUniversal) (M : NormalizationFamily y a) :
    ∃! r : Spec (.of K) ⟶ B, r ≫ p = a := by
  obtain ⟨⟨s, v⟩, hs, hu⟩ := hU.2 _ _ M
  refine ⟨s, hs.1, fun r hr => ?_⟩
  have h : ∃ (N : NormalizationFamily y a) (f : N.Z ⟶ U.Z), N.IsCartesian U r f := by
    subst a
    exact hU.1 _ r
  obtain ⟨N, f, hf⟩ := h
  obtain ⟨e, he⟩ := compareFamily ha M N
  exact congrArg Prod.fst (hu (r, e.hom ≫ f) (precompose hf e he))

private theorem equivariantPoint (ha : IsReducedCurveFamily (pullback.snd y a))
    (U : EquivariantNormalizationFamily ρ p) (hU : U.IsUniversal)
    (M : EquivariantNormalizationFamily ρ a) : ∃! r : Spec (.of K) ⟶ B, r ≫ p = a := by
  obtain ⟨⟨s, v⟩, hs, hu⟩ := hU.2 _ _ M
  refine ⟨s, hs.1.1, fun r hr => ?_⟩
  have h : ∃ (N : EquivariantNormalizationFamily ρ a) (f : N.family.Z ⟶ U.family.Z),
      N.IsCartesian U r f := by
    subst a
    exact hU.1 _ r
  obtain ⟨N, f, hf⟩ := h
  obtain ⟨e, he⟩ := compareFamily ha M.family N.family
  refine congrArg Prod.fst (hu (r, e.hom ≫ f) ⟨precompose hf.1 e he, fun w => ?_⟩)
  change (M.action w).asIso.hom.left ≫ e.hom ≫ f = (e.hom ≫ f) ≫ _
  rw [← Category.assoc, intertwines ha M N e he, Category.assoc, hf.2, Category.assoc]

end NormalizationGeometricPoints

open NormalizationGeometricPoints

/-- The two forgetful maps of universal families biject geometric points,
with the action on each geometric normalization determined by the target action. -/
theorem normalizationGeometricPoints : NormalizationGeometricPointsStatement.{u, v} := by
  intro Y A y hy
  have hex (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A) :
      Nonempty (NormalizationFamily y a) := by
    obtain ⟨Z, ξ, h⟩ := existsNormalization (hy K a)
    exact ⟨⟨Z, ξ, h⟩⟩
  refine ⟨fun K _ _ a => ⟨hex K a, fun M => finiteAndNormal (hy K a) M.normalization⟩,
    ?_, ?_⟩
  · intro B p U hU K _ _
    apply (Function.bijective_iff_existsUnique _).mpr
    intro a
    obtain ⟨M⟩ := hex K a
    exact ordinaryPoint (hy K a) U hU M
  · intro W _ _ ρ
    have heq (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A) :
        Nonempty (EquivariantNormalizationFamily ρ a) := by
      obtain ⟨M⟩ := hex K a
      exact liftAction (hy K a) M ρ
    refine ⟨fun K _ _ a => ⟨heq K a, intertwines (hy K a)⟩, ?_⟩
    intro B p U hU K _ _
    apply (Function.bijective_iff_existsUnique _).mpr
    intro a
    obtain ⟨M⟩ := heq K a
    exact equivariantPoint (hy K a) U hU M

end Langlands.AlgebraicGeometry
