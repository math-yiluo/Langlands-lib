import Langlands.AlgebraicGeometry.EquivariantNormalization
import Langlands.AlgebraicGeometry.ClosedEqualizerFamily
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic

/-! # Equivariant simultaneous normalizations on the closed fixed locus -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry

namespace EquivariantNormalizationProof

variable {Y A B S T : Scheme.{u}} {y : Y ⟶ A} {p : B ⟶ A} {a : S ⟶ A} {b : T ⟶ A}
  {U : NormalizationFamily y p} {W : Type v} [Group W] {ρ : W →* Aut (Over.mk y)}

/-- Changing the target by an automorphism over the base preserves the single
open that witnesses simultaneous normalization, after transporting that open. -/
private theorem postcompose {Z : Scheme.{u}} {ξ : Z ⟶ Y}
    (h : IsSimultaneousNormalization y ξ) (e : Y ⟶ Y) [IsIso e] (he : e ≫ y = y) :
    IsSimultaneousNormalization y (ξ ≫ e) := by
  obtain ⟨hξ, hb, hp, hs, V, hV, hd⟩ := h
  refine ⟨inferInstance, hb.comp (isBirational_of_iso (asIso e)),
    by rwa [Category.assoc, he], by rwa [Category.assoc, he], inv e ⁻¹ᵁ V, ?_, ?_⟩
  · rw [morphismRestrict_comp]
    have hr : IsIso (ξ ∣_ e ⁻¹ᵁ (inv e ⁻¹ᵁ V)) := by
      rw [← Scheme.Hom.comp_preimage e (inv e) V, IsIso.hom_inv_id, Scheme.Hom.id_preimage]
      exact hV
    exact IsIso.comp_isIso' hr (inferInstance : IsIso (e ∣_ inv e ⁻¹ᵁ V))
  · intro s
    have hi : inv e ≫ y = y := by rw [IsIso.inv_comp_eq, he]
    let d := pullback.map y (A.fromSpecResidueField s) y (A.fromSpecResidueField s)
      (inv e) (𝟙 _) (𝟙 _) (by simp [hi]) (by simp)
    have hdι : d ≫ y.fiberι s = y.fiberι s ≫ inv e := pullback.lift_fst _ _ _
    have hopen : IsOpenMap d := d.homeomorph.isOpenMap
    apply ((hd s).preimage hopen).mono
    intro x hx
    change (d ≫ y.fiberι s) x ∈ V at hx
    rw [hdι] at hx
    exact hx

/-- Classify the transform of an arbitrary test family, keeping its source
scheme and the projection to its test scheme unchanged. -/
private theorem classify (hU : U.IsUniversal) (M : NormalizationFamily y a)
    (σ : Aut (Over.mk y)) :
    ∃! q : (S ⟶ B) × (M.Z ⟶ U.Z), q.1 ≫ p = a ∧
      q.2 ≫ U.toFamily = M.toFamily ≫ σ.asIso.hom.left ∧
      IsPullback q.2 M.proj U.proj q.1 := by
  have hσ : σ.asIso.hom.left ≫ y = y := Over.w _
  let e := pullback.map y a y a σ.asIso.hom.left (𝟙 S) (𝟙 A) (by simp [hσ]) (by simp)
  have he : e ≫ pullback.snd y a = pullback.snd y a := by simp [e, pullback.map]
  let M' : NormalizationFamily y a := ⟨M.Z, M.ξ ≫ e, postcompose M.normalization e he⟩
  have hproj : M'.proj = M.proj := by
    change (M.ξ ≫ e) ≫ pullback.snd y a = M.ξ ≫ pullback.snd y a
    rw [Category.assoc, he]
  have hfam : M'.toFamily = M.toFamily ≫ σ.asIso.hom.left := by
    change (M.ξ ≫ e) ≫ pullback.fst y a = (M.ξ ≫ pullback.fst y a) ≫ σ.asIso.hom.left
    simp [e, pullback.map]
  simpa only [NormalizationFamily.IsCartesian, hproj, hfam] using hU.2 S a M'

/-- The simultaneous equalizer in the slice represents the fixed condition
on maps of schemes. -/
private theorem fixedLocus [IsSeparated p] {J : Type v} (τ : J → (B ⟶ B))
    (hτ : ∀ j, τ j ≫ p = p) :
    ∃ (E : Scheme.{u}) (i : E ⟶ B), IsClosedImmersion i ∧ (∀ j, i ≫ τ j = i) ∧
      ∀ (R : Scheme.{u}) (t : R ⟶ B), (∀ j, t ≫ τ j = t) → ∃ r : R ⟶ E, r ≫ i = t := by
  let f : J → (Over.mk p ⟶ Over.mk p) := fun j ↦ Over.homMk (τ j) (hτ j)
  let g : J → (Over.mk p ⟶ Over.mk p) := fun _ ↦ 𝟙 _
  have : IsSeparated (Over.mk p).hom := ‹IsSeparated p›
  refine ⟨_, (simultaneousEqualizerι f g).left, inferInstance, ?_, ?_⟩
  · intro j
    have h := simultaneousEqualizer_condition f g j
    rw [show g j = 𝟙 _ from rfl, Category.comp_id] at h
    exact congrArg (fun k ↦ k.left) h
  · intro R t ht
    let a : Over.mk (t ≫ p) ⟶ Over.mk p := Over.homMk t rfl
    have ha (j : J) : a ≫ f j = a ≫ g j := by
      rw [show g j = 𝟙 _ from rfl, Category.comp_id]
      exact Over.OverMorphism.ext (ht j)
    exact ⟨(simultaneousEqualizerLift f g a ha).left,
      congrArg (fun k ↦ k.left) (simultaneousEqualizerLift_ι f g a ha)⟩

variable {τ : W → (B ⟶ B)} {g : W → (U.Z ⟶ U.Z)}

variable (hU : U.IsUniversal)
    (hg : ∀ w, τ w ≫ p = p ∧ g w ≫ U.toFamily = U.toFamily ≫ (ρ w).asIso.hom.left ∧
      IsPullback (g w) U.proj U.proj (τ w))

include hU hg

/-- The classifying comparisons on the universal curve obey the group law
because the composites classify the same transforms. -/
private theorem actionLaws :
    g 1 = 𝟙 _ ∧ ∀ w z, g (w * z) = g z ≫ g w := by
  constructor
  · have h : (τ 1, g 1) = (𝟙 B, 𝟙 U.Z) := by
      refine (classify hU U (ρ 1)).unique (hg 1) ⟨Category.id_comp _, ?_, .of_id_fst⟩
      rw [map_one]
      change 𝟙 _ ≫ U.toFamily = U.toFamily ≫ 𝟙 _
      simp
    exact congrArg Prod.snd h
  · intro w z
    have h : (τ (w * z), g (w * z)) = (τ z ≫ τ w, g z ≫ g w) := by
      refine (classify hU U (ρ (w * z))).unique (hg _) ⟨?_, ?_,
        (hg z).2.2.paste_horiz (hg w).2.2⟩
      · exact (Category.assoc _ _ _).trans (by rw [(hg w).1, (hg z).1])
      · rw [map_mul]
        change (g z ≫ g w) ≫ U.toFamily =
          U.toFamily ≫ (ρ z).asIso.hom.left ≫ (ρ w).asIso.hom.left
        rw [Category.assoc, (hg w).2.1, ← Category.assoc, (hg z).2.1, Category.assoc]
    exact congrArg Prod.snd h

/-- Both routes from an equivariant test family classify its transform.
The two coordinates of uniqueness give fixedness and intertwining. -/
private theorem comparison
    {M : EquivariantNormalizationFamily ρ a} {t : S ⟶ B} {f : M.family.Z ⟶ U.Z}
    (hf : M.family.IsCartesian U t f) (w : W) :
    t ≫ τ w = t ∧ (M.action w).asIso.hom.left ≫ f = f ≫ g w := by
  let d := (M.action w).asIso.hom.left
  have hd : IsPullback d M.family.proj M.family.proj (𝟙 S) := by
    apply IsPullback.of_horiz_isIso
    refine ⟨?_⟩
    rw [Category.comp_id]
    exact Over.w _
  have h : (t ≫ τ w, f ≫ g w) = (t, d ≫ f) := by
    refine (classify hU M.family (ρ w)).unique
      ⟨?_, ?_, hf.2.2.paste_horiz (hg w).2.2⟩ ⟨hf.1, ?_, ?_⟩
    · change (t ≫ τ w) ≫ p = a
      rw [Category.assoc, (hg w).1, hf.1]
    · change (f ≫ g w) ≫ U.toFamily = _
      rw [Category.assoc, (hg w).2.1, ← Category.assoc, hf.2.1]
    · change (d ≫ f) ≫ U.toFamily = _
      rw [Category.assoc, hf.2.1]
      exact M.equivariant w
    · simpa only [Category.id_comp] using hd.paste_horiz hf.2.2
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h.symm⟩

/-- On a fixed parameter map the universal cartesian square lifts each
comparison to an endomorphism over the test scheme. -/
private theorem overFixed (a : S ⟶ A) (t : S ⟶ B) (ht : t ≫ p = a)
    (hfix : ∀ w, t ≫ τ w = t) :
    ∃ (M : EquivariantNormalizationFamily ρ a) (f : M.family.Z ⟶ U.Z),
      M.family.IsCartesian U t f := by
  subst a
  obtain ⟨M, f, hf⟩ := hU.1 S t
  have sq := hf.2.2
  obtain ⟨g1, gmul⟩ := actionLaws hU hg
  have hc (w : W) : (f ≫ g w) ≫ U.proj = M.proj ≫ t := by
    rw [Category.assoc, (hg w).2.2.w, ← Category.assoc, sq.w, Category.assoc, hfix]
  let d (w : W) := sq.lift (f ≫ g w) M.proj (hc w)
  have df (w : W) : d w ≫ f = f ≫ g w := sq.lift_fst _ _ _
  have dp (w : W) : d w ≫ M.proj = M.proj := sq.lift_snd _ _ _
  let φ : W →* End (Over.mk M.proj) :=
    { toFun := fun w ↦ .of (Over.homMk (d w) (dp w))
      map_one' := by
        apply End.ext
        apply Over.OverMorphism.ext
        change d 1 = 𝟙 _
        exact sq.hom_ext (by rw [df, g1, Category.comp_id, Category.id_comp])
          (by rw [dp, Category.id_comp])
      map_mul' := by
        intro w z
        apply End.ext
        apply Over.OverMorphism.ext
        change d (w * z) = d z ≫ d w
        apply sq.hom_ext
        · rw [df, gmul, Category.assoc, df, ← Category.assoc (d z), df, Category.assoc]
        · rw [dp, Category.assoc, dp, dp] }
  let α := (Aut.unitsEndEquivAut (Over.mk M.proj)).toMonoidHom.comp φ.toHomUnits
  have heq (w : W) : (α w).asIso.hom.left ≫ M.toFamily =
      M.toFamily ≫ (ρ w).asIso.hom.left := by
    change d w ≫ M.toFamily = _
    rw [← hf.2.1, ← Category.assoc, df, Category.assoc, (hg w).2.1, Category.assoc]
  exact ⟨⟨M, α, heq⟩, f, hf⟩

/-- Factor a cartesian comparison through the pullback along a monomorphism.
The two intertwining identities after composition with `n` suffice. -/
private theorem factor {i : T ⟶ B} [Mono i]
    {N : EquivariantNormalizationFamily ρ b} {n : N.family.Z ⟶ U.Z}
    (hn : N.family.IsCartesian U i n) {M : EquivariantNormalizationFamily ρ a}
    {r : S ⟶ T} {f : M.family.Z ⟶ U.Z} (hf : M.family.IsCartesian U (r ≫ i) f) :
    ∃ k : M.family.Z ⟶ N.family.Z, M.IsCartesian N r k ∧ k ≫ n = f := by
  have hn' := hn.2.2
  have hc : f ≫ U.proj = (M.family.proj ≫ r) ≫ i :=
    hf.2.2.w.trans (Category.assoc _ _ _).symm
  let k := hn'.lift f (M.family.proj ≫ r) hc
  have hk : k ≫ n = f := hn'.lift_fst _ _ _
  refine ⟨k, ⟨⟨?_, ?_, hf.2.2.of_right' hn'⟩, ?_⟩, hk⟩
  · rw [← hn.1, ← Category.assoc, hf.1]
  · rw [← hn.2.1, ← Category.assoc, hk, hf.2.1]
  · intro w
    have : Mono n := hn'.mono_fst_of_mono
    rw [← cancel_mono n, Category.assoc, hk, Category.assoc,
      (comparison hU hg hn w).2, ← Category.assoc k, hk, (comparison hU hg hf w).2]

/-- An equivariant pullback to the common fixed locus is universal. -/
private theorem universal {i : T ⟶ B} [Mono i]
    (hi : ∀ w, i ≫ τ w = i)
    (hlift : ∀ (R : Scheme.{u}) (t : R ⟶ B), (∀ w, t ≫ τ w = t) → ∃ r : R ⟶ T, r ≫ i = t)
    {N : EquivariantNormalizationFamily ρ b} {n : N.family.Z ⟶ U.Z}
    (hn : N.family.IsCartesian U i n) : N.IsUniversal := by
  constructor
  · intro R r
    have hfix (w : W) : (r ≫ i) ≫ τ w = r ≫ i := by rw [Category.assoc, hi]
    obtain ⟨M, f, hf⟩ := overFixed hU hg (r ≫ b) (r ≫ i) (by rw [Category.assoc, hn.1]) hfix
    obtain ⟨k, hk, _⟩ := factor hU hg hn hf
    exact ⟨M, k, hk⟩
  · intro R c M
    obtain ⟨⟨t, f⟩, hf, _⟩ := hU.2 R c M.family
    change M.family.IsCartesian U t f at hf
    obtain ⟨r, hr⟩ := hlift R t (fun w ↦ (comparison hU hg hf w).1)
    subst t
    obtain ⟨k, hk, hkn⟩ := factor hU hg hn hf
    refine ⟨(r, k), hk, ?_⟩
    rintro ⟨s, l⟩ hl
    change M.IsCartesian N s l at hl
    have h : (s ≫ i, l ≫ n) = (r ≫ i, f) := by
      refine (hU.2 R c M.family).unique ⟨?_, ?_, hl.1.2.2.paste_horiz hn.2.2⟩ hf
      · change (s ≫ i) ≫ p = c
        rw [Category.assoc, hn.1, hl.1.1]
      · change (l ≫ n) ≫ U.toFamily = _
        rw [Category.assoc, hn.2.1, hl.1.2.1]
    have : Mono n := hn.2.2.mono_fst_of_mono
    exact Prod.ext ((cancel_mono i).mp (congrArg Prod.fst h))
      ((cancel_mono n).mp ((congrArg Prod.snd h).trans hkn.symm))

end EquivariantNormalizationProof

open EquivariantNormalizationProof in
/-- The common fixed locus in the underlying moduli scheme represents
equivariant simultaneous normalizations, with the pulled-back universal family. -/
theorem equivariantNormalization : EquivariantNormalizationStatement.{u, v} := by
  intro Y A B y p _ U W _ _ ρ hU
  choose q hq using fun w : W ↦ (classify hU U (ρ w)).exists
  let τ (w : W) := (q w).1
  obtain ⟨E, i, hi, hfix, hlift⟩ := fixedLocus (p := p) τ (fun w ↦ (hq w).1)
  obtain ⟨N, n, hn⟩ := overFixed hU hq (i ≫ p) i rfl hfix
  exact ⟨E, i, N, hi, universal hU hq hfix hlift hn, n, hn⟩

end Langlands.AlgebraicGeometry
