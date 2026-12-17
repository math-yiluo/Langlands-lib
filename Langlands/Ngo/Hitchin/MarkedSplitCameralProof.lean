import Langlands.Ngo.Hitchin.MarkedSplitCameral
import Langlands.Ngo.Hitchin.CameralReducedProof

/-! # The regular mark on the split cameral family -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry

universe u v w

namespace Langlands.Ngo.Hitchin

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}

/-- Pullback preserves the geometric splitting conditions, since the adjunction on
points intertwines both deck transformations and the coordinate maps. -/
theorem DeckSections.IsSplitting.pullback {Y Y' : Scheme.{u}} {P : Over Y} {H : GroupScheme Y}
    {F : DeckSections P H φ} (hF : F.IsSplitting) (f : Y' ⟶ Y) : (F.pullback f).IsSplitting := by
  intro K _ _ z
  let e := ((Over.mapPullbackAdj f).homEquiv (Over.mk z) P).symm
  let eH := ((Over.mapPullbackAdj f).homEquiv (Over.mk z) H.X).symm
  obtain ⟨hp, hc⟩ := hF K (z ≫ f)
  constructor
  · intro p p'
    refine (existsUnique_congr fun d => ?_).mpr (hp (e p) (e p'))
    change p' = p ≫ (Over.pullback f).map (F.deck d).asIso.hom ↔ e p' = e p ≫ _
    rw [← e.injective.eq_iff]
    exact iff_of_eq (congrArg (e p' = ·)
      ((Over.mapPullbackAdj f).homEquiv_naturality_right_symm p (F.deck d).asIso.hom))
  · intro p
    have h : (fun w => p ≫ (F.pullback f).coord w) =
        eH.symm ∘ (fun w => e p ≫ F.coord w) := by
      funext w
      apply eH.injective
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact (Over.mapPullbackAdj f).homEquiv_naturality_right_symm p (F.coord w)
    rw [h]
    exact eH.symm.bijective.comp (hc (e p))

namespace MarkedSplitCameralProof

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C)
    {P : Over X.left} {H : GroupScheme X.left} (F : DeckSections P H φ)
    (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)

open SchemeAction SchemeAction.InvariantPullback
open scoped CategoryTheory.MonObj

/-- The action on the cameral cover is simply transitive on tests lying over the
regular open of the curve family. -/
theorem cameral_torsor (hρ : SimplyTransitiveOver X rs π ρ)
    (R : Over (family X A).left) (hr : Set.range R.hom ⊆ (regularOpen X rs a : Set _))
    (y y' : R ⟶ cameralCover X π a) :
    ∃! g : R ⟶ ((baseChange (family X A).hom).obj H).X, y' = (cameralAction X a ρ π hπ).act g y := by
  have proj_eq (z : R ⟶ cameralCover X π a) :
      (project π a z).left ≫ π.left = R.hom ≫ a.left := by
    change (z.left ≫ cameralLift X π a) ≫ π.left = _
    rw [Category.assoc, (cameral_isPullback X π a).w, ← Category.assoc, Over.w]
  have ht := hρ ((Over.map (family X A).hom).obj R) (project π a y) (project π a y') (by
    apply Over.OverMorphism.ext
    exact (proj_eq y).trans (proj_eq y').symm) (by
    rw [proj_eq]
    rintro _ ⟨r, rfl⟩
    exact hr ⟨r, rfl⟩)
  refine (Equiv.existsUnique_congr (baseChangePointsEquiv (family X A).hom H R).toEquiv
    (fun g => ?_)).mpr ht
  rw [eq_comm]
  change (ρ.invariantPullback π a hπ).act g y = y' ↔ _
  erw [← invariantPullback_act ρ π a hπ g y]
  exact (project_injective π a (R := R)).eq_iff.symm

/-- Over a geometric point of the regular open, use the two factors of the split
cover to recover the unique element carrying one point to the other. -/
theorem split_torsor (hρ : SimplyTransitiveOver X rs π ρ) (hF : F.IsSplitting)
    (K : Type u) [Field K] [IsAlgClosed K]
    (c d : Spec (CommRingCat.of K) ⟶ (splitCameralCover X P π a).left)
    (he : c ≫ (splitCameralCover X P π a).hom = d ≫ (splitCameralCover X P π a).hom)
    (hr : Set.range (c ≫ (splitCameralCover X P π a).hom) ⊆ (regularOpen X rs a : Set _)) :
    ∃! g : SemidirectProduct W D φ, d = c ≫ (splitCameralAction X a π F ρ hπ g).asIso.hom.left := by
  let R := Over.mk (c ≫ (splitCameralCover X P π a).hom)
  let z : R ⟶ splitCameralCover X P π a := Over.homMk c rfl
  let z' : R ⟶ splitCameralCover X P π a := Over.homMk d he.symm
  obtain ⟨hp, hc⟩ := hF.pullback (family X A).hom K R.hom
  have h := (F.pullback (family X A).hom).action_simplyTransitive (cameralAction X a ρ π hπ)
    hp hc (cameral_torsor X rs a π ρ hπ hρ R hr) z z'
  refine (existsUnique_congr fun g => ?_).mpr h
  exact ⟨fun e => Over.OverMorphism.ext e, fun e => congrArg (fun f => f.left) e⟩

/-- Every geometric stabilizer lies in the Weyl group, even outside the regular open. -/
theorem fixed_pow (hF : F.IsSplitting) (g : SemidirectProduct W D φ)
    (hg : HasGeometricFixedPointIn (splitCameralAction X a π F ρ hπ g).asIso.hom.left Set.univ) :
    g ^ Nat.card W = 1 := by
  obtain ⟨K, _, _, c, hc, -⟩ := hg
  let R := Over.mk (c ≫ (splitCameralCover X P π a).hom)
  let z : R ⟶ splitCameralCover X P π a := Over.homMk c rfl
  have hp := (hF.pullback (family X A).hom K R.hom).1
  have hr := (F.pullback (family X A).hom).right_eq_one_of_fixed (cameralAction X a ρ π hπ)
    (R := R) (fun p d hd => (hp p p).unique hd (by simp [Aut.one_asIso])) g z
    (Over.OverMorphism.ext hc.symm)
  have he : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hr
  rw [he, ← map_pow, pow_card_eq_one', map_one]

/-- The split cover is étale on the same regular open as the cameral cover. -/
theorem split_etale [Etale (π.left ∣_ rs)] [Etale P.hom] :
    Etale ((splitCameralCover X P π a).hom ∣_ regularOpen X rs a) := by
  have hc : Etale ((cameralCover X π a).hom ∣_ regularOpen X rs a) :=
    CameralReducedProof.etale_restrict_pullbackSnd π.left a.left rs
  change Etale ((splitCameralFst X P π a ≫ (cameralCover X π a).hom) ∣_ regularOpen X rs a)
  rw [morphismRestrict_comp]
  have hf : Etale (splitCameralFst X P π a ∣_ (cameralCover X π a).hom ⁻¹ᵁ regularOpen X rs a) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip
      (splitCameralFst_etale X P π a)
  exact @Etale.etale_comp _ _ _ _ _ hf hc

theorem split_surjective [Surjective π.left] [Surjective P.hom] :
    Surjective (splitCameralCover X P π a).hom := by
  have : Surjective (cameralCover X π a).hom :=
    inferInstanceAs (Surjective (pullback.snd π.left a.left))
  have : Surjective (splittingCover X P A).hom :=
    inferInstanceAs (Surjective (pullback.snd P.hom (family X A).hom))
  change Surjective (splitCameralFst X P π a ≫ (cameralCover X π a).hom)
  unfold splitCameralFst
  infer_instance

/-- The projection to the family and the two lift coordinates jointly determine a
point of the split cover. The family projection itself is determined by the parameter
and the projection of the frame to the curve. -/
theorem split_mark {R : Scheme.{u}} (m : R ⟶ (family X A).left) (t : R ⟶ T.left)
    (r : R ⟶ P.left) (ht : t ≫ π.left = m ≫ a.left) (hr : r ≫ P.hom = m ≫ (family X A).hom) :
    ∃ b, IsSplitMark X a π (m ≫ projection X A) t r b ∧
      b ≫ (splitCameralCover X P π a).hom = m ∧
      ∀ b', IsSplitMark X a π (m ≫ projection X A) t r b' → b' = b := by
  have hf : IsPullback (projection X A) (family X A).hom A.hom X.hom :=
    IsPullback.of_hasPullback _ _
  have hs : IsPullback (pullback.fst P.hom (family X A).hom) (splittingCover X P A).hom
      P.hom (family X A).hom := IsPullback.of_hasPullback _ _
  have hc := cameral_isPullback X π a
  have h := splitCameral_isPullback X P π a
  obtain ⟨y, hyt, hym⟩ := hc.exists_lift t m ht
  obtain ⟨p, hpr, hpm⟩ := hs.exists_lift r m hr
  obtain ⟨b, hby, hbp⟩ := h.exists_lift y p (hym.trans hpm.symm)
  have hbm : b ≫ (splitCameralCover X P π a).hom = m := by
    change b ≫ splitCameralFst X P π a ≫ (cameralCover X π a).hom = m
    rw [← Category.assoc, hby, hym]
  refine ⟨b, ⟨by rw [← Category.assoc, hbm], by rw [← Category.assoc, hby, hyt],
    by rw [← Category.assoc, hbp, hpr]⟩, hbm, ?_⟩
  rintro b' ⟨hb₁, hb₂, hb₃⟩
  have hm : b' ≫ (splitCameralCover X P π a).hom = m := by
    apply hf.hom_ext
    · rw [Category.assoc, hb₁]
    · change (b' ≫ splitCameralFst X P π a ≫ (cameralCover X π a).hom) ≫ _ = _
      rw [h.w, Category.assoc, Category.assoc, ← hs.w, ← Category.assoc, ← Category.assoc,
        Category.assoc b', hb₃, hr]
  apply h.hom_ext
  · rw [hby]
    apply hc.hom_ext
    · rw [Category.assoc, hb₂, hyt]
    · rw [Category.assoc, hym]
      exact hm
  · rw [hbp]
    apply hs.hom_ext
    · rw [Category.assoc, hb₃, hpr]
    · rw [Category.assoc, ← h.w, hpm]
      exact hm

variable (x : Over.mk (𝟙 B) ⟶ X)

/-- Evaluation at the fixed mark commutes with a change of parameter scheme. -/
theorem mark_map {A' : Over B} (f : A' ⟶ A) :
    mark X (fixedMark X x A') ≫ ((Over.pullback X.hom).map f).left =
      f.left ≫ mark X (fixedMark X x A) := by
  have hf : IsPullback (projection X A) (family X A).hom A.hom X.hom :=
    IsPullback.of_hasPullback _ _
  apply hf.hom_ext
  · rw [Category.assoc, (family_isPullback X f).w, mark_projection_assoc, Category.assoc,
      mark_projection, Category.comp_id]
  · have hm (S : Over B) : mark X (fixedMark X x S) ≫ (family X S).hom = S.hom ≫ x.left :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, Over.w, hm, Category.assoc, hm, ← Category.assoc, Over.w]

/-- At the fixed mark the tautological toral coordinate lifts the new parameter,
and that parameter takes regular values there. -/
theorem pointed_value :
    let S := pointedSpace X rs a π x
    let m := mark X (fixedMark X x S)
    let c := pointedParameter X rs a π x
    pointedToralLift X rs a π x ≫ π.left = m ≫ c.left ∧
      Set.range m ⊆ (regularOpen X rs c : Set _) := by
  intro S m c
  let u := fixedMark X x A
  let f : S ⟶ A := Over.homMk (forgetLift X rs a π u) rfl
  have he : m ≫ c.left = (pointedBase X rs a π u).hom ≫ regularMark X rs a u ≫ a.left := by
    change mark X (fixedMark X x S) ≫ ((Over.pullback X.hom).map f).left ≫ a.left = _
    rw [← Category.assoc, mark_map, Category.assoc]
    change ((pointedBase X rs a π u).hom ≫ (regularAt X rs a u).ι) ≫ mark X u ≫ a.left = _
    rw [regularMark, Category.assoc, Category.assoc]
  constructor
  · rw [he]
    exact (pointed_toral_isPullback X rs a π u).w
  · rintro _ ⟨s, rfl⟩
    change c.left (m s) ∈ rs
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
    exact ((pointedBase X rs a π u).hom s).property

end MarkedSplitCameralProof

open MarkedSplitCameralProof

/-- The tautological regular lift and the fixed frame mark the split cover over the
pointed parameter scheme, with its semidirect product action. -/
theorem markedSplitCameral : MarkedSplitCameralStatement.{u, v, w} := by
  intro k _ X A T C π _ _ _ rs _ H _ _ ρ hπ hρ W _ _ D _ _ φ P _ _ _ F hF hW a x r hr S c Y L
  let m := mark X (fixedMark X x S)
  have hm : m ≫ (family X S).hom = S.hom ≫ x.left := pullback.lift_snd _ _ _
  have hr' : (S.hom ≫ r) ≫ P.hom = m ≫ (family X S).hom := by rw [Category.assoc, hr, hm]
  obtain ⟨ht, hreg⟩ := pointed_value X rs a π x
  have h := split_mark X c π m (pointedToralLift X rs a π x) (S.hom ≫ r) ht hr'
  unfold m at h
  rw [mark_projection] at h
  obtain ⟨b, hb, hbm, hu⟩ := h
  have hflat : Flat P.hom := inferInstance
  refine ⟨splitCameral_finite X P π c, splitCameral_flat X P π c, split_surjective X c π,
    ⟨b, hb, hu⟩, ?_⟩
  let M : MarkedCoverFamily (a := S.hom) (x := X.hom) Y.hom (SemidirectProduct W D φ) :=
    { action := splitCameralAction X c π F ρ hπ
      regular := regularOpen X rs c
      etale := split_etale X rs c π
      torsor := split_torsor X rs c π F ρ hπ hρ hF
      tame := fun g hg => ⟨Nat.card W, Nat.card_pos, fixed_pow X c π F ρ hπ hF g hg, hW⟩
      point := x.left
      rational := Over.w x
      mark := b
      section_eq := hb.1
      constant := by
        change b ≫ (splitCameralCover X P π c).hom ≫ (family X S).hom = _
        rw [← Category.assoc, hbm]
        exact hm
      mem := by
        change Set.range (b ≫ (splitCameralCover X P π c).hom) ⊆ _
        rw [hbm]
        exact hreg }
  exact ⟨M, rfl, rfl, rfl, hb⟩

end Langlands.Ngo.Hitchin
