import Langlands.Ngo.Hitchin.SplitCameralPair
import Langlands.Ngo.Hitchin.CameralReducedProof
import Langlands.AlgebraicGeometry.NormalizationActionProof
import Langlands.AlgebraicGeometry.NormalizationQuotient.Support
import Langlands.AlgebraicGeometry.StratifiedMonodromyConstancy

/-! # The marked pair on a geometric fibre of the split family -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.StratifiedMonodromy

universe u v w

namespace Langlands.Ngo.Hitchin
namespace SplitCameralPairProof

section Coordinates

variable {B : Scheme.{u}} (X : Over B) {S S' : Over B} {T C : Over X.left}
  (P : Over X.left) (π : T ⟶ C) (a : Parameter X C S)

/-- The projection from the split family to the toral scheme. -/
abbrev toral := splitCameralFst X P π a ≫ cameralLift X π a

/-- The projection to the splitting cover over the original curve. -/
abbrev frame := splitCameralSnd X P π a ≫ pullback.fst P.hom (family X S).hom

/-- The structure map to the scheme of parameters. -/
abbrev param := (splitCameralCover X P π a).hom ≫ projection X S

lemma frame_square : IsPullback (frame X P π a) (splitCameralFst X P π a) P.hom
    ((cameralCover X π a).hom ≫ (family X S).hom) :=
  (splitCameral_isPullback X P π a).flip.paste_horiz
    (IsPullback.of_hasPullback P.hom (family X S).hom)

lemma coordinate_ext {R : Scheme.{u}} {b b' : R ⟶ (splitCameralCover X P π a).left}
    (hs : b ≫ param X P π a = b' ≫ param X P π a)
    (ht : b ≫ toral X P π a = b' ≫ toral X P π a)
    (hr : b ≫ frame X P π a = b' ≫ frame X P π a) : b = b' := by
  apply (frame_square X P π a).hom_ext hr
  apply (cameral_isPullback X π a).hom_ext
  · rw [Category.assoc, Category.assoc]
    exact ht
  apply (IsPullback.of_hasPullback S.hom X.hom).hom_ext
  · simpa only [Category.assoc] using (show
      b ≫ (splitCameralFst X P π a ≫ (cameralCover X π a).hom) ≫ projection X S =
      b' ≫ (splitCameralFst X P π a ≫ (cameralCover X π a).hom) ≫ projection X S from hs)
  · have h := congrArg (fun f => f ≫ P.hom) hr
    change (b ≫ frame X P π a) ≫ P.hom = (b' ≫ frame X P π a) ≫ P.hom at h
    rw [Category.assoc b, Category.assoc b', (frame_square X P π a).w] at h
    simp only [Category.assoc] at h ⊢
    exact h

private lemma compare {A A' Y Y' V U : Scheme.{u}}
    {f : Y ⟶ V} {p : Y ⟶ A} {f' : Y' ⟶ V} {p' : Y' ⟶ A'}
    {q : V ⟶ U} {d : A ⟶ U} {d' : A' ⟶ U}
    (h : IsPullback f p q d) (h' : IsPullback f' p' q d') (k : A' ⟶ A) (hk : k ≫ d = d') :
    ∃ j : Y' ⟶ Y, j ≫ f = f' ∧ IsPullback j p' p k := by
  obtain ⟨j, hj, hw⟩ := h.exists_lift f' (p' ≫ k) (by rw [Category.assoc, hk, h'.w])
  refine ⟨j, hj, IsPullback.of_right ?_ hw h⟩
  rwa [hj, hk]

/-- The parameter change preserves both coordinates and gives the actual fibre product. -/
lemma change_parameter (z : S' ⟶ S) :
    let c := (Over.pullback X.hom).map z ≫ a
    ∃ j : (splitCameralCover X P π c).left ⟶ (splitCameralCover X P π a).left,
      j ≫ toral X P π a = toral X P π c ∧ j ≫ frame X P π a = frame X P π c ∧
      IsPullback j (param X P π c) (param X P π a) z.left := by
  let c := (Over.pullback X.hom).map z ≫ a
  obtain ⟨k, hk, hkc⟩ := compare (cameral_isPullback X π a) (cameral_isPullback X π c)
    ((Over.pullback X.hom).map z).left rfl
  obtain ⟨j, hj, hjc⟩ := compare (frame_square X P π a) (frame_square X P π c) k
    (by rw [← Category.assoc, hkc.w, Category.assoc, Over.w])
  refine ⟨j, ?_, hj, (hjc.paste_vert hkc).paste_vert (family_isPullback X z)⟩
  rw [toral, ← Category.assoc, hjc.w, Category.assoc, hk]

end Coordinates

section Action

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open SchemeAction.InvariantPullback

variable {B : Scheme.{u}} (X : Over B) {S S' : Over B} {T C : Over X.left}
  (π : T ⟶ C) {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {P : Over X.left} {H : GroupScheme X.left} (F : DeckSections P H φ)
  (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π) (a : Parameter X C S)
  (g : SemidirectProduct W D φ)

lemma act_param : (splitCameralAction X a π F ρ hπ g).asIso.hom.left ≫ param X P π a =
    param X P π a := by
  rw [param, ← Category.assoc, Over.w]

lemma act_frame : (splitCameralAction X a π F ρ hπ g).asIso.hom.left ≫ frame X P π a =
    frame X P π a ≫ (F.deck g.right).asIso.hom.left := by
  have h := congrArg (fun f => f.left)
    ((F.pullback (family X S).hom).transform_snd (cameralAction X a ρ π hπ) g)
  change (splitCameralAction X a π F ρ hπ g).asIso.hom.left ≫ splitCameralSnd X P π a =
    splitCameralSnd X P π a ≫ ((Over.pullback (family X S).hom).map
      (F.deck g.right).asIso.hom).left at h
  rw [frame, ← Category.assoc, h, Category.assoc, Category.assoc (splitCameralSnd X P π a)]
  simp

/-- The toral action uses the section of the Weyl group at the transformed frame. -/
lemma act_toral :
    ∃ l : (splitCameralCover X P π a).left ⟶ (H.X ⊗ T).left,
      l ≫ pullback.fst H.X.hom T.hom =
        frame X P π a ≫ (F.deck g.right).asIso.hom.left ≫ (F.coord g.left).left ∧
      l ≫ pullback.snd H.X.hom T.hom = toral X P π a ∧
      (splitCameralAction X a π F ρ hπ g).asIso.hom.left ≫ toral X P π a = l ≫ ρ.hom.left := by
  let A := cameralCover X π a
  let Q := splittingCover X P S
  let F' := F.pullback (family X S).hom
  let w := snd A Q ≫ (F'.deck g.right).asIso.hom ≫ F'.coord g.left
  let t := fst A Q
  let l := lift (baseChangePointsEquiv (family X S).hom H (A ⊗ Q) w) (project π a t)
  refine ⟨l.left, ?_, ?_, ?_⟩
  · rw [show l.left ≫ pullback.fst H.X.hom T.hom =
        (baseChangePointsEquiv (family X S).hom H (A ⊗ Q) w).left from
          congrArg (fun f => f.left) (lift_fst (baseChangePointsEquiv (family X S).hom H (A ⊗ Q) w)
            (project π a t)), baseChangePointsEquiv_left]
    change (splitCameralSnd X P π a ≫ ((Over.pullback (family X S).hom).map
      (F.deck g.right).asIso.hom).left ≫ ((Over.pullback (family X S).hom).map
      (F.coord g.left)).left) ≫ pullback.fst H.X.hom (family X S).hom = _
    simp [frame]
  · exact congrArg (fun f => f.left) (lift_snd (baseChangePointsEquiv (family X S).hom H (A ⊗ Q) w)
      (project π a t))
  · have h := congrArg (project π a) (F'.transform_fst (cameralAction X a ρ π hπ) g)
    have e := congrArg (fun f => f.left) (h.trans (ρ.invariantPullback_act π a hπ w t))
    change ((splitCameralAction X a π F ρ hπ g).asIso.hom.left ≫ splitCameralFst X P π a) ≫
      cameralLift X π a = l.left ≫ ρ.hom.left at e
    rw [toral, ← Category.assoc, e]

lemma equivariant (c : Parameter X C S')
    (j : (splitCameralCover X P π c).left ⟶ (splitCameralCover X P π a).left)
    (z : S'.left ⟶ S.left) (hj : j ≫ param X P π a = param X P π c ≫ z)
    (ht : j ≫ toral X P π a = toral X P π c) (hr : j ≫ frame X P π a = frame X P π c) :
    (splitCameralAction X c π F ρ hπ g).asIso.hom.left ≫ j =
      j ≫ (splitCameralAction X a π F ρ hπ g).asIso.hom.left := by
  apply coordinate_ext X P π a
  · rw [Category.assoc, hj, ← Category.assoc, act_param, Category.assoc j, act_param, hj]
  · obtain ⟨l, hl, hl', he⟩ := act_toral X π F ρ hπ a g
    obtain ⟨k, hk, hk', he'⟩ := act_toral X π F ρ hπ c g
    have e : j ≫ l = k := by
      apply pullback.hom_ext
      · rw [Category.assoc, hl, ← Category.assoc, hr, hk]
      · rw [Category.assoc, hl', ht, hk']
    rw [Category.assoc, ht, he', Category.assoc j, he, ← Category.assoc, e]
  · rw [Category.assoc, hr, act_frame, Category.assoc j, act_frame, ← Category.assoc j, hr]

end Action

section Fibre

variable {A Y N Y' : Scheme.{u}} {y : Y ⟶ A} {g : N ⟶ A} {G : Type v} [Group G]
  {τ : G →* Aut (Over.mk y)} (E : EquivariantNormalizationFamily τ g)
  {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ N)
  {z : Spec (CommRingCat.of K) ⟶ A} {j : Y' ⟶ Y} {p : Y' ⟶ Spec (CommRingCat.of K)}

/-- Realize the normalization of a geometric fibre on any given cartesian model. -/
lemma normalize_fibre (hy : IsReducedCurveFamily (pullback.snd y g)) (hz : s ≫ g = z)
    (hj : IsPullback j p y z) :
    IsNoetherian Y' ∧ IsReduced Y' ∧
      ∃ μ : pullback E.family.proj s ⟶ Y', IsCurveNormalization μ ∧
        μ ≫ j = pullback.fst E.family.proj s ≫ E.family.toFamily ∧
        μ ≫ p = pullback.snd E.family.proj s := by
  let q := pullback.snd y g
  have : IsProper q := hy.1.isProper
  have : GeometricallyReduced q := NormalizationQuotient.geometricallyReduced q E.family.ξ
    hy E.family.normalization
  have : IsReduced (pullback q s) :=
    GeometricallyReduced.geometrically_isReduced s _ _ (.of_hasPullback q s)
  have : IsNoetherian (pullback q s) := stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd q s)
  have h := (IsPullback.of_hasPullback q s).paste_horiz (IsPullback.of_hasPullback y g)
  rw [hz] at h
  let e := h.isoIsPullback _ _ hj
  have : IsNoetherian Y' := stacks_isNoetherian_of_locallyOfFiniteType e.inv
  have : IsReduced Y' := isReduced_of_isOpenImmersion e.inv
  let ν : pullback E.family.proj s ⟶ pullback q s := normalizationBaseChange q E.family.ξ s
  have hν : IsCurveNormalization ν := (simultaneousNormalizationFibers _ _ _ q E.family.ξ
    hy E.family.normalization).2.2 K s
  have : IsFinite ν := hν.1
  refine ⟨inferInstance, inferInstance, ν ≫ e.hom, (isCurveNormalization_iff _).mpr
    ⟨inferInstance, hν.2.1, hν.isBirational.comp (isBirational_of_iso e)⟩, ?_, ?_⟩
  · rw [Category.assoc, show e.hom ≫ j = pullback.fst q s ≫ pullback.fst y g from
      h.isoIsPullback_hom_fst _ _ hj]
    simp [ν, normalizationBaseChange, NormalizationFamily.proj, NormalizationFamily.toFamily, q]
  · rw [Category.assoc, show e.hom ≫ p = pullback.snd q s from h.isoIsPullback_hom_snd _ _ hj]
    simp [ν, normalizationBaseChange, NormalizationFamily.proj, q]

omit [IsAlgClosed K] in
/-- Equivariance can be checked on the two projections of the cartesian model. -/
lemma fibre_equivariant (hj : IsPullback j p y z) (σ : G →* Aut Y')
    (he : ∀ d, (σ d).asIso.hom ≫ j = j ≫ (τ d).asIso.hom.left)
    (hp : ∀ d, (σ d).asIso.hom ≫ p = p)
    (μ : pullback E.family.proj s ⟶ Y')
    (h₁ : μ ≫ j = pullback.fst E.family.proj s ≫ E.family.toFamily)
    (h₂ : μ ≫ p = pullback.snd E.family.proj s) (d : G) :
    (geometricFiberAction E.family.proj E.action s d).asIso.hom ≫ μ = μ ≫ (σ d).asIso.hom := by
  apply hj.hom_ext
  · rw [Category.assoc, h₁, ← Category.assoc, geometricFiberAction_fst, Category.assoc,
      E.equivariant, Category.assoc μ, he, ← Category.assoc μ, h₁, Category.assoc]
  · rw [Category.assoc, h₂, geometricFiberAction_snd, Category.assoc, hp, h₂]

end Fibre

section Transport

variable {U Z Z' : Scheme.{u}} {Y : Over U} {G : Type v} [Group G]

/-- Conjugate the fibre action to another normalization and remember the base curve. -/
lemma transport (τ : G →* Aut Y) (α : G →* Aut Z) (μ : Z ⟶ Y.left) (ν : Z' ⟶ Y.left)
    (hμ : ∀ d, (α d).asIso.hom ≫ μ = μ ≫ (τ d).asIso.hom.left)
    (e : Z ≅ Z') (he : e.hom ≫ ν = μ) (x : Z) :
    ∃ σ : G →* Aut (Over.mk (ν ≫ Y.hom)),
      (∀ d, (σ d).asIso.hom.left ≫ ν = ν ≫ (τ d).asIso.hom.left) ∧
        (componentInertia (underlyingAction σ) (e.hom x),
          componentStabilizer (underlyingAction σ) (e.hom x)) =
        (componentInertia α x, componentStabilizer α x) := by
  let β := (Aut.autMulEquivOfIso e).toMonoidHom.comp α
  have hβ (d : G) : (α d).asIso.hom ≫ e.hom = e.hom ≫ (β d).asIso.hom := by
    change _ = e.hom ≫ e.inv ≫ (α d).asIso.hom ≫ e.hom
    rw [Iso.hom_inv_id_assoc]
  have hν (d : G) : (β d).asIso.hom ≫ ν = ν ≫ (τ d).asIso.hom.left := by
    rw [← cancel_epi e.hom, ← Category.assoc, ← hβ, Category.assoc, he,
      ← Category.assoc e.hom, he, hμ]
  have hp (d : G) : (β d).asIso.hom ≫ ν ≫ Y.hom = ν ≫ Y.hom := by
    rw [← Category.assoc, hν, Category.assoc, Over.w]
  refine ⟨actionOver _ β hp, hν, ?_⟩
  rw [underlyingAction_actionOver]
  exact Prod.ext (componentPair_iso α β e hβ x).1 (componentPair_iso α β e hβ x).2

end Transport

section Mark

/-- Two lifts agreeing over a normal open agree as morphisms. -/
private lemma normal_inj {Y Z R : Scheme.{u}} [IsNoetherian Y] {ν : Z ⟶ Y}
    (hν : IsCurveNormalization ν) (V : Y.Opens) [IsNormal V.toScheme]
    {b c : R ⟶ Z} (he : b ≫ ν = c ≫ ν) (hv : Set.range (b ≫ ν) ⊆ (V : Set Y)) : b = c := by
  have : IsIso (ν ∣_ V) := hν.isIso_morphismRestrict V
  let f := IsOpenImmersion.lift V.ι (b ≫ ν) (by rwa [Scheme.Opens.range_ι])
  have hf : f ≫ V.ι = b ≫ ν := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨l, hl, hb⟩ := (isPullback_morphismRestrict ν V).exists_lift f b hf
  obtain ⟨k, hk, hc⟩ := (isPullback_morphismRestrict ν V).exists_lift f c (hf.trans he)
  have e : l = k := (cancel_mono (ν ∣_ V)).mp (hl.trans hk.symm)
  rw [← hb, ← hc, e]

variable {B : Scheme.{u}} (X : Over B) [SmoothOfRelativeDimension 1 X.hom]
  {T C : Over X.left} (π : T ⟶ C) (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
  {P : Over X.left} [Etale P.hom] {K : Type u} [Field K] {uK : Spec (CommRingCat.of K) ⟶ B}
  (a : Parameter X C (Over.mk uK))

/-- The coordinates determine the mark even upstairs, since it lies over the
étale part of the cover of the smooth curve. -/
lemma mark_unique [IsNoetherian (splitCameralCover X P π a).left]
    {t : Spec (CommRingCat.of K) ⟶ T.left} {r : Spec (CommRingCat.of K) ⟶ P.left}
    (ht : Set.range (t ≫ π.left) ⊆ (rs : Set C.left))
    {Z : Scheme.{u}} {ν : Z ⟶ (splitCameralCover X P π a).left} (hν : IsCurveNormalization ν)
    {b c : Spec (CommRingCat.of K) ⟶ Z}
    (hb : IsSplitMark X a π (𝟙 _) t r (b ≫ ν))
    (hc : IsSplitMark X a π (𝟙 _) t r (c ≫ ν)) : b = c := by
  let U := regularOpen X rs a
  let V := (cameralCover X π a).hom ⁻¹ᵁ U
  let f := splitCameralFst X P π a
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : Etale ((cameralCover X π a).hom ∣_ U) :=
    CameralReducedProof.etale_restrict_pullbackSnd π.left a.left rs
  let p : (f ⁻¹ᵁ V).toScheme ⟶ Spec (CommRingCat.of K) :=
    f ∣_ V ≫ (cameralCover X π a).hom ∣_ U ≫ U.ι ≫ pullback.fst uK X.hom
  have : Smooth p := by
    unfold p
    infer_instance
  have : IsNormal (f ⁻¹ᵁ V).toScheme := isNormal_of_isRegular _ (isRegular_of_smooth_over_field p)
  apply normal_inj hν (f ⁻¹ᵁ V) (coordinate_ext X P π a (hb.1.trans hc.1.symm)
    (hb.2.1.trans hc.2.1.symm) (hb.2.2.trans hc.2.2.symm))
  rintro _ ⟨x, rfl⟩
  apply ht
  refine ⟨x, ?_⟩
  rw [← hb.2.1, Category.assoc (b ≫ ν), Category.assoc (splitCameralFst X P π a),
    (cameral_isPullback X π a).w]
  rfl

end Mark

end SplitCameralPairProof

open SplitCameralPairProof

/-- The marked pair of the simultaneous normalization agrees with that computed
on every normalization of the split curve of the restricted parameter. -/
theorem splitCameralPair : SplitCameralPairStatement.{u,v,w} := by
  intro B X S _ T C π rs _ H ρ hπ W _ D _ φ P _ F a N g y hy E b hb K _ _ uK s z hz t r ht hm
  let c := (Over.pullback X.hom).map z ≫ a
  let τ := splitCameralAction X c π F ρ hπ
  obtain ⟨j, hjt, hjr, hj⟩ := change_parameter X P π a z
  obtain ⟨hnoeth, hred, μ, hμ, h₁, h₂⟩ := normalize_fibre E s hy hz hj
  have heq := fibre_equivariant E s hj (underlyingAction τ)
    (fun d => equivariant X π F ρ hπ a d c j z.left hj.w hjt hjr)
    (fun d => act_param X π F ρ hπ c d) μ h₁ h₂
  let d := pullbackSection E.family.proj b hb s
  have hd : d ≫ μ ≫ j = s ≫ b ≫ E.family.toFamily := by
    rw [h₁, ← Category.assoc, show d ≫ pullback.fst E.family.proj s = s ≫ b from
      pullback.lift_fst _ _ _, Category.assoc]
  have hd' : IsSplitMark X c π (𝟙 _) t r (d ≫ μ) := by
    refine ⟨?_, ?_, ?_⟩
    · change (d ≫ μ) ≫ param X P π c = 𝟙 _
      rw [Category.assoc, h₂]
      exact pullbackSection_snd _ _ _ _
    · change (d ≫ μ) ≫ toral X P π c = t
      rw [← hjt, Category.assoc, ← Category.assoc μ, ← Category.assoc d, hd]
      exact hm.2.1
    · change (d ≫ μ) ≫ frame X P π c = r
      rw [← hjr, Category.assoc, ← Category.assoc μ, ← Category.assoc d, hd]
      exact hm.2.2
  refine ⟨hnoeth, hred, ⟨_, μ, hμ⟩, ?_⟩
  intro Z ν hν marked
  obtain ⟨e, he, -⟩ := hμ.existsUnique_iso hν
  have he' : marked (d ≫ e.hom) := by
    change IsSplitMark X c π (𝟙 _) t r ((d ≫ e.hom) ≫ ν)
    rw [Category.assoc, he]
    exact hd'
  have hu : ∀ l, marked l → l = d ≫ e.hom := fun _ hl => mark_unique X π rs c ht hν hl he'
  refine ⟨⟨_, he', hu⟩, ?_⟩
  intro l hl
  rw [hu l hl]
  exact transport τ (geometricFiberAction E.family.proj E.action s) μ ν heq e he
    (geometricFiberMark E.family.proj b hb s)

end Langlands.Ngo.Hitchin
