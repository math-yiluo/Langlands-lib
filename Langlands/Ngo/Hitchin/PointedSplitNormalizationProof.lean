import Langlands.Ngo.Hitchin.PointedSplitNormalization
import Langlands.Ngo.Hitchin.PointedTorsorProof
import Langlands.Ngo.Hitchin.NormalizedAction
import Langlands.Ngo.Hitchin.CameralNormalizationReduction
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Reduced
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Etale

/-! # Simultaneous normalization after pointing and splitting -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry

universe u v w

namespace Langlands.Ngo.Hitchin
namespace PointedSplit

section Geometry

variable {Y Y' A A' N : Scheme.{u}} {y : Y ⟶ A} {y' : Y' ⟶ A'}
  {d : Y' ⟶ Y} {t : A' ⟶ A} {p : N ⟶ A}

/-- Pull the normalization back while changing both parameter schemes. -/
private theorem changeParameter (s : IsPullback d y' y t)
    (M : NormalizationFamily y p) (h : IsReducedCurveFamily (pullback.snd y p)) :
    ∃ (L : NormalizationFamily y' (pullback.snd p t)) (l : L.Z ⟶ M.Z),
      IsPullback L.toFamily l d M.toFamily ∧ l ≫ M.proj = L.proj ≫ pullback.fst p t := by
  let r := pullback.fst p t
  let g := pullback.snd p t
  let a := pullback.snd y p
  let b := pullback.snd y' g
  let c := pullback.fst y' g
  have rect : IsPullback (c ≫ d) b y (r ≫ p) := by
    rw [show r ≫ p = g ≫ t from pullback.condition]
    exact (IsPullback.of_hasPullback y' g).paste_horiz s
  let j := pullback.lift (c ≫ d) (b ≫ r) (by rw [rect.w, Category.assoc]) (f := y) (g := p)
  have jf : j ≫ pullback.fst y p = c ≫ d := pullback.lift_fst ..
  have js : j ≫ a = b ≫ r := pullback.lift_snd ..
  have sj : IsPullback j b a r :=
    .of_right (by rw [jf]; exact rect) js (IsPullback.of_hasPullback y p)
  have sd : IsPullback c j d (pullback.fst y p) := by
    apply IsPullback.of_bot _ jf.symm (IsPullback.of_hasPullback y p)
    rw [js, s.w]
    exact (IsPullback.of_hasPullback y' g).paste_vert (IsPullback.of_hasPullback p t).flip
  let i := sj.isoPullback
  let ξ := normalizationBaseChange a M.ξ r
  have ξs : ξ ≫ pullback.snd a r = pullback.snd (M.ξ ≫ a) r := by
    simp [ξ, normalizationBaseChange, a]
  have hξ : IsPullback ξ (pullback.fst (M.ξ ≫ a) r) (pullback.fst a r) M.ξ := by
    apply IsPullback.flip
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback a r)
    · rw [ξs]; exact .of_hasPullback _ _
    · simp [ξ, normalizationBaseChange, a]
  have hi : IsPullback (ξ ≫ i.inv) (𝟙 _) i.hom ξ := by
    apply IsPullback.of_vert_isIso
    constructor
    simp
  have norm : IsSimultaneousNormalization b (ξ ≫ i.inv) := by
    have : IsProper a := h.1.isProper
    have hbc := (simultaneousNormalizationFibers _ _ _ _ _ h M.normalization).2.1 _ r
    rw [← sj.isoPullback_hom_snd]
    exact hbc.of_finite_etale hi
  refine ⟨⟨_, ξ ≫ i.inv, norm⟩, pullback.fst (M.ξ ≫ a) r, ?_, ?_⟩
  · have sq : IsPullback (ξ ≫ i.inv) (𝟙 _ ≫ pullback.fst (M.ξ ≫ a) r)
        (i.hom ≫ pullback.fst a r) M.ξ := hi.paste_vert hξ
    rw [Category.id_comp, show i.hom ≫ pullback.fst a r = j from sj.isoPullback_hom_fst] at sq
    exact sq.paste_horiz sd
  · change pullback.fst (M.ξ ≫ a) r ≫ M.proj = ((ξ ≫ i.inv) ≫ b) ≫ r
    rw [Category.assoc ξ, show i.inv ≫ b = pullback.snd a r from sj.isoPullback_inv_snd, ξs]
    exact pullback.condition

/-- The second step pulls back along the splitting cover of the new family. -/
private theorem changeAndSplit {V : Scheme.{u}} (s : IsPullback d y' y t)
    [LocallyOfFiniteType y'] [QuasiCompact y'] (e : V ⟶ Y') [IsFinite e] [Etale e]
    {v : V ⟶ A'} (he : e ≫ y' = v)
    (M : NormalizationFamily y p) (h : IsReducedCurveFamily (pullback.snd y p)) :
    ∃ (L : NormalizationFamily v (pullback.snd p t)) (l : L.Z ⟶ M.Z),
      IsPullback L.toFamily l (e ≫ d) M.toFamily ∧ l ≫ M.proj = L.proj ≫ pullback.fst p t := by
  obtain ⟨K, k, sq, hk⟩ := changeParameter s M h
  let f := pullback.snd e K.toFamily
  have q := IsPullback.of_hasPullback e K.toFamily
  refine ⟨K.etaleLift he q, f ≫ k, ?_, ?_⟩
  · rw [NormalizationFamily.etaleLift_toFamily]
    exact (q.paste_vert sq)
  · rw [NormalizationFamily.etaleLift_proj]
    change (f ≫ k) ≫ M.proj = (f ≫ K.proj) ≫ pullback.fst p t
    rw [Category.assoc, hk, Category.assoc]

end Geometry

section Action

open scoped CategoryTheory.MonObj

variable {X : Scheme.{u}} {H : GroupScheme X} {Y R Z V : Over X}
    {G : Type v} [Group G]

/-- Lift transformations of `R` to its product with `Z` over `Y`. The group
scheme element `w g` is allowed to vary with the point of `R`. -/
private theorem liftAction (ρ : SchemeAction H Y) (α : SchemeAction H Z)
    (σ : G →* Aut R) (w : G → (R ⟶ H.X))
    (one : w 1 = 1) (mul : ∀ g h, w (g * h) = ((σ h).asIso.hom ≫ w g) * w h)
    (d : R ⟶ Y) (hd : ∀ g, (σ g).asIso.hom ≫ d = ρ.act (w g) d)
    (f : Z ⟶ Y) (v : V ⟶ R) (l : V ⟶ Z)
    (sq : IsPullback v.left l.left d.left f.left)
    (hf : ∀ a : V ⟶ H.X, α.act a l ≫ f = ρ.act a (l ≫ f)) :
    ∃ τ : G →* Aut V, ∀ g, (τ g).asIso.hom ≫ v = v ≫ (σ g).asIso.hom ∧
      (τ g).asIso.hom ≫ l = α.act (v ≫ w g) l := by
  have comm : v ≫ d = l ≫ f := Over.OverMorphism.ext sq.w
  have lifts (g : G) : ∃ b : V ⟶ V,
      b ≫ v = v ≫ (σ g).asIso.hom ∧ b ≫ l = α.act (v ≫ w g) l := by
    have e : (v ≫ (σ g).asIso.hom) ≫ d = α.act (v ≫ w g) l ≫ f := by
      rw [hf, Category.assoc, hd, ρ.naturality, comm]
    let k := sq.lift _ _ (show (v ≫ (σ g).asIso.hom).left ≫ d.left =
      (α.act (v ≫ w g) l).left ≫ f.left from congrArg (fun u => u.left) e)
    have kv : k ≫ v.left = (v ≫ (σ g).asIso.hom).left := sq.lift_fst ..
    have kl : k ≫ l.left = (α.act (v ≫ w g) l).left := sq.lift_snd ..
    refine ⟨Over.homMk k ?_, Over.OverMorphism.ext kv, Over.OverMorphism.ext kl⟩
    calc
      k ≫ V.hom = k ≫ v.left ≫ R.hom := by rw [Over.w]
      _ = V.hom := by rw [← Category.assoc, kv, Over.w]
  choose b bv bl using lifts
  have ext {a b : V ⟶ V} (av : a ≫ v = b ≫ v) (al : a ≫ l = b ≫ l) : a = b :=
    Over.OverMorphism.ext (sq.hom_ext (congrArg (fun u => u.left) av)
      (congrArg (fun u => u.left) al))
  have b1 : b 1 = 𝟙 V := by
    apply ext
    · simp [bv, Aut.one_asIso]
    · simp [bl, one, MonObj.comp_one]
  have bmul (g h : G) : b (g * h) = b h ≫ b g := by
    apply ext
    · rw [bv, map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc, bv,
        ← Category.assoc (b h), bv, Category.assoc]
    · rw [bl, mul, MonObj.comp_mul, α.act_mul, Category.assoc, bl, α.naturality,
        ← Category.assoc (b h), bv, Category.assoc, bl]
  let τ : G →* Aut V :=
    { toFun := fun g => Aut.of
        { hom := b g, inv := b g⁻¹
          hom_inv_id := by rw [← bmul, inv_mul_cancel, b1]
          inv_hom_id := by rw [← bmul, mul_inv_cancel, b1] }
      map_one' := Aut.ext (Iso.ext b1)
      map_mul' := fun g h => Aut.ext (Iso.ext (bmul g h)) }
  exact ⟨τ, fun g => ⟨bv g, bl g⟩⟩

/-- The action on the cartesian source preserves both coordinates of the
new parameter. The first uses relative invariance, the second equivariance. -/
private theorem equivariantLift {A A' N : Scheme.{u}} {x : X ⟶ A}
    {p : N ⟶ A} {t : A' ⟶ A} {y : R.left ⟶ A'}
    (ρ : SchemeAction H Y) (σ : G →* Aut R) (σ' : G →* Aut (Over.mk y))
    (hs : ∀ g, (σ g).asIso.hom.left = (σ' g).asIso.hom.left)
    (w : G → (R ⟶ H.X)) (one : w 1 = 1)
    (mul : ∀ g h, w (g * h) = ((σ h).asIso.hom ≫ w g) * w h)
    (d : R ⟶ Y) (hd : ∀ g, (σ g).asIso.hom ≫ d = ρ.act (w g) d)
    (M : RelativeEquivariantNormalization (q := Y.hom) x ρ p)
    (L : NormalizationFamily y (pullback.snd p t)) (l : L.Z ⟶ M.family.Z)
    (sq : IsPullback L.toFamily l d.left M.family.toFamily)
    (hl : l ≫ M.family.proj = L.proj ≫ pullback.fst p t) :
    ∃ (E : EquivariantNormalizationFamily σ' (pullback.snd p t)) (k : E.family.Z ⟶ M.family.Z),
      IsPullback E.family.toFamily k d.left M.family.toFamily ∧
        k ≫ M.family.proj = E.family.proj ≫ pullback.fst p t := by
  let V := Over.mk (L.toFamily ≫ R.hom)
  let Z := Over.mk (M.family.toFamily ≫ Y.hom)
  let v : V ⟶ R := Over.homMk L.toFamily rfl
  let z : V ⟶ Z := Over.homMk l (by
    change l ≫ M.family.toFamily ≫ Y.hom = L.toFamily ≫ R.hom
    rw [← Category.assoc, ← sq.w, Category.assoc, Over.w])
  let f : Z ⟶ Y := Over.homMk M.family.toFamily rfl
  obtain ⟨τ, hτ⟩ := liftAction ρ M.action σ w one mul d hd f v z sq
    (fun a => Over.OverMorphism.ext (M.equivariant V a z))
  have hv (g : G) : (τ g).asIso.hom.left ≫ L.toFamily = L.toFamily ≫ (σ' g).asIso.hom.left := by
    rw [← hs]
    exact congrArg (fun u => u.left) (hτ g).1
  have hi (g : G) : (τ g).asIso.hom.left ≫ L.proj = L.proj := by
    apply pullback.hom_ext
    · have hz : (τ g).asIso.hom.left ≫ l = (M.action.act (v ≫ w g) z).left :=
        congrArg (fun u => u.left) (hτ g).2
      rw [Category.assoc, ← hl, ← Category.assoc, hz]
      exact M.invariant _ _ z
    · rw [Category.assoc, ← L.toFamily_parameter, ← Category.assoc, hv, Category.assoc]
      exact congrArg (L.toFamily ≫ ·) (Over.w (σ' g).asIso.hom)
  let τ' := actionOver L.proj (underlyingAction τ) hi
  exact ⟨⟨L, τ', hv⟩, l, sq, hl⟩

end Action

section Coordinates

open scoped CategoryTheory.MonObj
open SchemeAction.InvariantPullback

variable {S : Scheme.{u}} {T C U U' : Over S} {H : GroupScheme S}
  {G : Type v} [Group G]

/-- Translate the acting group element between two curve families. After
projection to `T` the two actions agree by naturality of the original action. -/
private theorem transportCoordinates (π : T ⟶ C) (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)
    (a : U ⟶ C) (a' : U' ⟶ C) (f : U' ⟶ U)
    {R : Over U'.left} (v : R ⟶ cover π a') (d : (Over.map f.left).obj R ⟶ cover π a)
    (hd : d.left ≫ pullback.fst π.left a.left = v.left ≫ pullback.fst π.left a'.left)
    (σ : G →* Aut R) (w' : G → (R ⟶ ((baseChange U'.hom).obj H).X))
    (one : w' 1 = 1) (mul : ∀ g h, w' (g * h) = ((σ h).asIso.hom ≫ w' g) * w' h)
    (hv : ∀ g, (σ g).asIso.hom ≫ v = (ρ.invariantPullback π a' hπ).act (w' g) v) :
    ∃ w : G → ((Over.map f.left).obj R ⟶ ((baseChange U.hom).obj H).X),
      w 1 = 1 ∧ (∀ g h, w (g * h) = ((Over.map f.left).map (σ h).asIso.hom ≫ w g) * w h) ∧
      ∀ g, (Over.map f.left).map (σ g).asIso.hom ≫ d =
        (ρ.invariantPullback π a hπ).act (w g) d := by
  let i : (Over.map U.hom).obj ((Over.map f.left).obj R) ⟶ (Over.map U'.hom).obj R :=
    Over.homMk (𝟙 R.left) (by
      change 𝟙 R.left ≫ R.hom ≫ U'.hom = (R.hom ≫ f.left) ≫ U.hom
      rw [Category.id_comp, Category.assoc, Over.w])
  have ni (b : R ⟶ R) : (Over.map U.hom).map ((Over.map f.left).map b) ≫ i =
      i ≫ (Over.map U'.hom).map b := by
    apply Over.OverMorphism.ext
    change b.left ≫ 𝟙 _ = 𝟙 _ ≫ b.left
    simp
  have pd : project π a d = i ≫ project π a' v := by
    apply Over.OverMorphism.ext
    change d.left ≫ pullback.fst π.left a.left = 𝟙 R.left ≫ v.left ≫ pullback.fst π.left a'.left
    rw [Category.id_comp, hd]
  let e := baseChangePointsEquiv U.hom H ((Over.map f.left).obj R)
  let w := fun g => e.symm (i ≫ baseChangePointsEquiv U'.hom H R (w' g))
  have ew (g : G) : baseChangePointsEquiv U.hom H _ (w g) =
      i ≫ baseChangePointsEquiv U'.hom H R (w' g) := e.apply_symm_apply _
  refine ⟨w, ?_, ?_, ?_⟩
  · apply (baseChangePointsEquiv U.hom H _).injective
    rw [ew, one, map_one, map_one, MonObj.comp_one]
  · intro g h
    apply (baseChangePointsEquiv U.hom H _).injective
    rw [ew, mul, map_mul, MonObj.comp_mul, baseChangePointsEquiv_naturality,
      map_mul, baseChangePointsEquiv_naturality, ew, ew, ← Category.assoc, ← ni, Category.assoc]
  · intro g
    apply project_injective π a
    rw [ρ.invariantPullback_act, ew, pd, ← ρ.naturality, ← ρ.invariantPullback_act π a' hπ, ← hv]
    unfold project at pd ⊢
    rw [Functor.map_comp, Category.assoc, pd, ← Category.assoc, ni,
      Functor.map_comp, Category.assoc, Category.assoc]

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

/-- The Weyl coordinate is evaluated in the frame *after* the deck
transformation. The change of frame identity gives the cocycle law. -/
private theorem deckCoordinates {P Y : Over S} {W : Type v} [Group W] {D : Type w} [Group D]
    {φ : D →* MulAut W} (F : DeckSections P H φ) (ρ : SchemeAction H Y) :
    ∃ w : SemidirectProduct W D φ → (Y ⊗ P ⟶ H.X), w 1 = 1 ∧
      (∀ g h, w (g * h) = ((F.action ρ h).asIso.hom ≫ w g) * w h) ∧
      ∀ g, (F.action ρ g).asIso.hom ≫ fst Y P = ρ.act (w g) (fst Y P) := by
  refine ⟨fun g => snd Y P ≫ (F.deck g.right).asIso.hom ≫ F.coord g.left,
    ?_, ?_, F.transform_fst ρ⟩
  · simp [MonObj.comp_one]
  · intro g h
    dsimp only
    rw [F.action_hom, F.transform_snd_assoc, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, map_mul, Aut.mul_asIso, Iso.trans_hom, map_mul]
    simp only [Category.assoc, MonObj.comp_mul, F.change]

end Coordinates

section Cameral

variable {B : Scheme.{u}} (X : Over B) {S S' : Over B} {T C P : Over X.left}
    (π : T ⟶ C) (a : Parameter X C S) (a' : Parameter X C S') (t : S' ⟶ S)

/-- The comparison forgets only the extra structure in the parameter. -/
private theorem cameralSquare (ha : (Over.pullback X.hom).map t ≫ a = a') :
    ∃ d : (cameralCover X π a').left ⟶ (cameralCover X π a).left,
      d ≫ cameralLift X π a = cameralLift X π a' ∧
      d ≫ (cameralCover X π a).hom =
        (cameralCover X π a').hom ≫ ((Over.pullback X.hom).map t).left ∧
      IsPullback d ((cameralCover X π a').hom ≫ projection X S')
        ((cameralCover X π a).hom ≫ projection X S) t.left := by
  have r := cameral_isPullback X π a'
  have e : a'.left = ((Over.pullback X.hom).map t).left ≫ a.left :=
    congrArg (fun b => b.left) ha.symm
  rw [e] at r
  have s := r.of_right' (cameral_isPullback X π a)
  exact ⟨_, (cameral_isPullback X π a).lift_fst .., s.w, s.paste_vert (family_isPullback X t)⟩

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
    {H : GroupScheme X.left} (F : DeckSections P H φ) (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)

/-- Give the cartesian normalization of the split family the required action. -/
private theorem splitLift {d : (cameralCover X π a').left ⟶ (cameralCover X π a).left}
    (hd : d ≫ cameralLift X π a = cameralLift X π a')
    (hq : d ≫ (cameralCover X π a).hom =
      (cameralCover X π a').hom ≫ ((Over.pullback X.hom).map t).left)
    {N : Scheme.{u}} {p : N ⟶ S.left} (M : CameralNormalization X a ρ π hπ p)
    (L : NormalizationFamily ((splitCameralCover X P π a').hom ≫ projection X S')
      (pullback.snd p t.left)) (l : L.Z ⟶ M.family.Z)
    (sq : IsPullback L.toFamily l (splitCameralFst X P π a' ≫ d) M.family.toFamily)
    (hl : l ≫ M.family.proj = L.proj ≫ pullback.fst p t.left) :
    ∃ (E : EquivariantNormalizationFamily (splitParameterAction X a' π F ρ hπ)
        (pullback.snd p t.left)) (k : E.family.Z ⟶ M.family.Z),
      IsPullback E.family.toFamily k (splitCameralFst X P π a' ≫ d) M.family.toFamily ∧
        k ≫ M.family.proj = E.family.proj ≫ pullback.fst p t.left := by
  let f := (Over.pullback X.hom).map t
  let R := splitCameralCover X P π a'
  let v : R ⟶ cameralCover X π a' := CartesianMonoidalCategory.fst _ _
  let j : (Over.map f.left).obj R ⟶ cameralCover X π a := Over.homMk (v.left ≫ d) (by
    rw [Category.assoc, hq, ← Category.assoc, Over.w]; rfl)
  have hj : j.left ≫ cameralLift X π a = v.left ≫ cameralLift X π a' := by
    change (v.left ≫ d) ≫ cameralLift X π a = _
    rw [Category.assoc, hd]
  let σ := splitCameralAction X a' π F ρ hπ
  obtain ⟨w', h1', hm', hv⟩ := deckCoordinates (F.pullback (family X S').hom)
    (cameralAction X a' ρ π hπ)
  obtain ⟨w, h1, hm, hw⟩ := transportCoordinates π ρ hπ a a' f v j hj σ w' h1' hm' hv
  exact equivariantLift (cameralAction X a ρ π hπ) (((Over.map f.left).mapAut R).comp σ)
    (splitParameterAction X a' π F ρ hπ) (fun _ => rfl) w h1 hm j hw M L l sq hl

/-- Apply the two constructions to a parameter change between generically
regular families and to a finite étale splitting cover. -/
private theorem changeCameral [IsNoetherian S.left] [IsNoetherian S'.left]
    [Etale t.left] [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
    (ha : (Over.pullback X.hom).map t ≫ a = a')
    (hc : IsGenericallyEtaleCurveCover (cameralCover X π a).hom (projection X S))
    (hc' : IsGenericallyEtaleCurveCover (cameralCover X π a').hom (projection X S')) :
    ∃ h : (splitCameralCover X P π a').left ⟶ (cameralCover X π a).left,
      (h ≫ cameralLift X π a = splitCameralFst X P π a' ≫ cameralLift X π a' ∧
       h ≫ (cameralCover X π a).hom ≫ projection X S =
        (splitCameralCover X P π a').hom ≫ projection X S' ≫ t.left) ∧ Etale h ∧
      ∀ (N : Scheme.{u}) (p : N ⟶ S.left) (M : CameralNormalization X a ρ π hπ p),
        IsReducedCurveFamily (pullback.snd ((splitCameralCover X P π a').hom ≫ projection X S')
          (pullback.snd p t.left)) ∧
        ∃ (E : EquivariantNormalizationFamily (splitParameterAction X a' π F ρ hπ)
            (pullback.snd p t.left)) (l : E.family.Z ⟶ M.family.Z),
          IsPullback E.family.toFamily l h M.family.toFamily ∧
            l ≫ M.family.proj = E.family.proj ≫ pullback.fst p t.left := by
  obtain ⟨d, hd, hq, sq⟩ := cameralSquare X π a a' t ha
  have : Etale d := MorphismProperty.of_isPullback sq.flip (inferInstance : Etale t.left)
  let e := splitCameralFst X P π a'
  have : IsFinite (splittingCover X P S').hom :=
    inferInstanceAs (IsFinite (pullback.snd P.hom (family X S').hom))
  have : Surjective (splittingCover X P S').hom :=
    inferInstanceAs (Surjective (pullback.snd P.hom (family X S').hom))
  have : IsFinite e := MorphismProperty.of_isPullback (splitCameral_isPullback X P π a').flip
    (inferInstance : IsFinite (splittingCover X P S').hom)
  have : Surjective e := MorphismProperty.of_isPullback (splitCameral_isPullback X P π a').flip
    (inferInstance : Surjective (splittingCover X P S').hom)
  have he : e ≫ (cameralCover X π a').hom = (splitCameralCover X P π a').hom := rfl
  refine ⟨e ≫ d, ⟨by rw [Category.assoc, hd], ?_⟩, inferInstance, ?_⟩
  · rw [Category.assoc, sq.w, Category.assoc, ← Category.assoc e, he]
  intro N p M
  have hs := hc'.of_finite_etale e
  rw [he] at hs
  refine ⟨hs.reducedCurveFamily _, ?_⟩
  have : IsFinite (cameralCover X π a').hom := hc'.2.2.2.1
  have : IsProper (projection X S') := hc'.1.isProper
  obtain ⟨L, l, hL, hl⟩ := changeAndSplit sq e
    (show e ≫ (cameralCover X π a').hom ≫ projection X S' =
      (splitCameralCover X P π a').hom ≫ projection X S' by rw [← Category.assoc, he])
    M.family (hc.reducedCurveFamily p)
  exact splitLift X π a a' t F ρ hπ hd hq M L l hL hl

end Cameral

end PointedSplit
open PointedSplit

/-- The pointed split family has the equivariant simultaneous normalization
obtained by cartesian pullback from the generically regular open. -/
theorem pointedSplitNormalization : PointedSplitNormalizationStatement.{u,v,w} := by
  intro k _ X _ _ hX A _ _ T C π _ _ _ rs _ H _ _ ρ hπ W _ D _ φ P _ _ _ F a x
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let m := fixedMark X x A
  let S := regularBase X rs a
  let S' := pointedSpace X rs a π x
  let u := regularParameter X rs a
  let c := pointedParameter X rs a π x
  have ht : forgetToRegular X rs a π m ≫ (genericallyRegular X rs a).ι =
      forgetLift X rs a π m := by
    rw [forgetToRegular, Category.assoc, Scheme.homOfLE_ι]
  let t : S' ⟶ S := Over.homMk (forgetToRegular X rs a π m) (by
    change forgetToRegular X rs a π m ≫ (genericallyRegular X rs a).ι ≫ A.hom =
      forgetLift X rs a π m ≫ A.hom
    rw [← Category.assoc, ht])
  have ha : (Over.pullback X.hom).map t ≫ u = c := by
    have e : t ≫ regularInclusion X rs a =
        (Over.homMk (forgetLift X rs a π m) rfl : S' ⟶ A) := Over.OverMorphism.ext ht
    unfold u regularParameter
    rw [← Category.assoc, ← Functor.map_comp, e]
    rfl
  have hu := genericallyRegular_regularParameter X rs a
  have hc : genericallyRegular X rs c = ⊤ := by
    rw [← ha, genericallyRegular_pullback, show genericallyRegular X rs u = ⊤ from hu]
    rfl
  have : IsNoetherian A.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom
      __ := QuasiCompact.compactSpace_of_compactSpace A.hom }
  have hopen (U : A.left.Opens) : IsNoetherian U.toScheme :=
    { toIsLocallyNoetherian := inferInstance
      toCompactSpace := isCompact_iff_compactSpace.mp
        (TopologicalSpace.NoetherianSpace.isCompact (U : Set A.left)) }
  have : IsNoetherian S.left := hopen (genericallyRegular X rs a)
  have : IsNoetherian (regularAt X rs a m).toScheme := hopen _
  have : IsFinite (pointedBase X rs a π m).hom :=
    MorphismProperty.of_isPullback (pointed_toral_isPullback X rs a π m)
      (inferInstance : IsFinite π.left)
  have : IsNoetherian S'.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (pointedBase X rs a π m).hom
      __ := QuasiCompact.compactSpace_of_compactSpace (pointedBase X rs a π m).hom }
  have : Etale (pointedBase X rs a π m).hom := PointedTorsorProof.etale_pointedBase X rs a π m
  have : Etale t.left := by
    change Etale (forgetToRegular X rs a π m)
    unfold forgetToRegular
    infer_instance
  exact changeCameral X π u c t F ρ hπ ha
    (cameralCover_isGenericallyEtaleCurveCover X hX π rs u hu)
    (cameralCover_isGenericallyEtaleCurveCover X hX π rs c hc)

end Langlands.Ngo.Hitchin
