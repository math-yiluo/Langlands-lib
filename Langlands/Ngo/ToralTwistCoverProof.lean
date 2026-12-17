import Langlands.Ngo.ToralTwist
import Langlands.Ngo.ToralQuotientProof
import Langlands.Ngo.ToralCoverFlatProof
import Langlands.Ngo.ToralRegularTorsorProof
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent

/-! # Descent of the geometric properties of the toral cover -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.GroupScheme.RelativeLevi

namespace Langlands.Ngo

universe u v w z

variable {S : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}

namespace TwistedSpace

variable {Y Z : Over S} {a : D →* Aut Y} {b : D →* Aut Z}
  {B : TwistedSpace ρ a} {C : TwistedSpace ρ b}
  {p : Y ⟶ Z} {q : B.bundle ⟶ C.bundle} {T : Over S}

/-- In a frame, the pullback of a twisted morphism is cartesian over the original one. -/
theorem IsTwistOf.isPullback (h : B.IsTwistOf C p q) (e : ρ.F.obj (op T)) :
    IsPullback ((Over.pullback T.hom).map q).left
      ((B.chartIso e).inv.left ≫ pullback.fst Y.hom T.hom)
      ((C.chartIso e).inv.left ≫ pullback.fst Z.hom T.hom) p.left := by
  have sq : IsPullback ((Over.pullback T.hom).map q).left
      (B.chartIso e).inv.left (C.chartIso e).inv.left ((Over.pullback T.hom).map p).left := by
    apply IsPullback.of_vert_isIso
    constructor
    have eq : (Over.pullback T.hom).map q ≫ (C.chartIso e).inv =
        (B.chartIso e).inv ≫ (Over.pullback T.hom).map p := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h.square e]
    exact congrArg CommaMorphism.left eq
  exact sq.paste_vert (isPullback_over_baseChange T.hom p)

/-- The inverse chart, projected to the original scheme, is the coordinate of the
universal point in the frame pulled back to the bundle. -/
theorem chartIso_inv_fst (C : TwistedSpace ρ b) (e : ρ.F.obj (op T)) :
    let W₀ := (Over.map T.hom).obj ((Over.pullback T.hom).obj C.bundle)
    ∃ (s : ρ.F.obj (op W₀)) (x : W₀ ⟶ Z),
      x.left = (C.chartIso e).inv.left ≫ pullback.fst Z.hom T.hom ∧
      (C.chart s x).left = pullback.fst C.bundle.hom T.hom := by
  let W := (Over.pullback T.hom).obj C.bundle
  let s := frameOver ρ e W
  let x := ((Over.mapPullbackAdj T.hom).homEquiv W Z).symm (C.chartIso e).inv
  have h := C.chartIso_apply e (C.chartIso e).inv
  rw [Iso.inv_hom_id] at h
  change 𝟙 W = (Over.mapPullbackAdj T.hom).homEquiv W C.bundle (C.chart s x) at h
  have hx := ((Over.mapPullbackAdj T.hom).homEquiv W C.bundle).symm_apply_eq.mpr h
  refine ⟨s, x, rfl, ?_⟩
  rw [← hx]
  change 𝟙 _ ≫ pullback.fst _ _ = _
  rw [Category.id_comp]

end TwistedSpace

section Properties

variable (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]

private theorem pullback_snd_of_cartesian {W X Y Z : Scheme.{u}}
    {g : W ⟶ X} {i : W ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ Z}
    (h : IsPullback g i j f) (hg : Q g) : Q (pullback.snd f j) := by
  rw [← h.flip.isoPullback_hom_snd, Q.cancel_left_of_respectsIso] at hg
  exact hg

variable [Q.IsStableUnderBaseChange]

/-- Transfer a property over an open between two maps which have a common
base change identifying the two inverse images of the opens. -/
private theorem restrict_on_chart {W X Y Z Y' Z' : Scheme.{u}}
    {g : W ⟶ X} {i : W ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ Z}
    {i' : W ⟶ Y'} {j' : X ⟶ Z'} {f' : Y' ⟶ Z'}
    (h : IsPullback g i j f) (h' : IsPullback g i' j' f')
    {U : Z.Opens} {V : Z'.Opens} (he : j ⁻¹ᵁ U = j' ⁻¹ᵁ V) (hf : Q (f ∣_ U)) :
    Q (pullback.snd (f' ∣_ V) (pullback.fst V.ι j')) := by
  let r := pullback.snd V.ι j'
  have hU : Set.range (r ≫ j) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    change r x ∈ j ⁻¹ᵁ U
    rw [he]
    change (pullback.snd V.ι j' ≫ j') x ∈ V
    rw [← pullback.condition]
    exact (pullback.fst V.ι j' x).property
  -- The pullback of g along r is cartesian over each restricted map.
  have hg := (IsPullback.of_hasPullback g r).flip
  have h₁ := hg.paste_vert h
  have h₂ := hg.paste_vert h'
  rw [← IsOpenImmersion.lift_fac U.ι _ hU] at h₁
  rw [show r ≫ j' = pullback.fst V.ι j' ≫ V.ι from pullback.condition.symm] at h₂
  exact pullback_snd_of_cartesian Q (h₂.of_bot' (isPullback_morphismRestrict f' V))
    (Q.of_isPullback (h₁.of_bot' (isPullback_morphismRestrict f U)).flip hf)

variable [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
  {S₀ : Scheme.{u}} {f : S ⟶ S₀} {Y Z : Over S₀}
  {a : D →* Aut ((Over.pullback f).obj Y)} {b : D →* Aut ((Over.pullback f).obj Z)}
  {B : TwistedSpace ρ a} {C : TwistedSpace ρ b} {p : Y ⟶ Z} {q : B.bundle ⟶ C.bundle}

set_option backward.isDefEq.respectTransparency false in
/-- A twist of a base change preserves morphism properties local on the target
for the fppf topology and stable under base change. -/
theorem TwistedSpace.IsTwistOf.property
    (h : B.IsTwistOf C ((Over.pullback f).map p) q) (hp : Q p.left) : Q q.left := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  apply property_of_etaleCover Q (𝒰.pullback₁ C.bundle.hom)
  intro i
  obtain ⟨e⟩ := h𝒰 i
  have sq := (h.isPullback e).paste_vert (isPullback_over_baseChange f p)
  exact pullback_snd_of_cartesian Q (isPullback_over_baseChange (𝒰.f i) q)
    (Q.of_isPullback sq.flip hp)

set_option backward.isDefEq.respectTransparency false in
/-- The same descent holds over opens whose pullbacks agree in every frame. -/
theorem TwistedSpace.IsTwistOf.property_restrict
    (h : B.IsTwistOf C ((Over.pullback f).map p) q)
    {U : Z.left.Opens} {V : C.bundle.left.Opens}
    (he : ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ (Over.pullback f).obj Z),
      (C.chart s x).left ⁻¹ᵁ V = (x.left ≫ pullback.fst Z.hom f) ⁻¹ᵁ U)
    (hp : Q (p.left ∣_ U)) : Q (q.left ∣_ V) := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  apply property_of_etaleCover Q ((𝒰.pullback₁ C.bundle.hom).pullback₁ V.ι)
  intro i
  obtain ⟨e⟩ := h𝒰 i
  have sq := (h.isPullback e).paste_vert (isPullback_over_baseChange f p)
  refine restrict_on_chart Q sq (isPullback_over_baseChange (𝒰.f i) q) ?_ hp
  obtain ⟨s, x, hx, hy⟩ := C.chartIso_inv_fst e
  have H := he s x
  rw [hx, hy] at H
  exact H.symm

end Properties

set_option backward.isDefEq.respectTransparency.types false in
/-- The twisted toral cover is finite, flat and surjective, and étale over the regular open. -/
theorem toralTwistCover : ToralTwistCoverStatement.{u,v,w,z} := by
  intro k _ X _ _ _ ι _ Y _ _ _ P _ b hk S f D _ ρ a A
  obtain ⟨hFlat, hSurj⟩ := toralCoverFlat k ι X Y P b hk
  obtain ⟨hW, _, hEtale, _⟩ := toralRegularTorsorGraph k ι X Y P b hk
  have h : A.space.IsTwistOf A.base ((Over.pullback f).map (toralCover k P)) A.cover := A.cover_chart
  exact ⟨h.property @IsFinite (toralCoverFinite k X ι Y P).2,
    h.property @Flat hFlat, h.property @Surjective hSurj,
    h.property_restrict @Etale A.regular_chart hEtale⟩

end Langlands.Ngo
