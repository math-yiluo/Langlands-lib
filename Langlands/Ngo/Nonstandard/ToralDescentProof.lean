import Langlands.Ngo.Nonstandard.ToralDescent
import Langlands.Ngo.Nonstandard.ToralSchemesProof
import Langlands.Ngo.Nonstandard.ToralEquivarianceProof
import Langlands.Ngo.EtaleTwistMapProof

/-! # Descent of the paired toral quotient diagram -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

variable {S : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}

/-- Descend both directions of an equivariant isomorphism. -/
private theorem descendIso {Y Z : Over S} {a : D →* Aut Y} {b : D →* Aut Z}
    (M : TwistedSpace ρ a) (N : TwistedSpace ρ b) (e : Y ≅ Z)
    (he : ∀ d, (a d).asIso.hom ≫ e.hom = e.hom ≫ (b d).asIso.hom) :
    ∃ g : M.bundle ≅ N.bundle, M.IsTwistOf N e.hom g.hom := by
  have hi (d : D) : (b d).asIso.hom ≫ e.inv = e.inv ≫ (a d).asIso.hom := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, he, Iso.inv_hom_id_assoc]
  obtain ⟨g, hg, _⟩ := twistMap M N e.hom he
  obtain ⟨k, hk, _⟩ := twistMap N M e.inv hi
  refine ⟨⟨g, k, ?_, ?_⟩, hg⟩
  · have h : M.IsTwistOf M (e.hom ≫ e.inv) (g ≫ k) := hg.comp hk
    rw [Iso.hom_inv_id] at h
    exact h.unique (TwistedSpace.IsTwistOf.id M)
  · have h : N.IsTwistOf N (e.inv ≫ e.hom) (k ≫ g) := hk.comp hg
    rw [Iso.inv_hom_id] at h
    exact h.unique (TwistedSpace.IsTwistOf.id N)

set_option backward.isDefEq.respectTransparency false in
/-- Equality of opens can be tested on schemes with a torsor frame. -/
private theorem opens_ext (ρ : EtaleRightTorsor S D) {V : Over S} {U W : V.left.Opens}
    (h : ∀ {T : Over S} (x : T ⟶ V), ρ.F.obj (op T) → x.left ⁻¹ᵁ U = x.left ⁻¹ᵁ W) :
    U = W := by
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback V.hom).locally_nonempty
  ext p
  obtain ⟨i, q, rfl⟩ := 𝒰.exists_eq p
  let x : Over.mk (𝒰.f i ≫ V.hom) ⟶ V := Over.homMk (𝒰.f i) rfl
  exact show q ∈ x.left ⁻¹ᵁ U ↔ q ∈ x.left ⁻¹ᵁ W by rw [h x (h𝒰 i).some]

variable {R : Type u} [CommRing R] {f : S ⟶ Spec (CommRingCat.of R)}

private theorem regular_empty (R : Type u) [CommRing R] (A : BasedDatum.{i,u,y}) (h : IsEmpty A.I) :
    toralRegular R A.datum = ⊤ := by
  have hdisc : rootDiscriminant R A.datum = 1 := by
    let := Fintype.ofFinite A.I
    apply Subtype.ext
    rw [rootDiscriminant_val]
    simp
  change PrimeSpectrum.basicOpen (rootDiscriminant R A.datum) = ⊤
  rw [hdisc, PrimeSpectrum.basicOpen_one]

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} (M : ToralTwist f ρ a) (N : ToralTwist f ρ b)

/-- Compare the regular opens after expressing a test point in a common frame. -/
private theorem regular_of_split (p : toralBase R A.datum ⟶ toralBase R B.datum)
    (q : M.base.bundle ⟶ N.base.bundle) (hq : M.base.IsTwistOf N.base ((Over.pullback f).map p) q)
    (hp : p.left ⁻¹ᵁ toralRegular R B.datum = toralRegular R A.datum) :
    q.left ⁻¹ᵁ N.regular = M.regular := by
  apply opens_ext ρ (V := M.base.bundle)
  intro T x s
  obtain ⟨y, rfl⟩ := (M.base.chart s).surjective x
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, hq, N.regular_chart, M.regular_chart,
    Over.comp_left, Category.assoc]
  have hf : ((Over.pullback f).map p).left ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ p.left := Limits.pullback.lift_fst _ _ _
  rw [hf, ← Category.assoc, Scheme.Hom.comp_preimage, hp]

/-- Uniqueness of the split comparisons fixes both morphisms in every frame. -/
private theorem paired_unique (ψ : Isogeny A B)
    (h₁ : IsUnit (firstIndex ψ : R)) (h₂ : IsUnit (secondIndex ψ : R))
    {g g' : M.space.bundle ≅ N.space.bundle} {h h' : M.base.bundle ≅ N.base.bundle}
    (hgh : IsPairedTwistIso ψ M N g h) (hgh' : IsPairedTwistIso ψ M N g' h') :
    g = g' ∧ h = h' := by
  obtain ⟨t, c, ht, hc, hg, hh⟩ := hgh
  obtain ⟨t', c', ht', hc', hg', hh'⟩ := hgh'
  obtain ⟨hlin, hinv⟩ := toralComparison ψ R h₁ h₂
  obtain rfl := hlin.unique ht ht'
  obtain rfl := (hinv t ht).2.unique hc hc'
  exact ⟨Iso.ext (hg.unique hg'), Iso.ext (hh.unique hh')⟩

/-- The split comparison and paired equivariance suffice for the twisted diagram. -/
theorem toralDescent {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} (M : ToralTwist f ρ a) (N : ToralTwist f ρ b) :
    ToralDescentStatement ψ M N := by
  intro h₁ h₂ ha
  obtain ⟨t, c, ht, hc, hsquare, hreg⟩ := toralSchemeComparison ψ R h₁ h₂
  have he (d : D) := toralEquivariance ψ R h₂ t c ht hc (a d) (b d) (ha d).2.2.1
  obtain ⟨g, hg⟩ := descendIso M.space N.space ((Over.pullback f).mapIso (cartanIso A B t)) (by
    intro d
    exact ((Over.pullback f).map_comp _ _).symm.trans
      ((congrArg (Over.pullback f).map (he d).1).trans ((Over.pullback f).map_comp _ _)))
  obtain ⟨h, hh⟩ := descendIso M.base N.base ((Over.pullback f).mapIso (characteristicIso A B c)) (by
    intro d
    exact ((Over.pullback f).map_comp _ _).symm.trans
      ((congrArg (Over.pullback f).map (he d).2).trans ((Over.pullback f).map_comp _ _)))
  have hgh : IsPairedTwistIso ψ M N g h := ⟨t, c, ht, hc, hg, hh⟩
  constructor
  · refine ⟨(g, h), hgh, ?_⟩
    rintro ⟨g', h'⟩ hgh'
    obtain ⟨hg', hh'⟩ := paired_unique M N ψ h₁ h₂ hgh' hgh
    exact Prod.ext hg' hh'
  · intro g' h' hgh'
    obtain ⟨rfl, rfl⟩ := paired_unique M N ψ h₁ h₂ hgh hgh'
    constructor
    · refine TwistedSpace.IsTwistOf.unique (hg.comp N.cover_chart) ?_
      rw [Functor.mapIso_hom, ← Functor.map_comp, hsquare, Functor.map_comp]
      exact TwistedSpace.IsTwistOf.comp M.cover_chart hh
    · intro hgood
      apply regular_of_split M N (characteristicIso A B c).hom h.hom hh
      rcases hgood with hunit | ⟨hA, hB⟩
      · exact hreg hunit
      · rw [regular_empty R B hB, regular_empty R A hA, Scheme.Hom.preimage_top]

end Langlands.Ngo.Nonstandard
