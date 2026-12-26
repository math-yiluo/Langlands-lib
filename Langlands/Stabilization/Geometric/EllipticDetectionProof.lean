import Langlands.Stabilization.Geometric.EllipticDetection
import Langlands.Stabilization.Geometric.GeometricExpansionProof
import Langlands.Stabilization.Geometric.TestMultipliersProof
import Langlands.Stabilization.Geometric.AdmissibleReplacementProof
import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility

/-! # Restricting the elliptic comparison to the parts seen by admissible tests -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange CoefficientFamilies

namespace EllipticDetection

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D)

private theorem same_tuple (hw : ζ.WeylConstant S) {p : ζ.Part S}
    {y z : G.Points S} (hy : y ∈ ζ.locus S p) (hz : z ∈ ζ.locus S p) :
    G.weylTuple S y = G.weylTuple S z := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨j, t, he, _⟩ := s.property
  have hn : s.val.Nonempty := by rw [he]; exact ⟨_, Z.mem_orbit (Z.domain S) j t⟩
  obtain ⟨x, hx⟩ := hn
  exact (hw p s hs x hx y ⟨s, hs, hsy⟩).symm.trans (hw p s hs x hx z hz)

private theorem from_point (hw : ζ.WeylConstant S) {p : ζ.Part S}
    (hp : elliptic.allowed p) (y : G.Points S) (hy : y ∈ ζ.locus S p)
    (a : Polynomial F) (ha : G.weylTuple S y = localizePolynomial F S a) :
    ζ.RationalAdmissible S p := by
  refine ⟨a, Admissible.mono hp (Set.singleton_subset_iff.mpr ⟨y, hy, ha⟩), ?_⟩
  exact fun _ hx => (same_tuple hw hx hy).trans ha

private theorem rational_invariant (hw : ζ.WeylConstant S) (γ : D.Γ)
    (hγ : γ ∈ D.Γell) (hp : elliptic.allowed γ.1) : ζ.RationalAdmissible S γ.1 := by
  obtain ⟨c, hc, rfl⟩ := hγ
  obtain ⟨i, x, _, _, _, hx, _⟩ := hc
  exact from_point hw hp _ ⟨_, D.liesOver _, c.val, D.orbitalPart c, hx⟩ _
    (G.weylTuple_rationalAt S i x)

private theorem rational (hw : ζ.WeylConstant S) (hi : C.EllipticInputs)
    (ht : C.EllipticImagePolynomials) (p : ζ.Part S) (hp : p ∈ C.activeEllipticParts) :
    ζ.RationalAdmissible S p := by
  rcases hp with ⟨hp, ha | hb⟩
  · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ha
    exact rational_invariant (D := D) hw ⟨p, j⟩
      (hi.1 ⟨p, j⟩ (Finsupp.mem_support_iff.mp hj)).1 hp
  · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hb
    obtain ⟨he, hd⟩ := hi.2 x.val.1 (Finsupp.mem_support_iff.mp hx)
    have had := (((localization D).2.2 hw).2.1 ⟨p, x.val.2⟩).mpr hp
    obtain ⟨y, hy, a, ha⟩ := ht _ he hd _ x.property had
    exact from_point hw hp y hy a ha

private theorem finite_active (hs : C.FormSupport elliptic) :
    T.LocallyFinite C.activeEllipticParts := by
  intro X hX
  have hl := (properExpansion C elliptic hs.2.1 hs.2.2).1
  apply ((hs.1 X hX).union (hl X hX)).subset
  rintro p ⟨⟨_, h | h⟩, hx⟩
  · exact Or.inl ⟨h, hx⟩
  · exact Or.inr ⟨h, hx⟩

private def difference : D.Blocks :=
  C.invariantBlocks elliptic - C.properSum elliptic

private def visible : D.Blocks :=
  fun p => if elliptic.allowed p then difference C p else 0

private theorem active (p : ζ.Part S) (hp : visible C p ≠ 0) :
    p ∈ C.activeEllipticParts := by
  by_cases ha : elliptic.allowed p
  · refine ⟨ha, or_iff_not_imp_left.mpr ?_⟩
    intro hi hl
    apply hp
    simp [visible, ha, difference, invariantBlocks, not_ne_iff.mp hi, properSum,
      CoefficientFibre.proper, hl]
  · exact (hp (ite_eq_right ha)).elim

private theorem finite_visible (hs : C.FormSupport elliptic) :
    D.FiniteOnSupports (visible C) := by
  intro X hX
  apply (finite_active C hs X hX).subset
  exact fun p hp => ⟨active C p hp.1, hp.2⟩

private theorem admissible_sum (hw : ζ.WeylConstant S) (hs : C.FormSupport elliptic)
    (g : T.space) (hg : g ∈ T.adm) :
    D.blockSum (visible C) g =
      C.invariantForm elliptic g - D.blockSum (C.properSum elliptic) g := by
  have hi : D.FiniteOnSupports (C.invariantBlocks elliptic) := by
    intro X hX
    apply (hs.1 X hX).subset
    exact fun p hp => ⟨fun h => hp.1 (by simp [invariantBlocks, h]), hp.2⟩
  have hl := (properExpansion C elliptic hs.2.1 hs.2.2).2.1
  have he : D.blockSum (visible C) g = D.blockSum (difference C) g := by
    apply congrArg (fun a : ζ.Part S → ℂ => ∑ᶠ p, a p)
    funext p
    by_cases ha : elliptic.allowed p
    · rw [visible, ite_eq_left ha]
    have hd : Disjoint (T.support g) (ζ.locus S p) := by
      by_contra h
      obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp h
      apply ha
      apply Admissible.mono hg
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨x, hx, same_tuple hw hx' hy⟩
    rw [visible, ite_eq_right ha, (localization D).1 p (difference C p) g hd]
    rfl
  rw [he]
  exact finsum_sub_distrib ((localization D).2.1 _ hi g).1 ((localization D).2.1 _ hl g).1

private theorem replace (hw : ζ.WeylConstant S) (hs : C.FormSupport elliptic)
    (hr : D.AdmissibleReplacement C.activeEllipticParts) (f : T.space) :
    ∃ g ∈ T.adm, (f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      D.blockSum (visible C) f =
        C.invariantForm elliptic g - D.blockSum (C.properSum elliptic) g := by
  obtain ⟨g, hg, _, hn, he⟩ := hr f
  refine ⟨g, hg, hn, ?_⟩
  rw [← admissible_sum C hw hs g hg]
  apply congrArg (fun a : ζ.Part S → ℂ => ∑ᶠ p, a p)
  funext p
  by_cases hp : visible C p = 0
  · rw [hp]; rfl
  have h := (localization D).1 p (visible C p) (f - g) (he p (active C p hp))
  rwa [map_sub, sub_eq_zero] at h

private theorem criteria (hw : ζ.WeylConstant S) (hi : C.EllipticInputs)
    (hs : C.FormSupport elliptic) (hv : D.LocalVariation orbital) (hb : D.StableSpan)
    (hr : D.AdmissibleReplacement C.activeEllipticParts) : C.EllipticCriteria := by
  obtain ⟨hγ, hδ, hl⟩ := (localization D).2.2 hw
  obtain ⟨hz, hstable⟩ := hl orbital hv _ (finite_visible C hs)
  have hcover := ((geometricExpansion C).2 hi).1
  obtain ⟨ha, hres⟩ :=
    (((geometricExpansion C).1 elliptic hs).2.2.2.2.2 _ _ hcover).2.2.2.1 (Or.inr hw)
  constructor
  · constructor
    · exact fun he => ha fun γ hm hp => he γ hm ((hγ γ).mpr hp)
    · intro he γ _ hd
      by_cases h : G.toMultipleGroup.IsQuasiSplit
      · exact congrArg (fun a : D.gamma γ.1 →₀ ℂ => a γ.2)
          (((coefficientRecursion C).2.2.2.2.1 h elliptic γ.1).1)
      have hzero : ∀ f ∈ orbital.tests T, D.blockSum (visible C) f = 0 := by
        intro f _
        obtain ⟨g, hg, _, heq⟩ := replace C hw hs hr f
        have hform := he g hg
        rw [endoscopicForm, ite_eq_right h] at hform
        rw [heq, hform, sub_self]
      have hblock := hz.mp hzero γ.1 trivial
      rw [visible, ite_eq_left ((hγ γ).mp hd), difference, Pi.sub_apply, sub_eq_zero] at hblock
      simp [aEndEll, endoscopicCoordinates, CoefficientFibre.endoscopicCoeff, h, ← hblock,
        invariantBlocks, aEll]
  · intro h
    constructor
    · exact fun he => hres h fun δ hm hp hn =>
        he δ hm ((hδ δ).mpr hp) (fun h' => hn h'.2)
    · intro he δ hm hd hn
      have hzero : ∀ f ∈ orbital.tests T, f ∈ D.stablyNull → D.blockSum (visible C) f = 0 := by
        intro f _ hf
        obtain ⟨g, hg, hnull, heq⟩ := replace C hw hs hr f
        exact heq.trans (he g hg (hnull hf))
      have hblock := (hstable hb).mp hzero δ.1 trivial δ.2 (fun h' => hn ⟨hm, h'⟩)
      rw [visible, ite_eq_left ((hδ δ).mp hd)] at hblock
      exact hblock

end EllipticDetection

open EllipticDetection in
theorem ellipticDetection : EllipticDetectionStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ S hw
  constructor
  · intro T D C
    exact criteria C hw
  · intro v₀ hv harch hZ K D Q N E M C hr hsep horder hloc hi hs ht
    have hvary := (testMultipliers F G Z ζ S _ D N M hsep horder).1
    have hrep := (admissibleReplacement F G Z ζ S v₀ hv hr).2 harch hZ K D Q hloc N _
      (finite_active C hs) (rational C hw hi ht)
    exact ⟨hrep, criteria C hw hi hs hvary (N.stableSpan E) hrep⟩

end Langlands.Stabilization.Geometric
