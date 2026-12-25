import Langlands.Stabilization.Geometric.EllipticRationality
import Langlands.Stabilization.Geometric.WeylConstancyProof
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Rationality of the Weyl tuples of the extended elliptic indices -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

set_option backward.isDefEq.respectTransparency false in
theorem GlobalQuasiSplitTwist.MatchesPoint.weylTuple_eq
    {t : GlobalQuasiSplitTwist G} {x : t.star.points} {y : G.Points S}
    (h : t.MatchesPoint x S y) :
    G.weylTuple S y = localizePolynomial F S (weylPolynomial t.star.reductive x) := by
  funext v
  let l := (t.enlargedMap v.val).component none
  let H := (t.localTwist v.val).enlarged.component ((t.enlargedMap v.val).index none)
  let C := (G.localGroup v.val).component (y.1 v)
  have hc : weylPolynomial C.reductive (y.2 v) = weylPolynomial H.reductive (l.onPoints x) :=
    (h v).weylPolynomial_eq
  have he : weylPolynomial H.reductive (l.onPoints x) =
      (weylPolynomial t.star.reductive x).map (algebraMap F (AtPlace F v.val)) :=
    weylPolynomial_localize t.star.reductive H.reductive l.iso x
  change (weylPolynomial C.reductive (y.2 v)).map (AtPlace.equiv F v.val).toRingHom = _
  rw [hc, he, Polynomial.map_map]
  have hm : (AtPlace.equiv F v.val).toRingHom.comp (algebraMap F (AtPlace F v.val)) =
      algebraMap F (placeCompletion F v.val) := RingHom.ext (AtPlace.equiv F v.val).commutes
  rw [hm]
  rfl

theorem GlobalCentralTorus.Character.GlobalPart.weylTuple_image {p : ζ.Part S}
    (hp : ζ.GlobalPart S p) :
    ∃ a : Polynomial F, G.weylTuple S '' ζ.locus S p = {localizePolynomial F S a} := by
  have hex : ∃ y ∈ ζ.locus S p, ∃ a, G.weylTuple S y = localizePolynomial F S a := by
    rcases hp with ⟨i, x, hx⟩ | ⟨t, x, y, hy, h⟩
    · exact ⟨_, hx, _, G.weylTuple_rationalAt S i x⟩
    · exact ⟨y, hy, _, h.weylTuple_eq⟩
  obtain ⟨y, hy, a, ha⟩ := hex
  refine ⟨a, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨y, hy, ha⟩)⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨j, u, he, _⟩ := s.property
  have hu : (⟨j, u.val⟩ : G.Points S) ∈ s.val := by rw [he]; exact Z.mem_orbit _ _ _
  have hw := ζ.weylConstant S p s hs _ hu
  exact Set.mem_singleton_iff.mpr ((hw z hz).symm.trans ((hw y ⟨s, hs, hsy⟩).trans ha))

private theorem global_ordinary {γ : D.Γ} (hγ : γ ∈ D.Γell) : ζ.GlobalPart S γ.1 := by
  obtain ⟨c, hc, rfl⟩ := hγ
  obtain ⟨i, x, _, _, _, hx, _⟩ := hc
  exact Or.inl ⟨i, x, _, D.liesOver _, c.val, D.orbitalPart c, hx⟩

private theorem global_extended {R : Set (CoefficientCase.{u,v,w,r} F)}
    (hR : CoefficientCase.ClosedUnderAuxiliaries R)
    (htr : ∀ A ∈ R, ∀ e, (A.C.proper.aux e).PreservesGlobalParts) :
    ∀ A ∈ R, A.C.GlobalEllipticParts := by
  intro A
  apply (measure fun B : CoefficientCase.{u,v,w,r} F => B.G.inductionRank).wf.induction A
  intro B ih hB
  have hall : ∀ δ ∈ B.C.ΔEell, B.ζ.GlobalPart B.V δ.1 := by
    rintro δ (⟨γ, hγ, hn⟩ | ⟨⟨e, d⟩, hd, hδ⟩)
    · rw [(transferRows B.D).2.1 γ δ (Finsupp.mem_support_iff.mpr hn)]
      exact global_ordinary hγ
    · obtain ⟨L, hL, hus⟩ := hR B hB e
      have hsmall := ih (B.auxiliary e L) ((coefficientRecursion B.C).1 e) hL
      exact htr B hB e d δ hδ (hsmall.1 d.val (((hus d).1.mp hd).1))
  refine ⟨hall, ?_⟩
  rintro γ ⟨δ, hδ, hn⟩
  rw [(transferRows B.D).1 δ γ (Finsupp.mem_support_iff.mpr hn)]
  exact hall δ hδ

private theorem image_polynomials {C : CoefficientFamilies.{u,v,w,r} D}
    (h : C.GlobalEllipticParts) : C.EllipticImagePolynomials := by
  intro x hx _ δ hδ _
  obtain ⟨a, ha⟩ := (h.1 δ (Or.inr ⟨x, hx, hδ⟩)).weylTuple_image
  obtain ⟨y, hy, he⟩ := Set.singleton_subset_iff.mp ha.symm.subset
  exact ⟨y, hy, a, he⟩

private theorem active_rational {C : CoefficientFamilies.{u,v,w,r} D}
    (h : C.GlobalEllipticParts) (hi : C.EllipticInputs) :
    ∀ p ∈ C.activeEllipticParts, ζ.RationalAdmissible S p := by
  rintro p ⟨ha, hb⟩
  have hp : ζ.GlobalPart S p := by
    rcases hb with hA | hB
    · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hA
      exact global_ordinary (hi.1 ⟨p, j⟩ (Finsupp.mem_support_iff.mp hj)).1
    · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hB
      have hx' := (hi.2 x.val.1 (Finsupp.mem_support_iff.mp hx)).1
      exact h.1 ⟨p, x.val.2⟩ (Or.inr ⟨x.val.1, hx', x.property⟩)
  obtain ⟨a, he⟩ := hp.weylTuple_image
  exact ⟨a, Admissible.mono ha he.symm.subset, fun x hx =>
    Set.mem_singleton_iff.mp (he.subset ⟨x, hx, rfl⟩)⟩

theorem ellipticRationality : EllipticRationalityStatement.{u,v,w,r} := by
  intro K _ _
  constructor
  · intro _ _ _ _ _ h
    exact h.weylTuple_image
  · intro R hR htr A hA
    have h := global_extended hR htr A hA
    exact ⟨h, image_polynomials h, active_rational h⟩

end Langlands.Stabilization.Geometric
