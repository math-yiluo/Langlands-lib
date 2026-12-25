import Langlands.Stabilization.Geometric.UnipotentProductSupport
import Langlands.Stabilization.Geometric.JordanLocalizationProof
import Langlands.Stabilization.Geometric.RationalTorusFibreProof
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V S : Finset (Place F)}

/-- Glue both the component tags and their points at two disjoint sets of places. -/
private theorem glue_points [DecidableEq (Place F)] (h : V ⊆ S) (x : G.Points V)
    (y : G.Points (S \ V)) : ∃ z : G.Points S,
      G.restrictPoints h z = x ∧ G.restrictPoints Finset.sdiff_subset z = y := by
  let T := fun v : Place F => Σ i, ((G.localGroup v).component i).points
  let pack (W : Finset (Place F)) (a : ∀ v : W, T v.val) : G.Points W :=
    ⟨fun v => (a v).1, fun v => (a v).2⟩
  let a : ∀ v : S, T v.val := fun v =>
    if hv : v.val ∈ V then ⟨x.1 ⟨_, hv⟩, x.2 ⟨_, hv⟩⟩
    else ⟨y.1 ⟨_, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩,
      y.2 ⟨_, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩⟩
  refine ⟨pack S a, ?_, ?_⟩
  · change pack V (fun v => a ⟨v.val, h v.property⟩) = pack V (fun v => ⟨x.1 v, x.2 v⟩)
    apply congrArg (pack V)
    funext v
    exact dite_eq_left v.property
  · change pack (S \ V) (fun v => a ⟨v.val, Finset.sdiff_subset v.property⟩) =
      pack (S \ V) (fun v => ⟨y.1 v, y.2 v⟩)
    apply congrArg (pack (S \ V))
    funext v
    exact dite_eq_right (Finset.mem_sdiff.mp v.property).2

private theorem jordan_at_point {c d : Set (G.Points S)}
    (hc : Z.HasSemisimpleClass (Z.domain S) c d) {j : G.Indices S} {x : G.ComponentPoints S j}
    (hx : (⟨j, x⟩ : G.Points S) ∈ c) : ∃ s, JordanPair G j x s := by
  obtain ⟨k, y, s, rfl, _, hs⟩ := hc
  obtain ⟨z, g, he⟩ := hx
  obtain rfl : k = j := (congrArg Sigma.fst he).symm
  rw [eq_of_heq (Sigma.mk.inj he).2]
  exact ⟨_, JordanPair.translate hs z g⟩

/-- Membership in the central torus at just the places of `V` is constant
on a semisimple class at `S`. No restriction of height domains is needed. -/
private theorem range_on_subset (h : V ⊆ S) {c : ζ.SS S} {p q : G.Points S}
    (hp : p ∈ c.val) (hq : q ∈ c.val) :
    (G.restrictPoints h p).2 ∈ (Z.embedAt V (G.restrictPoints h p).1).range ↔
      (G.restrictPoints h q).2 ∈ (Z.embedAt V (G.restrictPoints h q).1).range := by
  obtain ⟨j, x, hx, _⟩ := c.property
  rw [hx] at hp hq
  let i : G.Indices V := fun v => j ⟨_, h v.property⟩
  let y : G.ComponentPoints V i := fun v => x.val ⟨_, h v.property⟩
  have aux (r : G.Points S) (hr : r ∈ Z.orbit (Z.domain S) j x.val) :
      (G.restrictPoints h r).2 ∈ (Z.embedAt V (G.restrictPoints h r).1).range ↔
        y ∈ (Z.embedAt V i).range := by
    obtain ⟨z, g, rfl⟩ := hr
    let w : Z.Points V := fun v => z ⟨_, h v.property⟩
    let a : G.ComponentPoints V i := fun v => g.val ⟨_, h v.property⟩
    change Z.embedAt V i w * MulAut.conj a y ∈ (Z.embedAt V i).range ↔ _
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨w⁻¹ * u, ?_⟩
      apply (MulAut.conj a).injective
      rw [conj_embedAt, map_mul, map_inv, hu, inv_mul_cancel_left]
    · rintro ⟨u, hu⟩
      exact ⟨w * u, by rw [← hu, conj_embedAt, map_mul]⟩
  exact (aux p hp).trans (aux q hq).symm

private theorem rational_part {i : G.Index} {x s : (G.component i).points}
    (hs : (G.component i).HasSemisimplePart x s) {c d : Set (G.Points S)}
    (hc : Z.HasSemisimpleClass (Z.domain S) c d)
    (hx : (⟨G.indices S i, G.rationalAt S i x⟩ : G.Points S) ∈ c) :
    (⟨G.indices S i, G.rationalAt S i s⟩ : G.Points S) ∈ d := by
  obtain ⟨t, ht⟩ := jordan_at_point hc hx
  have he : G.rationalAt S i s = t := by
    funext v
    exact jordanLocalization ((G.localization v.val).component i) x s (t v) hs (ht v)
  rw [he]
  exact hc.mem_iff.mpr ⟨_, hx, ht⟩

variable [DecidableEq (Place F)] {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
  {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}

private theorem product_representative (P : UnramifiedProduct DV DS) (c : ζ.OrbitalClass V)
    (k : Z.unramifiedClasses V S) :
    ∃ p : G.Points S, p ∈ (DS.semisimple (DS.orbital (P.productClass c k))).val ∧
      G.restrictPoints P.subset p ∈ (DV.semisimple (DV.orbital c)).val := by
  obtain ⟨j, x, _, hx, _⟩ := DV.orbitalPart c
  have hx' : (⟨j, x.val⟩ : G.Points V) ∈ c.val := by
    rw [hx]
    exact ⟨1, 1, by simp⟩
  obtain ⟨q, hq, _⟩ := k.property.2
  obtain ⟨⟨i, y⟩, hv, hw⟩ := glue_points P.subset ⟨j, x.val⟩ q
  have hy : G.restrictPoints P.subset ⟨i, y⟩ ∈ c.val := hv.symm ▸ hx'
  have hy' := P.productClass_mem c k ⟨i, y⟩ hy (hw.symm ▸ hq)
  have he := DS.orbitalPart (P.productClass c k)
  obtain ⟨s, hs⟩ := jordan_at_point he hy'
  refine ⟨⟨i, s⟩, he.mem_iff.mpr ⟨y, hy', hs⟩, ?_⟩
  exact (DV.orbitalPart c).mem_iff.mpr
    ⟨_, hy, fun v => hs ⟨_, P.subset v.property⟩⟩

theorem GlobalCentralTorus.UnramifiedProduct.unipotent_original
    (P : UnramifiedProduct DV DS) (c : ζ.OrbitalClass V) (k : Z.unramifiedClasses V S)
    (h : DS.orbital (P.productClass c k) ∈ DS.Γunip) : DV.orbital c ∈ DV.Γunip := by
  obtain ⟨p, hp, hp'⟩ := product_representative P c k
  obtain ⟨z, hz⟩ := (isIdentityClass_iff_mem_range hp).mp h
  apply (isIdentityClass_iff_mem_range hp').mpr
  refine ⟨fun v => z ⟨_, P.subset v.property⟩, ?_⟩
  funext v
  exact congrFun hz ⟨_, P.subset v.property⟩

theorem GlobalCentralTorus.UnramifiedProduct.unipotent_of_elliptic
    (P : UnramifiedProduct DV DS) (c : ζ.OrbitalClass V) (k : Z.unramifiedClasses V S)
    (he : DS.orbital (P.productClass c k) ∈ DS.Γell) (h : DV.orbital c ∈ DV.Γunip) :
    DS.orbital (P.productClass c k) ∈ DS.Γunip := by
  obtain ⟨p, hp, hp'⟩ := product_representative P c k
  obtain ⟨d, hd, he'⟩ := he
  obtain rfl := DS.orbital.injective he'
  obtain ⟨i, x, s, hs, _, hx, _⟩ := hd
  have ht := rational_part hs (DS.orbitalPart (P.productClass c k)) hx
  have hv := (range_on_subset P.subset hp ht).mp ((isIdentityClass_iff_mem_range hp').mp h)
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have hV : V.Nonempty := ⟨_, TV.arch w⟩
  apply (isIdentityClass_iff_mem_range ht).mpr
  exact (Z.rationalAt_mem_range_iff (hV.mono P.subset) i s).mpr
    ((Z.rationalAt_mem_range_iff hV i s).mp hv)

theorem unipotentProductSupport : UnipotentProductSupportStatement.{u,v,w,r,t} := by
  intro F _ _ _ A S Y
  refine ⟨Y.P.unipotent_original, Y.P.unipotent_of_elliptic, ?_, ?_⟩
  · intro B Q y
    apply Y.P.unipotent_original _ (Q.added y)
    rw [← Q.factors]
    exact Q.unip y
  · intro hY e hμ k hk
    obtain ⟨c, _, rfl⟩ := hY.2 e k hk
    have he : Y.I.product (A.D.orbital c) k = Y.D.orbital (Y.P.productClass c k) :=
      Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
        ((Y.I.pair_eq _ _).symm.trans (Y.P.pair_orbital c k))
    rw [he] at hk ⊢
    exact Y.P.unipotent_of_elliptic c k hk hμ

end Langlands.Stabilization.Geometric
