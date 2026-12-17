import Langlands.Ngo.Local.PicardComponentDual
import Langlands.Ngo.Local.PicardDualProof

/-! # Duality on topological components via two small models -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme Langlands.Topology Representation Multiplicative

universe u v t r w w' l z

private theorem compare_quotients {X : Type w} {Y : Type w'} {Z : Type v}
    [Group X] [Group Y] [Group Z] (g : X →* Y) (a : X →* Z)
    (hg : Function.Surjective g) (ha : Function.Surjective a)
    (hk : ∀ x, g x = 1 ↔ a x = 1) :
    ∃! d : Y ≃* Z, ∀ x, d (g x) = a x := by
  let b : {f : X →* Z // g.ker ≤ f.ker} := ⟨a, fun x hx => (hk x).mp hx⟩
  let f := g.liftOfSurjective hg b
  have hf (x) : f (g x) = a x := g.liftOfRightInverse_comp_apply _ _ b x
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨x, rfl⟩ := hg x
    obtain ⟨y, rfl⟩ := hg y
    rw [hf, hf] at h
    rw [← div_eq_one, ← map_div, hk, map_div, div_eq_one]
    exact h
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := ha z
    exact ⟨g x, hf x⟩
  refine ⟨MulEquiv.ofBijective f ⟨hi, hs⟩, hf, ?_⟩
  intro d hd
  apply MulEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := hg y
  exact (hd x).trans (hf x).symm

private theorem descend_along_equiv {X Y : Type v} {P : Type w'} {k : Type z}
    [Group X] [Group Y] [Group P] [Field k]
    (b : X →* P) (a : X →* Y) (d : P ≃* Y) (hd : d.toMonoidHom.comp b = a)
    (κ : X →* kˣ) :
    (∃! χ : P →* kˣ, χ.comp b = κ) ↔ ∃! χ : Y →* kˣ, χ.comp a = κ := by
  let E : (P →* kˣ) ≃ (Y →* kˣ) :=
    { toFun := fun χ => χ.comp d.symm.toMonoidHom
      invFun := fun χ => χ.comp d.toMonoidHom
      left_inv := fun χ => MonoidHom.ext fun m => congrArg χ (d.symm_apply_apply m)
      right_inv := fun χ => MonoidHom.ext fun m => congrArg χ (d.apply_symm_apply m) }
  apply E.existsUnique_congr
  intro χ
  subst a
  have h : (E χ).comp (d.toMonoidHom.comp b) = χ.comp b :=
    MonoidHom.ext fun x => congrArg χ (d.symm_apply_apply (b x))
  rw [h]

private theorem realizes_of_exact (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (π : I →* D.datum.weylGroup) {K : Type v} [Field K] (j : CentreTorsionEquiv D π K)
    {P₀ : Type w} {P : Type w'} [Group P₀] [Group P] (g : P₀ →* P)
    (e : P₀ ≃* Multiplicative (cocharacterRep D π).Coinvariants)
    (hg : Function.Surjective g)
    (hk : ∀ x, g x = 1 ↔ coinvariantMap D π (e x).toAdd = 0)
    (hc : ∀ x, g x = 1 ↔ e x ∈ (centreToCoinvariants D π j).range) :
    RealizesPicardDual.{u,v,t,w,w',z} D π j g e := by
  let M := (cocharacterRep D π).Coinvariants
  let a := (Coinvariants.mk (cocharacterRep D π)).toAddMonoidHom
  let q : M →+ auxiliaryImage D π := (coinvariantMap D π).toAddMonoidHom.rangeRestrict
  let c := centreToCoinvariants D π j
  let b := g.comp (e.symm.toMonoidHom.comp a.toMultiplicative)
  have hq : Function.Surjective q := AddMonoidHom.rangeRestrict_surjective _
  have hqk (m : M) : q m = 0 ↔ coinvariantMap D π m = 0 := Subtype.ext_iff
  have hs : Function.Surjective (q.toMultiplicative.comp e.toMonoidHom) := by
    intro y
    obtain ⟨m, hm⟩ := hq y.toAdd
    refine ⟨e.symm (ofAdd m), ?_⟩
    change q.toMultiplicative (e (e.symm (ofAdd m))) = y
    rw [e.apply_symm_apply]
    exact congrArg ofAdd hm
  have he := compare_quotients g (q.toMultiplicative.comp e.toMonoidHom) hg hs
    (fun x => (hk x).trans (hqk (e x).toAdd).symm)
  obtain ⟨d, hd⟩ := he.exists
  have hcomp : d.toMonoidHom.comp b = (auxiliaryProjection D π).toMultiplicative := by
    apply MonoidHom.ext
    intro x
    refine (hd (e.symm (a.toMultiplicative x))).trans ?_
    change q.toMultiplicative (e (e.symm (a.toMultiplicative x))) = _
    rw [e.apply_symm_apply]
    rfl
  let c' : Additive (DiagonalComponents K (D.X ⧸ Q D)) →+ M := c.toAdditiveLeft
  have hcentre (m : M) : q m = 0 ↔ ∃ t, c' t = m := by
    have h := (hk (e.symm (ofAdd m))).symm.trans (hc (e.symm (ofAdd m)))
    rw [e.apply_symm_apply] at h
    exact (hqk m).trans h
  have hdual := picardDual.{u,v,t,z} D π
  obtain ⟨_, ⟨_, himm, hfield, hcomplex, hann⟩, _⟩ := hdual.2 q hq hqk
  refine ⟨small_of_injective e.injective, small_of_injective d.injective, he, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hc]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, (congrArg e.symm ht).trans (e.symm_apply_apply x)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, (e.apply_symm_apply (c t)).symm⟩
  · intro k _ _ κ
    exact (descend_along_equiv b _ d hcomp κ).trans (hfield κ)
  · intro κ
    exact (descend_along_equiv b _ d hcomp κ).trans (hcomplex κ)
  · intro A
    have h₀ := hdual.1 (AddMonoidHom.id M) Function.bijective_id A
    have h := @hann M (Additive (DiagonalComponents K (D.X ⧸ Q D))) _ _
      (AddMonoidHom.id M) q c' Function.bijective_id rfl hcentre A
    exact ⟨h₀.2.1, h.1, (himm A).2.1, h.2.1, h₀.2.2, h.2.2⟩

private theorem lift_central_character {K Z : Type v} [Field K] [IsAlgClosed K]
    [AddCommGroup Z] (z : DiagonalComponents K Z) :
    ∃ χ : Multiplicative Z →* (PowerSeries K)ˣ, diagonalComponentProjection K Z
      ((Units.map (PowerSeries.constantCoeff : PowerSeries K →+* K).toMonoidHom).comp χ) = z := by
  obtain ⟨ψ, rfl⟩ := diagonalComponentProjection_surjective z
  refine ⟨(Units.map (PowerSeries.C : K →+* PowerSeries K).toMonoidHom).comp ψ, ?_⟩
  apply congrArg (diagonalComponentProjection K Z)
  exact MonoidHom.ext fun m => Units.ext (PowerSeries.constantCoeff_C (ψ m).val)

theorem picardComponentDual : PicardComponentDualStatement.{u,v,t,r,w,w',l,z} := by
  intro K L _ _ _ _ _ _ _ D I _ θ π C _ _ ρ y b
  let _ := discResidue K
  intro s hb hformula τ O F res M f hf H G _ _ _ _ _ _ T _ δ p hp g boundary hg hexact e hboundary
  obtain ⟨j, hj, _⟩ := hformula.2
  obtain ⟨_, _, _, hcentral, hkernel⟩ :=
    hj.2 f (fun d ζ i hζ hi x => hf x d ζ i hζ hi)
  have hmap (x) : g x = 1 ↔ e x ∈ boundary.range.map e.toMonoidHom := by
    rw [hexact x]
    constructor
    · exact fun h => ⟨x, h, rfl⟩
    · rintro ⟨x', hx', he⟩
      exact (e.injective he) ▸ hx'
  have hk (x) : g x = 1 ↔ coinvariantMap D π (e x).toAdd = 0 :=
    (hmap x).trans ((hboundary (e x).toAdd).trans (hkernel (e x).toAdd).symm)
  have hrange : boundary.range.map e.toMonoidHom = (centreToCoinvariants D π j).range := by
    apply Subgroup.ext
    intro m
    refine (hboundary m.toAdd).trans ?_
    constructor
    · rintro ⟨χ, hχ⟩
      exact ⟨_, (hcentral χ).symm.trans hχ⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨χ, hχ⟩ := lift_central_character z
      exact ⟨χ, (hcentral χ).trans (congrArg (centreToCoinvariants D π j) hχ)⟩
  refine ⟨hk, j, ⟨hf, hj.1⟩, hrange, realizes_of_exact D π j g e hg hk ?_⟩
  intro x
  rw [← hrange]
  exact hmap x

end Langlands.Ngo.Local
