import Langlands.Endoscopy.Weighted.DescentCorootData
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof

/-! # The two annihilator descriptions of the intersections in (20) -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard FixedCenterCharacters Multiplicative LocalDuality

namespace DescentCorootData

section Lattice

variable {Γ : Type*} [Group Γ] {E : BasedDatum.{0,0,0}}

/-- Restriction to the connected fixed centre is invariant under the action. -/
theorem restrict_coweight_symm (s : Γ →* basedAutomorphisms E.datum E.base) (γ : Γ) (y : E.Y) :
    restrict E ((basedAutomorphisms E.datum E.base).subtype.comp s)
        ((s γ).val.coweightEquiv.symm y) =
      restrict E ((basedAutomorphisms E.datum E.base).subtype.comp s) y := by
  apply Subtype.ext
  change (relations E _).mkQ (ratMap E.Y _) = (relations E _).mkQ (ratMap E.Y y)
  refine ((Submodule.Quotient.eq _).mpr ?_).symm
  apply Submodule.mem_sup_left
  apply Submodule.subset_span
  refine ⟨γ, ratMap E.Y y, ?_⟩
  rfl

/-- A character kills the image of an integral coroot lattice exactly when it
kills the images of the coroots. -/
theorem mem_latticeAnnihilator_image (s : Γ →* E.datum.Aut) {A : BasedDatum} (a : A.Y →+ E.Y)
    (t : TorusPoints (X E s)) :
    t ∈ latticeAnnihilator (image E s A a) ↔
      ∀ i, t (ofAdd (restrict E s (a (A.datum.coroot i)))) = 1 := by
  constructor
  · intro h i
    apply h
    rw [Multiplicative.mem_toSubgroup]
    exact ⟨A.datum.coroot i, Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩, rfl⟩
  · intro h k hk
    rw [Multiplicative.mem_toSubgroup] at hk
    obtain ⟨x, hx, hk⟩ := hk
    rw [← ofAdd_toAdd k, ← hk]
    have hx' : x ∈ Submodule.span ℤ (A.datum.coroot '' Set.univ) := hx
    clear hk hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, _, rfl⟩ := hy
      exact h i
    | zero => rw [map_zero, ofAdd_zero, map_one]
    | add y z _ _ hy hz => rw [map_add, ofAdd_add, map_mul, hy, hz, one_mul]
    | smul n y _ hy => rw [map_zsmul, ofAdd_zsmul, map_zpow, hy, one_zpow]

/-- Pullback along a surjective character map is injective on complex points. -/
theorem dualProjection_injective {D H : BasedDatum.{0,0,0}} {q : D.Y →+ H.Y}
    (hq : Function.Surjective q) : Function.Injective (dualProjection (D := H) (E := D) q) := by
  intro κ κ' h
  refine MonoidHom.ext fun y => ?_
  obtain ⟨x, hx⟩ := hq y.toAdd
  have := DFunLike.congr_fun h (ofAdd x)
  change κ (ofAdd (q x)) = κ' (ofAdd (q x)) at this
  rwa [hx] at this

end Lattice

variable {D Dbar E L H A B : BasedDatum.{0,0,0}}
    {Γ : Type*} [Group Γ] [Finite Γ] {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
    {iE : DualTorusPlacement D E} {iL : DualTorusPlacement D L} {iH : DualPlacement Dbar H}
    {sE : Γ →* basedAutomorphisms E.datum E.base}
    {sL : Γ →* basedAutomorphisms L.datum L.base}
    {sH : Γ →* basedAutomorphisms H.datum H.base}
    {f : Dbar.Y →+ D.Y} {M : LeviPair ρ}

/-- The first intersection in (20): the annihilator of `S₁` is carried onto the
placed fixed centre of `L` inside the connected fixed centre of `E`. -/
theorem map_latticeAnnihilator_S₁ (c : DescentCorootData iE iL iH sE sL sH f M)
    (hrange : (iE.fixedEvaluation sE).range = dualNeutral D (iE.fixedCenter sE)) :
    (latticeAnnihilator c.S₁).map (iE.fixedEvaluation sE) =
      iL.fixedCenter sL ⊓ dualNeutral D (iE.fixedCenter sE) := by
  let r := restrict E ((basedAutomorphisms E.datum E.base).subtype.comp sE)
  let lam : TorusPoints (X E ((basedAutomorphisms E.datum E.base).subtype.comp sE)) →
      DualTorus L := fun t => t.comp (r.comp c.u.toAddMonoidHom).toMultiplicative
  have hlam (t) : iL.onTorus (lam t) = iE.fixedEvaluation sE t := by
    refine MonoidHom.ext fun y => ?_
    change t (ofAdd (r (c.u (iL.characters y.toAdd)))) = t (ofAdd (r (iE.characters y.toAdd)))
    rw [c.common]
  have hmem (t) : lam t ∈ pinnedFixedCentre L sL ↔ t ∈ latticeAnnihilator c.S₁ := by
    rw [S₁, mem_latticeAnnihilator_image]
    constructor
    · rintro ⟨hc, -⟩ i
      have hi : c.e₁ (A.datum.coroot i) ∈ c.u '' Set.range L.datum.coroot := by
        rw [c.coroots₁]
        exact ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hi
      change t (ofAdd (r (c.e₁ (A.datum.coroot i)))) = 1
      rw [← hj]
      exact hc j
    · intro h
      refine ⟨fun j => ?_, fun γ => ?_⟩
      · have hj : c.u (L.datum.coroot j) ∈ c.e₁ '' Set.range A.datum.coroot := by
          rw [← c.coroots₁]
          exact ⟨_, ⟨j, rfl⟩, rfl⟩
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hj
        change t (ofAdd (r (c.u (L.datum.coroot j)))) = 1
        rw [← hi]
        exact h i
      · refine MonoidHom.ext fun y => ?_
        change t (ofAdd (r (c.u ((sL γ).val.coweightEquiv y.toAdd)))) =
          t (ofAdd (r (c.u y.toAdd)))
        conv_rhs => rw [← (sL γ).val.coweightEquiv.symm_apply_apply y.toAdd, c.actionL]
        rw [restrict_coweight_symm]
  rw [← hrange]
  ext κ
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range,
    DualTorusPlacement.fixedCenter]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨lam t, (hmem t).mpr ht, hlam t⟩, t, rfl⟩
  · rintro ⟨⟨l, hl, rfl⟩, t, ht⟩
    refine ⟨t, (hmem t).mp ?_, ht⟩
    have : l = lam t := dualProjection_injective iL.onto ((hlam t).trans ht).symm
    exact this ▸ hl

/-- The second intersection in (20): the annihilator of `S₂` is carried onto the
inverse image of the full fixed centre of `H` under the barred projection,
inside the connected fixed centre of `E`. -/
theorem map_latticeAnnihilator_S₂ (c : DescentCorootData iE iL iH sE sL sH f M)
    (hrange : (iE.fixedEvaluation sE).range = dualNeutral D (iE.fixedCenter sE)) :
    (latticeAnnihilator c.S₂).map (iE.fixedEvaluation sE) =
      (iH.fixedCenter sH).comap (dualProjection f) ⊓ dualNeutral D (iE.fixedCenter sE) := by
  let r := restrict E ((basedAutomorphisms E.datum E.base).subtype.comp sE)
  let g : H.Y →+ E.Y := iE.characters.comp (f.comp c.v.toAddMonoidHom)
  let lam : TorusPoints (X E ((basedAutomorphisms E.datum E.base).subtype.comp sE)) →
      DualTorus H := fun t => t.comp (r.comp g).toMultiplicative
  have hlam (t) : iH.onTorus (lam t) = dualProjection f (iE.fixedEvaluation sE t) := by
    refine MonoidHom.ext fun y => ?_
    change t (ofAdd (r (iE.characters (f (c.v (iH.characters y.toAdd)))))) =
      t (ofAdd (r (iE.characters (f y.toAdd))))
    rw [c.barred]
  have hmem (t) : lam t ∈ pinnedFixedCentre H sH ↔ t ∈ latticeAnnihilator c.S₂ := by
    rw [S₂, mem_latticeAnnihilator_image]
    constructor
    · rintro ⟨hc, -⟩ i
      have hi : c.e₂ (B.datum.coroot i) ∈ c.v '' Set.range H.datum.coroot := by
        rw [c.coroots₂]
        exact ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hi
      change t (ofAdd (r (iE.characters (f (c.e₂ (B.datum.coroot i)))))) = 1
      rw [← hj]
      exact hc j
    · intro h
      refine ⟨fun j => ?_, fun γ => ?_⟩
      · have hj : c.v (H.datum.coroot j) ∈ c.e₂ '' Set.range B.datum.coroot := by
          rw [← c.coroots₂]
          exact ⟨_, ⟨j, rfl⟩, rfl⟩
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hj
        change t (ofAdd (r (iE.characters (f (c.v (H.datum.coroot j)))))) = 1
        rw [← hi]
        exact h i
      · refine MonoidHom.ext fun y => ?_
        change t (ofAdd (r (iE.characters (f (c.v ((sH γ).val.coweightEquiv y.toAdd)))))) =
          t (ofAdd (r (iE.characters (f (c.v y.toAdd)))))
        conv_rhs => rw [← (sH γ).val.coweightEquiv.symm_apply_apply y.toAdd, c.actionH]
        rw [restrict_coweight_symm]
  rw [← hrange]
  ext κ
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.mem_range,
    DualPlacement.fixedCenter]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨lam t, (hmem t).mpr ht, hlam t⟩, t, rfl⟩
  · rintro ⟨⟨l, hl, hlκ⟩, t, rfl⟩
    refine ⟨t, (hmem t).mp ?_, rfl⟩
    have : l = lam t := dualProjection_injective iH.onto (hlκ.trans (hlam t).symm)
    exact this ▸ hl

/-- The statement follows from injectivity of evaluation and the description of
its image as the connected fixed centre. -/
theorem annihilators_of_evaluation (c : DescentCorootData iE iL iH sE sL sH f M)
    (hinj : Function.Injective (iE.fixedEvaluation sE))
    (hrange : (iE.fixedEvaluation sE).range = dualNeutral D (iE.fixedCenter sE)) :
    DescentCorootAnnihilatorsStatement c :=
  ⟨hinj, hrange, map_latticeAnnihilator_S₁ c hrange, map_latticeAnnihilator_S₂ c hrange⟩

/-- The statement as a consequence of the placed fixed centre equations for `E`. -/
theorem annihilators_of_placedFixedCenter (c : DescentCorootData iE iL iH sE sL sH f M)
    (h : PlacedFixedCenterStatement iE sE) : DescentCorootAnnihilatorsStatement c :=
  annihilators_of_evaluation c h.2.2.2.2.1 h.2.2.2.2.2

end DescentCorootData

variable {D Dbar E L H A B : BasedDatum.{0,0,0}}
    {Γ : Type*} [Group Γ] [Finite Γ] {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
    {iE : DualTorusPlacement D E} {iL : DualTorusPlacement D L} {iH : DualPlacement Dbar H}
    {sE : Γ →* basedAutomorphisms E.datum E.base}
    {sL : Γ →* basedAutomorphisms L.datum L.base}
    {sH : Γ →* basedAutomorphisms H.datum H.base}
    {f : Dbar.Y →+ D.Y} {M : LeviPair ρ}

/-- Waldspurger §6.3 p. 170: evaluation embeds the character points of the
connected fixed centre, and carries the annihilators of the two integral
coroot images onto the two intersections in (20). -/
theorem descentCorootAnnihilators (c : DescentCorootData iE iL iH sE sL sH f M) :
    DescentCorootAnnihilatorsStatement c :=
  DescentCorootData.annihilators_of_placedFixedCenter c (placedFixedCenter iE sE)

end Langlands.Endoscopy.Weighted
