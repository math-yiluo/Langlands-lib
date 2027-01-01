import Langlands.Stabilization.Descent.DescentCopies
import Langlands.Endoscopy.Weighted.PairedRootScaling
import Mathlib.RingTheory.Flat.Localization

/-! # Relative component orbits and their Cartan matrices -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise

namespace Langlands.Stabilization.Descent

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentStrict

namespace DescentGeometry

variable {F : Type} [Field F] {G B : Pinned F} {i j : Vertex B}

private theorem component_eq_of_mem (h : j ∈ component i) : component j = component i := by
  apply Set.ext
  intro k
  exact ⟨fun h' => Relation.EqvGen.trans _ _ _ h h',
    fun h' => Relation.EqvGen.trans _ _ _ (.symm _ _ h) h'⟩

private theorem card_copyOrbit (R : Reduction i) : Nat.card ↥(copyOrbit R) = R.copies := by
  let _ := rootAction B
  let V := MulAction.stabilizer (Gal F) R.cycle
  -- The stabilizer for the restricted action is the subgroup used in relIndex.
  change Nat.card ↥(MulAction.orbit V (componentSet i)) =
    (MulAction.stabilizer V (componentSet i)).index
  rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]

private def translate (T : Triple G B) (σ : Gal F) (i : Vertex B) : Vertex B :=
  ⟨(B.pin.galoisAction σ).indexEquiv i.val, (T.galois σ).2.1.le ⟨i.val, i.property, rfl⟩⟩

private theorem translate_mem (T : Triple G B) (σ : Gal F) (h : j ∈ component i) :
    translate T σ j ∈ component (translate T σ i) := by
  change Relation.EqvGen (fun x y : Vertex B => B.datum.datum.pairing x.val y.val ≠ 0) i j at h
  induction h with
  | rel x y h =>
    apply Relation.EqvGen.rel
    exact fun he => h ((B.pin.galoisAction σ).toHom.pairing.symm.trans he)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem translate_inv (T : Triple G B) (σ : Gal F) (i : Vertex B) :
    translate T σ⁻¹ (translate T σ i) = i := by
  let _ := rootAction B
  exact Subtype.ext (inv_smul_smul σ i.val)

/-- The image is the whole component at any translated vertex. -/
private theorem image_component (T : Triple G B) (σ : Gal F) (j : component i) :
    (B.pin.galoisAction σ).indexEquiv '' componentSet i = componentSet (translate T σ j.val) := by
  unfold componentSet
  rw [component_eq_of_mem (translate_mem T σ j.property)]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨translate T σ x, translate_mem T σ hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := translate_mem T σ⁻¹ hx
    rw [translate_inv] at hx'
    refine ⟨_, ⟨_, hx', rfl⟩, ?_⟩
    let _ := rootAction B
    exact smul_inv_smul σ x.val

private theorem act_root (D : BasedDatum) (a : D.datum.Aut) (x : D.I) :
    a.weightEquiv.baseChange ℤ ℚ _ _ (ratMap D.X (D.datum.root x)) =
      ratMap D.X (D.datum.root (a.indexEquiv x)) :=
  congrArg (ratMap D.X) (a.toHom.root_weightMap_apply _ _ x)

/-- Independent simple roots have distinct rational lines. -/
private theorem scale_unique (D : BasedDatum) {x y : D.I} (hx : x ∈ D.simple) (hy : y ∈ D.simple)
    {p q : ℚ} (hp : p ≠ 0)
    (he : p • ratMap D.X (D.datum.root x) = q • ratMap D.X (D.datum.root y)) : p = q := by
  let v (z : D.simple) := ratMap D.X (D.datum.root z.val)
  have hlin : LinearIndependent ℚ v :=
    Module.Flat.linearIndependent_one_tmul (S := ℚ) D.base.linearIndepOn_root.linearIndependent
  have hxy := hlin.eq_of_smul_apply_eq_smul_apply p q ⟨x, hx⟩ ⟨y, hy⟩ hp he
  have h : p • v ⟨x, hx⟩ = q • v ⟨y, hy⟩ := he
  rw [hxy] at h
  exact hlin.smul_left_injective _ h

private theorem translate_scale (T : Triple G B) (σ : Gal F) (i : Vertex B) :
    T.b ((B.pin.galoisAction σ).indexEquiv i.val) = T.b i.val := by
  have he := (T.galois σ).2.2.1 (ratMap B.datum.X (B.datum.datum.root i.val))
  rw [(T.roots i.val).2, map_smul, act_root G.datum (G.pin.galoisAction σ) (T.τ i.val),
    act_root B.datum (B.pin.galoisAction σ) i.val, (T.roots _).2] at he
  have hx := (T.simple i.val).mp i.property
  exact (scale_unique G.datum ((T.galois σ).1.le ⟨_, hx, rfl⟩)
    ((T.simple _).mp (translate T σ i).property) (T.roots i.val).1.ne' he).symm

private theorem scaled_pairing (T : Triple G B) (x y : B.datum.I) :
    T.b x * (G.datum.datum.pairing (T.τ x) (T.τ y) : ℚ) =
      T.b y * (B.datum.datum.pairing x y : ℚ) := by
  have he := T.j.transpose (ratMap B.datum.X (B.datum.datum.root x))
    (ratMap G.datum.Y (G.datum.datum.coroot (T.τ y)))
  rw [(T.roots x).2, T.coroots y, map_smul, LinearMap.smul_apply, map_smul,
    Endoscopy.Weighted.PairedCut.pairing_rat, Endoscopy.Weighted.PairedCut.pairing_rat] at he
  exact he

private theorem copies_exist (T : Triple G B) (R : Reduction i)
    (e : Fin R.copies ≃ ↥(copyOrbit R)) : Nonempty (Copies T R) := by
  have rep (d : Fin R.copies) : ∃ σ : MulAction.stabilizer (Gal F) R.cycle,
      (e d).val = (B.pin.galoisAction σ.val).indexEquiv '' componentSet i := by
    obtain ⟨σ, hσ⟩ := (e d).property
    exact ⟨σ, hσ.symm⟩
  choose σ hσ using rep
  let v (d : Fin R.copies) (x : component i) := translate T (σ d).val x.val
  have orbit_eq (d : Fin R.copies) (x : component i) : (e d).val = componentSet (v d x) :=
    (hσ d).trans (image_component T (σ d).val x)
  have same {d f : Fin R.copies} {x y : component i}
      (h : component (v d x) = component (v f y)) : d = f := by
    apply e.injective
    apply Subtype.ext
    rw [orbit_eq d x, orbit_eq f y, componentSet, componentSet, h]
  have second (d f : Fin R.copies) (x y : component i) :
      B.datum.datum.pairing (v d x).val (v f y).val =
        if d = f then B.datum.datum.pairing x.val.val y.val.val else 0 := by
    by_cases h : d = f
    · subst f
      rw [ite_eq_left rfl]
      exact (B.pin.galoisAction (σ d).val).toHom.pairing
    rw [ite_eq_right h]
    by_contra hn
    exact h (same (component_eq_of_mem (Relation.EqvGen.rel _ _ hn)).symm)
  have scale (d : Fin R.copies) (x : component i) : T.b (v d x).val = T.b x.val.val :=
    translate_scale T (σ d).val x.val
  refine ⟨⟨e, σ, hσ, fun d x => (v d x).property, ?_, scale, second, ?_⟩⟩
  · rintro ⟨d, x⟩ ⟨f, y⟩ h
    have hv : v d x = v f y := Subtype.ext h
    have hd : d = f := same (congrArg component hv)
    subst f
    have hxy : x = y :=
      Subtype.ext (Subtype.ext ((B.pin.galoisAction (σ d).val).indexEquiv.injective h))
    rw [hxy]
  · intro d f x y
    change G.datum.datum.pairing (T.τ (v d x).val) (T.τ (v f y).val) = _
    apply Int.cast_injective (α := ℚ)
    apply mul_left_cancel₀ (T.roots (v d x).val).1.ne'
    rw [scaled_pairing T (v d x).val (v f y).val, scale, scale, second]
    by_cases h : d = f
    · rw [ite_eq_left h, ite_eq_left h, scaled_pairing]
    · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero, mul_zero, mul_zero]

end DescentGeometry

open DescentGeometry

theorem descentCopies : DescentCopiesStatement := by
  intro F _ G B T i
  constructor
  · intro j hj
    have h := component_eq_of_mem hj
    refine ⟨h, ?_, ?_⟩
    · rw [signedComponent, signedComponent, h]
    · rw [fixer, fixer, h]
  · intro R
    have hc := card_copyOrbit R
    exact ⟨hc, copies_exist T R (Finite.equivFinOfCardEq hc).symm⟩

end Langlands.Stabilization.Descent
