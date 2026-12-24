import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetInclusion
import Langlands.Endoscopy.Weighted.FacetRadicalProof

/-! # Inherited geometric Lie coordinates on same-torus subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.Subsystem

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {j : H ⟶ C.G} (h : C.Subsystem S j) {t : Transport R k}

local notation "K" => SeparableClosure F

include h in
theorem injective : Function.Injective (Lie.targetMapLinear j K) := by
  let : Mono j.hom.hom := h.closed.mono_overHom
  exact Lie.targetMapLinear_injective j K

include h in
private theorem exists_vector (x : ToralPoint D K × (S → K)) :
    ∃ Y, Lie.targetMapLinear j K Y = C.expand (x.1, insertRoots h.subset x.2) := by
  apply (h.lie x.1 _).mpr
  intro a ha
  simp [insertRoots, ha]

/-- The inverse image of the ambient expansion through the injective differential. -/
def expandLinear : (ToralPoint D K × (S → K)) →ₗ[K] Additive (lieKernel H K) where
  toFun x := (h.exists_vector x).choose
  map_add' x y := by
    apply h.injective
    rw [map_add, (h.exists_vector _).choose_spec, (h.exists_vector _).choose_spec,
      (h.exists_vector _).choose_spec, ← map_add]
    apply congrArg C.expand
    refine Prod.ext rfl ?_
    funext a
    by_cases ha : a.val ∈ S <;> simp [insertRoots, ha]
  map_smul' c x := by
    apply h.injective
    rw [map_smul, (h.exists_vector _).choose_spec, (h.exists_vector _).choose_spec,
      RingHom.id_apply, ← map_smul]
    apply congrArg C.expand
    refine Prod.ext rfl ?_
    funext a
    by_cases ha : a.val ∈ S <;> simp [insertRoots, ha]

theorem map_expandLinear (x : ToralPoint D K × (S → K)) :
    Lie.targetMapLinear j K (h.expandLinear x) = C.expand (x.1, insertRoots h.subset x.2) :=
  (h.exists_vector x).choose_spec

theorem bijective : Function.Bijective h.expandLinear := by
  constructor
  · intro x y he
    have hxy := congrArg (Lie.targetMapLinear j K) he
    rw [h.map_expandLinear, h.map_expandLinear] at hxy
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (C.expand.injective hxy)
    refine Prod.ext h₁ (funext fun a => ?_)
    have ha := congrFun h₂ (Set.inclusion h.subset a)
    simpa only [insertRoots_inclusion] using ha
  · intro Y
    obtain ⟨⟨X, z⟩, he⟩ := C.expand.surjective (Lie.targetMapLinear j K Y)
    have hz := (h.lie X z).mp ⟨Y, he.symm⟩
    refine ⟨(X, fun a => z (Set.inclusion h.subset a)), h.injective ?_⟩
    rw [h.map_expandLinear, ← he]
    apply congrArg C.expand
    refine Prod.ext rfl ?_
    funext a
    by_cases ha : a.val ∈ S
    · simp [insertRoots, ha, Set.inclusion]
    · simp [insertRoots, ha, hz a ha]

/-- The actual subgroup Lie algebra in coordinates inherited from the ambient chart. -/
def expand : (ToralPoint D K × (S → K)) ≃ₗ[K] Additive (lieKernel H K) :=
  LinearEquiv.ofBijective h.expandLinear h.bijective

theorem map_expand (X : ToralPoint D K) (z : S → K) :
    Lie.targetMapLinear j K (h.expand (X, z)) = C.expand (X, insertRoots h.subset z) :=
  h.map_expandLinear (X, z)

/-- Torus weights on the subgroup in these coordinates. -/
theorem adjoint_expand (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (b : GeometricLie.Points K H) (hb : b ≫ j.hom.hom = C.point a)
    (X : ToralPoint D K) (z : S → K) :
    adjoint H K b (h.expand (X, z)) =
      h.expand (X, fun i => (Lie.characterValue (C.L.weight (D.datum.root i)) a : K) * z i) := by
  apply h.injective
  rw [lieKernelHomLinear_adjoint, hb, h.map_expand, h.map_expand, C.adjoint_point_expand]
  apply congrArg C.expand
  refine Prod.ext rfl ?_
  funext i
  by_cases hi : i.val ∈ S <;> simp [insertRoots, hi]

include h in
/-- Detect a surviving root line by membership in the geometric differential image. -/
theorem root_mem_iff (a : R) :
    C.root a ∈ LinearMap.range (Lie.targetMapLinear j K) ↔ a.val ∈ S := by
  have he := Denominator.expand_symm_root C a
  rw [LinearEquiv.symm_apply_eq] at he
  rw [he, h.lie]
  constructor
  · intro hu
    by_contra ha
    have hzero := hu a ha
    simp at hzero
  · intro ha b hb
    have hne : b ≠ a := by rintro rfl; exact hb ha
    simp [hne]

include h in
/-- Stability of the subsystem under every tame operator follows from rationality. -/
theorem index_mem (ht : C.Realizes t) (τ : TameOperator k) {a : R} (ha : a.val ∈ S) :
    (t.index τ a).val ∈ S := by
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  obtain ⟨c, hc, hm⟩ := ht.multiplier τ σ hσ a
  have hn : c.val.val ≠ 0 := by
    intro he
    have hzero : c = 0 := Subtype.ext (Subtype.ext he)
    exact (t.residue τ a).ne_zero (hc.symm.trans (by rw [hzero, map_zero]))
  obtain ⟨Y, hY⟩ := (h.root_mem_iff a).mpr ha
  apply (h.root_mem_iff _).mp
  refine ⟨c.val.val⁻¹ • lieKernelMapLinear H σ.toAlgHom Y, ?_⟩
  rw [map_smul, lieKernelHomLinear_map, hY, ← Denominator.galois_smul_eq, hm,
    inv_smul_smul₀ hn]

/-- The common transport restricted to the surviving roots, before choosing
any pinning of the subgroup. -/
def transport (ht : C.Realizes t) : Transport S k where
  weight := t.weight
  index τ := by
    let u : S → S := fun a => ⟨(t.index τ (Set.inclusion h.subset a)).val,
      h.index_mem ht τ (a := Set.inclusion h.subset a) a.property⟩
    have hu : Function.Injective u := by
      intro a b hab
      apply Set.inclusion_injective h.subset
      apply (t.index τ).injective
      exact Subtype.ext (congrArg (fun i : S => i.val) hab)
    exact Equiv.ofBijective u ⟨hu, Finite.surjective_of_injective hu⟩
  root τ a := t.root τ (Set.inclusion h.subset a)
  shift τ a := t.shift τ (Set.inclusion h.subset a)
  residue τ a := t.residue τ (Set.inclusion h.subset a)

theorem restricts (ht : C.Realizes t) : t.Restricts (h.transport ht) h.subset :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem transport_eq (ht : C.Realizes t) {s : Transport S k} (hs : t.Restricts s h.subset) :
    h.transport ht = s := (h.restricts ht).unique hs

end Langlands.Endoscopy.Weighted.Facet.Chart.Subsystem
