import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetInclusion

/-! # Actual pullback Lie quotients for same-torus subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GeometricLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {j : H ⟶ C.G} {t : Transport R k} {s : Transport S k} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F

namespace Subsystem

variable (h : C.Subsystem S j) (ht : C.Realizes t) (hs : t.Restricts s h.subset)
  (f : C.Coordinates)

include h in
/-- Vectors in the image have zero coordinates on every omitted root. -/
theorem coords_zero (Y : RationalLie.Space H) (a : R) (ha : a.val ∉ S) :
    (f.coords (Lie.targetMapLinear j F Y)).2 a = 0 := by
  have he := f.spec (Lie.targetMapLinear j F Y)
  have hmem : C.expand (B.geometricPoint (f.coords (Lie.targetMapLinear j F Y)).1,
      fun b => ((f.coords (Lie.targetMapLinear j F Y)).2 b).val) ∈
      LinearMap.range (Lie.targetMapLinear j K) :=
    ⟨lieKernelMapLinear H (Algebra.ofId F K) Y,
      (lieKernelHomLinear_map j (Algebra.ofId F K) Y).trans he.symm⟩
  exact Subtype.ext ((h.lie _ _).mp hmem a ha)

include h ht hs in
/-- Zeroing the omitted coordinates of a rational vector again gives a
rational vector, in the image of the given subgroup. -/
theorem exists_projection (X : RationalLie.Space C.G) :
    ∃ Y : RationalLie.Space H, f.coords (Lie.targetMapLinear j F Y) =
      ((f.coords X).1, fun a : R => if a.val ∈ S then (f.coords X).2 a else 0) := by
  let : Mono j.hom.hom := h.closed.mono_overHom
  let : Smooth H.X.hom := h.reductive.smooth
  let z : R → K := fun a => if a.val ∈ S then ((f.coords X).2 a).val else 0
  let T := B.geometricPoint (f.coords X).1
  obtain ⟨Y, hY⟩ := (h.lie T z).mpr (fun a ha => by simp [z, ha])
  have hfix (σ : Gal(K/F)) : σ • Y = Y := by
    obtain ⟨τ, hσ⟩ := WeightImage.exists_realizedBy B σ
    choose c _ hc using ht.multiplier τ σ hσ
    have he := C.smul_expand ht hσ (fun a => (c a).val.val) hc T
      (fun a => ((f.coords X).2 a).val)
    have h0 : σ • C.expand (T, fun a => ((f.coords X).2 a).val) =
        C.expand (T, fun a => ((f.coords X).2 a).val) := by
      rw [f.spec]
      exact (GeometricLie.extend K C.G X).property σ
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (C.expand.injective (he.symm.trans h0))
    apply Lie.targetMapLinear_injective j K
    change Lie.targetMapLinear j K (lieKernelMapLinear H σ.toAlgHom Y) = _
    rw [lieKernelHomLinear_map, hY, ← Denominator.galois_smul_eq,
      C.smul_expand ht hσ (fun a => (c a).val.val) hc]
    apply congrArg C.expand
    refine Prod.ext h₁ ?_
    funext b
    obtain ⟨a, rfl⟩ := (t.index τ).surjective b
    by_cases ha : a.val ∈ S
    · have hb : (t.index τ a).val ∈ S := by
        have e := hs.index τ ⟨a.val, ha⟩
        change Set.inclusion h.subset _ = t.index τ a at e
        rw [← e]
        exact (s.index τ ⟨a.val, ha⟩).property
      simpa only [z, Equiv.symm_apply_apply, ite_eq_left ha, ite_eq_left hb] using congrFun h₂ (t.index τ a)
    · simp [z, ha, hs.index_outside τ ha]
  obtain ⟨y, hy⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K H ⟨Y, hfix⟩
  have hmap := lieKernelHomLinear_map j (Algebra.ofId F K) y
  rw [hy, hY] at hmap
  have e := C.expand.injective ((f.spec (Lie.targetMapLinear j F y)).trans hmap.symm)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp e
  refine ⟨y, Prod.ext (LinearMap.ext fun χ => Subtype.ext (LinearMap.congr_fun e₁ χ)) ?_⟩
  funext a
  apply Subtype.ext
  by_cases ha : a.val ∈ S <;> simpa [z, ha] using congrFun e₂ a

end Subsystem

namespace Coordinates

variable (f : C.Coordinates) (j : H ⟶ C.G) (v : ToralPoint D ℚ) (d : ℚ)

/-- The inverse image of an ambient Lie lattice on the actual rational subgroup. -/
abbrev pullLattice : AddSubgroup (RationalLie.Space H) :=
  (f.lattice v d).comap (Lie.targetMapLinear j F).toAddMonoidHom

/-- The corresponding strict lattice. -/
abbrev pullStrict : AddSubgroup (RationalLie.Space H) :=
  (f.strict v d).comap (Lie.targetMapLinear j F).toAddMonoidHom

/-- Quotient of the two pullbacks. -/
abbrev PullQuotient := f.pullLattice j v d ⧸ (f.pullStrict j v d).comap (f.pullLattice j v d).subtype

/-- Differential on the pulled back lattice. -/
def pullMap : f.pullLattice j v d →+ f.lattice v d :=
  ((Lie.targetMapLinear j F).toAddMonoidHom.comp (f.pullLattice j v d).subtype).codRestrict _
    (fun x => x.property)

end Coordinates

namespace Subsystem

variable (h : C.Subsystem S j) (ht : C.Realizes t) (hs : t.Restricts s h.subset)
  (f : C.Coordinates) (hv : t.Position v) (d : ℚ)

/-- Project ambient leading terms of subgroup vectors to the retained coordinates. -/
def pullReduce (h : C.Subsystem S j) (ht : C.Realizes t) (hs : t.Restricts s h.subset)
    (f : C.Coordinates) (hv : t.Position v) (d : ℚ) : f.pullLattice j v d →+ s.grade v d :=
  (hs.projectGrade v d).comp
    ((f.reduce v d t (ht.leading_range d hv f).le).comp (f.pullMap j v d))

/-- Reduction of the differential extends the subgroup grade by zero. -/
theorem include_pullReduce (x : f.pullLattice j v d) :
    hs.includeGrade v d (h.pullReduce ht hs f hv d x) =
      f.reduce v d t (ht.leading_range d hv f).le (f.pullMap j v d x) := by
  let z := f.reduce v d t (ht.leading_range d hv f).le (f.pullMap j v d x)
  have hz : z ∈ (hs.includeGrade v d).range := by
    apply (hs.mem_range_iff v d z).mpr
    intro a ha
    change P.graded.reduce (rootDepth v d a) _ = 0
    apply (P.graded.ker_reduce _ _).mpr
    change (rootDepth v d a : WithTop ℚ) <
      P.graded.val ((f.coords (Lie.targetMapLinear j F x.val)).2 a)
    rw [h.coords_zero f x.val a ha]
    simp
  change hs.includeGrade v d (hs.projectGrade v d z) = z
  obtain ⟨y, hy⟩ := hz
  rw [← hy, hs.project_include]

theorem pullReduce_zero_iff (x : f.pullLattice j v d) :
    h.pullReduce ht hs f hv d x = 0 ↔ x.val ∈ f.pullStrict j v d := by
  rw [← (hs.include_injective v d).eq_iff, map_zero, h.include_pullReduce]
  exact f.reduce_zero_iff v d t _ _

/-- A lift in the ambient lattice projects rationally to a lift in the subgroup. -/
theorem pullReduce_surjective : Function.Surjective (h.pullReduce ht hs f hv d) := by
  intro z
  obtain ⟨X, hX⟩ := f.reduce_surjective v d t (ht.leading_range d hv f) (hs.includeGrade v d z)
  obtain ⟨Y, hY⟩ := h.exists_projection ht hs f X.val
  have hy : Lie.targetMapLinear j F Y ∈ f.lattice v d := by
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · rw [hY]
      exact X.property.1 χ
    · rw [hY]
      by_cases ha : a.val ∈ S
      · simpa only [ite_eq_left ha] using X.property.2 a
      · simp [ha]
  let y : f.pullLattice j v d := ⟨Y, hy⟩
  refine ⟨y, ?_⟩
  have he : hs.projectGrade v d (f.reduce v d t (ht.leading_range d hv f).le X) = z := by
    rw [hX, hs.project_include]
  refine Eq.trans ?_ he
  apply Subtype.ext
  refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
  · change P.graded.reduce d (f.toralPiece v d (f.pullMap j v d y) χ) =
      P.graded.reduce d (f.toralPiece v d X χ)
    apply congrArg (P.graded.reduce d)
    apply Subtype.ext
    change (f.coords (Lie.targetMapLinear j F Y)).1 χ = (f.coords X.val).1 χ
    rw [hY]
  · let b := Set.inclusion h.subset a
    change (f.leading v d (f.pullMap j v d y)).2 b = (f.leading v d X).2 b
    apply congrArg (P.graded.reduce (rootDepth v d b))
    apply Subtype.ext
    change (f.coords (Lie.targetMapLinear j F Y)).2 b = (f.coords X.val).2 b
    rw [hY]
    exact ite_eq_left a.property

/-- A common finite grade for the quotient on the actual rational subgroup. -/
def pullEquiv (h : C.Subsystem S j) (ht : C.Realizes t) (hs : t.Restricts s h.subset)
    (f : C.Coordinates) (hv : t.Position v) (d : ℚ) : f.PullQuotient j v d ≃+ s.grade v d := by
  have he : (f.pullStrict j v d).comap (f.pullLattice j v d).subtype =
      (h.pullReduce ht hs f hv d).ker := by
    ext x
    exact (h.pullReduce_zero_iff ht hs f hv d x).symm
  exact (QuotientAddGroup.quotientAddEquivOfEq he).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (h.pullReduce_surjective ht hs f hv d))

include h ht hs hv in
theorem finite_pullQuotient : Finite (f.PullQuotient j v d) := by
  let _ := finiteGrade s v d
  exact Finite.of_injective _ (h.pullEquiv ht hs f hv d).injective

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {H' : GroupScheme (Spec (CommRingCat.of F'))} [IsAffineHom H'.X.hom]
  {j' : H' ⟶ E.G} (h' : E.Subsystem S j') (ht' : E.Realizes t) (g : E.Coordinates)

/-- Compare the two subgroup quotients without replacing either subgroup by an isomorphic one. -/
def pullCompare (h : C.Subsystem S j) (h' : E.Subsystem S j')
    (ht : C.Realizes t) (ht' : E.Realizes t) (hs : t.Restricts s h.subset)
    (f : C.Coordinates) (g : E.Coordinates) (hv : t.Position v) (d : ℚ) :
    f.PullQuotient j v d ≃+ g.PullQuotient j' v d :=
  (h.pullEquiv ht hs f hv d).trans (h'.pullEquiv ht' hs g hv d).symm

/-- Subgroup classes correspond exactly when their images correspond in the ambient quotients. -/
theorem pullCompare_mk_iff (x : f.pullLattice j v d) (y : g.pullLattice j' v d) :
    h.pullCompare h' ht ht' hs f g hv d (QuotientAddGroup.mk x) = QuotientAddGroup.mk y ↔
      ht.compare d ht' hv f g (QuotientAddGroup.mk (f.pullMap j v d x)) =
        QuotientAddGroup.mk (g.pullMap j' v d y) := by
  rw [pullCompare, AddEquiv.trans_apply, AddEquiv.symm_apply_eq, ht.compare_mk_iff]
  change h.pullReduce ht hs f hv d x = h'.pullReduce ht' hs g hv d y ↔ _
  rw [← (hs.include_injective v d).eq_iff, h.include_pullReduce, h'.include_pullReduce,
    Subtype.ext_iff]
  rfl

end Subsystem
end Langlands.Endoscopy.Weighted.Facet.Chart
