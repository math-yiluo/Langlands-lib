import Langlands.Endoscopy.Weighted.FacetSubsystemExpansion
import Langlands.Endoscopy.Weighted.FacetSubsystemQuotient
import Langlands.Endoscopy.Weighted.FacetOrbitTests

/-! # Tests on actual same-torus subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.Subsystem

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GeometricLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {j : H ⟶ C.G} {t : Transport R k} {s : Transport S k} {v : ToralPoint D ℚ} {d : ℚ}
  (h : C.Subsystem S j) (ht : C.Realizes t) (hs : t.Restricts s h.subset)
  (f : C.Coordinates) (hv : t.Position v)

/-- Inflate through the quotient of the two inverse image lattices. -/
def pullInflate (h : C.Subsystem S j) (ht : C.Realizes t) (hs : t.Restricts s h.subset)
    (f : C.Coordinates) (hv : t.Position v) (φ : s.grade v d → ℂ) (y : RationalLie.Space H) : ℂ :=
  if hy : y ∈ f.pullLattice j v d then
    φ (h.pullEquiv ht hs f hv d (QuotientAddGroup.mk ⟨y, hy⟩)) else 0

theorem pullInflate_apply (φ : s.grade v d → ℂ) (x : f.pullLattice j v d) :
    h.pullInflate ht hs f hv φ x.val = φ (h.pullReduce ht hs f hv d x) := by
  rw [pullInflate, dite_eq_left x.property]
  rfl

theorem pullInflate_injective : Function.Injective
    (h.pullInflate ht hs f hv (d := d)) := by
  intro φ ψ he
  funext z
  obtain ⟨x, rfl⟩ := h.pullReduce_surjective ht hs f hv d z
  simpa only [h.pullInflate_apply] using congrFun he x.val

/-- Pullback of an ambient test by the differential restricts its finite function. -/
theorem inflate_map (φ : t.grade v d → ℂ) (y : RationalLie.Space H) :
    ht.inflate f hv φ (Lie.targetMapLinear j F y) =
      h.pullInflate ht hs f hv (φ ∘ hs.includeGrade v d) y := by
  by_cases hy : y ∈ f.pullLattice j v d
  · rw [Realizes.inflate, dite_eq_left (show Lie.targetMapLinear j F y ∈ f.lattice v d from hy),
      h.pullInflate_apply ht hs f hv _ ⟨y, hy⟩, Function.comp_apply, h.include_pullReduce]
    rfl
  · rw [Realizes.inflate, dite_eq_right (show Lie.targetMapLinear j F y ∉ f.lattice v d from hy),
      pullInflate, dite_eq_right hy]

/-- Every test on the subgroup is the pullback of an ambient test. -/
theorem pullInflate_project (φ : s.grade v d → ℂ) (y : RationalLie.Space H) :
    h.pullInflate ht hs f hv φ y =
      ht.inflate f hv (φ ∘ hs.projectGrade v d) (Lie.targetMapLinear j F y) := by
  rw [h.inflate_map ht hs]
  have he : (φ ∘ hs.projectGrade v d) ∘ hs.includeGrade v d = φ := by
    funext z
    simp only [Function.comp_apply, hs.project_include]
  rw [he]

/-- Geometric conjugacy within the given subgroup using its inherited toral coordinates. -/
def OnToralOrbit (h : C.Subsystem S j) (X : ToralPoint D B.tameField)
    (y : RationalLie.Space H) : Prop :=
  ∃ a : GeometricLie.Points (SeparableClosure F) H,
    adjoint H (SeparableClosure F) a (h.expand (B.geometricPoint X, 0)) =
      (GeometricLie.extend (SeparableClosure F) H y).val

theorem map_OnToralOrbit {X : ToralPoint D B.tameField} {y : RationalLie.Space H}
    (hy : h.OnToralOrbit X y) : C.OnOrbit X (Lie.targetMapLinear j F y) := by
  obtain ⟨a, ha⟩ := hy
  refine ⟨a ≫ j.hom.hom, ?_⟩
  have hz : insertRoots h.subset (0 : S → SeparableClosure F) = 0 := by
    funext b
    simp [insertRoots]
  have he := lieKernelHomLinear_adjoint j a (h.expand (B.geometricPoint X, 0))
  rw [ha, h.map_expand, hz] at he
  exact he.symm.trans (lieKernelHomLinear_map j (Algebra.ofId F (SeparableClosure F)) y)

/-- Below the cut, the whole subgroup orbit is outside the pullback lattice. -/
theorem orbit_disjoint {w : Words W} {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy w) {X : ToralPoint D B.tameField}
    (hlt : ∃ χ, P.graded.val (X χ) < (d : WithTop ℚ)) {y : RationalLie.Space H}
    (hy : h.OnToralOrbit X y) : y ∉ f.pullLattice j v d := by
  obtain ⟨χ, hχ⟩ := hlt
  intro hx
  exact hχ.not_ge ((h.map_OnToralOrbit hy).bound (f := f) (v := v) orbitDepth hp hr hw hx χ)

/-- Above the cut, the included leading term belongs to the ambient nilpotent cone. -/
theorem pullReduce_nilpotent {M : Residual t v} {U : Compact f M} {L : M.Grading}
    (hn : U.NilpotentSupport L) {X : ToralPoint D B.tameField}
    (hlt : ∀ χ, (d : WithTop ℚ) < P.graded.val (X χ)) (x : f.pullLattice j v d)
    (hx : h.OnToralOrbit X x.val) :
    L.Nilpotent d (hs.includeGrade v d (h.pullReduce ht hs f hv d x)) := by
  rw [h.include_pullReduce]
  exact hn d X hlt (f.pullMap j v d x) (h.map_OnToralOrbit hx)

theorem pullInflate_congr {M : Residual t v} {U : Compact f M} {L : M.Grading}
    (hn : U.NilpotentSupport L) {X : ToralPoint D B.tameField}
    (hlt : ∀ χ, (d : WithTop ℚ) < P.graded.val (X χ)) {φ ψ : s.grade v d → ℂ}
    (he : Set.EqOn φ ψ {z | L.Nilpotent d (hs.includeGrade v d z)}) :
    Set.EqOn (h.pullInflate ht hs f hv φ) (h.pullInflate ht hs f hv ψ) {y | h.OnToralOrbit X y} := by
  intro y hy
  by_cases hmem : y ∈ f.pullLattice j v d
  · rw [h.pullInflate_apply ht hs f hv φ ⟨y, hmem⟩, h.pullInflate_apply ht hs f hv ψ ⟨y, hmem⟩]
    exact he (h.pullReduce_nilpotent ht hs f hv hn hlt ⟨y, hmem⟩ hy)
  · simp only [pullInflate, dite_eq_right hmem]

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {H' : GroupScheme (Spec (CommRingCat.of F'))} [IsAffineHom H'.X.hom]
  {j' : H' ⟶ E.G} (h' : E.Subsystem S j') (ht' : E.Realizes t) (g : E.Coordinates)

/-- On the two lattices, ambient tests detect exactly the comparison of subgroup classes. -/
theorem pullCompare_iff_tests (x : f.pullLattice j v d) (y : g.pullLattice j' v d) :
    h.pullCompare h' ht ht' hs f g hv d (QuotientAddGroup.mk x) = QuotientAddGroup.mk y ↔
      ∀ φ : t.grade v d → ℂ, ht.inflate f hv φ (Lie.targetMapLinear j F x.val) =
        ht'.inflate g hv φ (Lie.targetMapLinear j' F' y.val) := by
  rw [pullCompare, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  change h.pullReduce ht hs f hv d x = h'.pullReduce ht' hs g hv d y ↔ _
  rw [← (hs.include_injective v d).eq_iff]
  simp only [h.inflate_map ht hs f hv, h'.inflate_map ht' hs g hv,
    h.pullInflate_apply, h'.pullInflate_apply, Function.comp_apply]
  constructor
  · exact fun he φ => congrArg φ he
  · intro he
    let z := hs.includeGrade v d (h'.pullReduce ht' hs g hv d y)
    simpa [z] using he (fun a => if a = z then 1 else 0)

/-- Off the lattices all tests vanish. On them, the common transport on the retained
roots suffices to distinguish all classes, even for different ground fields. -/
theorem tests_iff (x : RationalLie.Space H) (y : RationalLie.Space H') :
    (∀ φ : t.grade v d → ℂ, ht.inflate f hv φ (Lie.targetMapLinear j F x) =
      ht'.inflate g hv φ (Lie.targetMapLinear j' F' y)) ↔
    (x ∉ f.pullLattice j v d ∧ y ∉ g.pullLattice j' v d) ∨
    ∃ (hx : x ∈ f.pullLattice j v d) (hy : y ∈ g.pullLattice j' v d),
      h.pullCompare h' ht ht' (h.restricts ht) f g hv d (QuotientAddGroup.mk ⟨x, hx⟩) =
        QuotientAddGroup.mk ⟨y, hy⟩ := by
  constructor
  · intro he
    have hone := he (fun _ => 1)
    by_cases hx : x ∈ f.pullLattice j v d
    · have ix : Lie.targetMapLinear j F x ∈ f.lattice v d := hx
      have hy : y ∈ g.pullLattice j' v d := by
        by_contra hn
        have iy : Lie.targetMapLinear j' F' y ∉ g.lattice v d := hn
        exact one_ne_zero (α := ℂ) (by
          simpa only [Realizes.inflate, dite_eq_left ix, dite_eq_right iy] using hone)
      exact Or.inr ⟨hx, hy, (h.pullCompare_iff_tests ht (h.restricts ht) f hv h' ht' g
        ⟨x, hx⟩ ⟨y, hy⟩).mpr he⟩
    · refine Or.inl ⟨hx, fun hy => ?_⟩
      have ix : Lie.targetMapLinear j F x ∉ f.lattice v d := hx
      have iy : Lie.targetMapLinear j' F' y ∈ g.lattice v d := hy
      exact zero_ne_one (α := ℂ) (by
        simpa only [Realizes.inflate, dite_eq_right ix, dite_eq_left iy] using hone)
  · rintro (⟨hx, hy⟩ | ⟨hx, hy, he⟩)
    · have ix : Lie.targetMapLinear j F x ∉ f.lattice v d := hx
      have iy : Lie.targetMapLinear j' F' y ∉ g.lattice v d := hy
      intro φ
      rw [Realizes.inflate, Realizes.inflate, dite_eq_right ix, dite_eq_right iy]
    · exact (h.pullCompare_iff_tests ht (h.restricts ht) f hv h' ht' g ⟨x, hx⟩ ⟨y, hy⟩).mp he

end Langlands.Endoscopy.Weighted.Facet.Chart.Subsystem
