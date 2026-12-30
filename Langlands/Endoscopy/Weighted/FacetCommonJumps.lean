import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.Rational.RelativeRootStandardCocharacter

/-! # Simultaneous depth-zero jumps on the simple relative roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.LinearAlgebra.RationalSpan
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : GeometricLie.Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

/-- Every simple relative weight space for `ν` contributes to the depth-zero
quotient at `v`. The relative roots are taken for the torus map `a`. -/
def Chart.HasSimpleJumps (C : Chart R P) (v : ToralPoint D ℚ)
    (a : T.toGrp ⟶ C.G) (ν : cocharacterLattice T) : Prop :=
  ∀ α ∈ simpleRelativeRoots a ν, ∃ X ∈ weightSpace a α,
    C.splitBound v 0 (GeometricLie.extend (SeparableClosure F) C.G X).val ∧
    ∀ d : ℚ, 0 < d → ¬ C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val

namespace CommonJumps

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem char_ext {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus T.toGrp) {α β : characterLattice T}
    (h : ∀ ν, latticePairing T α ν = latticePairing T β ν) : α = β := by
  apply sub_eq_zero.mp
  apply RelativeRoot.eq_zero_of_latticePairing_eq_zero hT (s := Set.univ) Submodule.span_univ
  intro ν _
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-- Each nonzero root coordinate of a weight vector restricts to its weight. -/
theorem weight_of_coord (f : C.Coordinates) {α : characterLattice T}
    {X : RationalLie.Space C.G} (hX : X ∈ weightSpace a α) {c : R}
    (hc : (f.coords X).2 c ≠ 0) : C.restrict ha hs (D.datum.root c) = α :=
  char_ext ha.1.1 fun ν => (SpecialTame.weight_coords C f ha hs hX ν).2 c hc

/-- Projection to a weight space keeps precisely the root coordinates of that
weight. The construction uses only the direct sum of the rational weight spaces. -/
theorem project_weight (f : C.Coordinates) (α : characterLattice T)
    (X : RationalLie.Space C.G) :
    ∃ Y ∈ weightSpace a α, ∀ c : R, C.restrict ha hs (D.datum.root c) = α →
      (f.coords Y).2 c = (f.coords X).2 c := by
  classical
  have hX : X ∈ ⨆ β, weightSpace a β := by
    rw [(isInternal_weightSpace_of_isSplitTorus F C.G T ha.1.1 a).submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (weightSpace a) (motive := fun Z =>
    ∃ Y ∈ weightSpace a α, ∀ c : R, C.restrict ha hs (D.datum.root c) = α →
      (f.coords Y).2 c = (f.coords Z).2 c) hX ?_ ?_ ?_
  · intro β Z hZ
    by_cases he : β = α
    · subst β
      exact ⟨Z, hZ, fun _ _ => rfl⟩
    refine ⟨0, Submodule.zero_mem _, fun c hc => ?_⟩
    have hz : (f.coords Z).2 c = 0 := by
      by_contra hne
      exact he ((weight_of_coord ha hs f hZ hne).symm.trans hc)
    simp [hz]
  · exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
  · rintro X₁ X₂ ⟨Y₁, hY₁, h₁⟩ ⟨Y₂, hY₂, h₂⟩
    refine ⟨Y₁ + Y₂, Submodule.add_mem _ hY₁ hY₂, fun c hc => ?_⟩
    simp only [map_add, Prod.snd_add, Pi.add_apply, h₁ c hc, h₂ c hc]

private theorem leading_nonzero_iff (f : C.Coordinates) (X : f.lattice v 0) (c : R) :
    (f.leading v 0 X).2 c ≠ 0 ↔
      P.graded.val ((f.coords X.val).2 c) = (rootDepth v 0 c : WithTop ℚ) := by
  have hx := ((f.mem_lattice v 0 X.val).mp X.property).2 c
  change P.graded.reduce (rootDepth v 0 c) ⟨(f.coords X.val).2 c, X.property.2 c⟩ ≠ 0 ↔ _
  rw [Ne, P.graded.ker_reduce, not_lt]
  exact ⟨fun h => le_antisymm h hx, fun h => h.le⟩

include ha hs in
/-- Lift a nonzero coordinate of the common grade and project to its relative
weight. The retained coordinate prevents the lift from having positive depth. -/
theorem jump_of_grade (ht : C.Realizes t) (hv : t.Position v)
    {α : characterLattice T} (hα : α ∈ relativeRoots a) {c : R}
    (hc : C.restrict ha hs (D.datum.root c) = α)
    {z : Residues R k} (hz : z ∈ t.grade v 0) (hzc : z.2 c ≠ 0) :
    ∃ X ∈ weightSpace a α,
      C.splitBound v 0 (GeometricLie.extend (SeparableClosure F) C.G X).val ∧
      ∀ d : ℚ, 0 < d → ¬ C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val := by
  obtain ⟨f⟩ := coordinatesStatement ht
  obtain ⟨X, rfl⟩ := liftGradeStatement ht f v 0 hv hz
  obtain ⟨Y, hY, he⟩ := project_weight ha hs f α X.val
  obtain ⟨ν, hν⟩ := ha.1.1.exists_genericCocharacter a
  have htor := (SpecialTame.weight_coords C f ha hs hY ν).1 (hν α hα)
  refine ⟨Y, hY, (f.splitBound_iff v 0 Y).mpr ?_, fun d hd h => ?_⟩
  · rw [f.mem_lattice]
    refine ⟨fun χ => by simp [htor, AddValuation.map_zero], fun b => ?_⟩
    by_cases hb : (f.coords Y).2 b = 0
    · simp [hb, AddValuation.map_zero]
    rw [he b (weight_of_coord ha hs f hY hb)]
    exact ((f.mem_lattice v 0 X.val).mp X.property).2 b
  · have hy := ((f.mem_lattice v d Y).mp ((f.splitBound_iff v d Y).mp h)).2 c
    rw [he c hc, (leading_nonzero_iff f X c).mp hzc, WithTop.coe_le_coe, rootDepth,
      rootDepth] at hy
    linarith

omit [IsAffineHom T.toGrp.X.hom] in
/-- The simple roots are linearly independent over the rationals. Prescribed
changes of their values thus extend to a rational direction on the split torus. -/
private theorem prescribe {ν : cocharacterLattice T} (hν : IsGenericCocharacter a ν)
    (d : simpleRelativeRoots a ν → ℚ) (hmax : IsMaximalSplitTorus a) :
    ∃ u : characterLattice T →ₗ[ℤ] ℚ, ∀ α : simpleRelativeRoots a ν, u α.val = d α := by
  have := hmax.isSplitSubtorus.mono
  have h := relativeRootSystem F C.G C.redG T a hmax
  have hi := h.linearIndependent_simpleRelativeRoots a ν hmax.1.1 hν
  let b := Module.Basis.span hi
  obtain ⟨g, hg⟩ := (b.constr ℚ d).exists_extend
  refine ⟨(g.restrictScalars ℤ).comp toRat.toIntLinearMap, fun α => ?_⟩
  have hα := LinearMap.congr_fun hg (b α)
  rw [LinearMap.comp_apply, Module.Basis.constr_basis] at hα
  change g (toRat α.val) = d α
  simpa only [Submodule.subtype_apply, b, Module.Basis.coe_span_apply] using hα

/-- Choose a depth jump for every simple root, then move by the unique
prescribed changes on the span of these roots. -/
theorem exists_simple_grade (ht : C.Realizes t) (hv : t.Position v)
    {ν : cocharacterLattice T} (hν : IsGenericCocharacter a ν) :
    ∃ w : ToralPoint D ℚ, t.Position w ∧ ∀ α ∈ simpleRelativeRoots a ν,
      ∃ c : R, C.restrict ha hs (D.datum.root c) = α ∧
        ∃ z ∈ t.grade w 0, z.2 c ≠ 0 := by
  classical
  obtain ⟨f⟩ := coordinatesStatement ht
  have find (α : simpleRelativeRoots a ν) :
      ∃ (X : RationalLie.Space C.G) (c : R) (d : ℚ), X ∈ weightSpace a α.val ∧
        C.restrict ha hs (D.datum.root c) = α.val ∧ X ∈ f.lattice v d ∧
        P.graded.val ((f.coords X).2 c) = (rootDepth v d c : WithTop ℚ) := by
    have hα : α.val ∈ relativeRoots a := α.property.1.1
    obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_relativeRoots.mp hα).2
    have htor := (SpecialTame.weight_coords C f ha hs hX ν).1 (hν α.val hα)
    obtain ⟨c, hc, q, hq, hd⟩ := SpecialTame.exists_depth C f v hX0 htor
    refine ⟨X, c, q + v (D.datum.root c), hX, weight_of_coord ha hs f hX hc,
      (hd _).mpr le_rfl, ?_⟩
    rw [rootDepth, add_sub_cancel_right, hq]
  choose X c d hx hres hmem hval using find
  obtain ⟨u, hu⟩ := prescribe hν (fun α => -d α) ha
  let w := v + u.comp (C.restrict ha hs)
  have hfix (τ : TameOperator k) (χ : D.X) :
      C.restrict ha hs (t.weight τ χ) = C.restrict ha hs χ := by
    apply char_ext ha.1.1
    intro ν'
    exact (C.inApartment_restrict ha hs ν').weight_transport ht τ χ
  have hw : t.Position w := by
    intro τ b
    simp only [w, LinearMap.add_apply, LinearMap.comp_apply, ← t.root, hfix]
    have h := hv τ b
    rw [← t.root] at h
    linarith
  refine ⟨w, hw, fun β hβ => ?_⟩
  let α : simpleRelativeRoots a ν := ⟨β, hβ⟩
  have change_depth (b : R) (hb : C.restrict ha hs (D.datum.root b) = α.val) :
      rootDepth w 0 b = rootDepth v (d α) b := by
    simp only [rootDepth, w, LinearMap.add_apply, LinearMap.comp_apply, hb, hu α]
    ring
  have hX : X α ∈ f.lattice w 0 := by
    rw [f.mem_lattice]
    have htor := (SpecialTame.weight_coords C f ha hs (hx α) ν).1 (hν β hβ.1.1)
    refine ⟨fun χ => by simp [htor, AddValuation.map_zero], fun b => ?_⟩
    by_cases hb : (f.coords (X α)).2 b = 0
    · simp [hb, AddValuation.map_zero]
    rw [change_depth b (weight_of_coord ha hs f (hx α) hb)]
    exact ((f.mem_lattice v (d α) (X α)).mp (hmem α)).2 b
  let Y : f.lattice w 0 := ⟨X α, hX⟩
  refine ⟨c α, hres α, f.leading w 0 Y, fixedGrade ht f w 0 hw ⟨Y, rfl⟩,
    (leading_nonzero_iff f Y _).mpr ?_⟩
  rw [change_depth _ (hres α)]
  exact hval α

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
  {Q : TameGrading B'} {E : Chart R Q}
  {T' : CommGroupScheme (Spec (CommRingCat.of L))} [IsAffineHom T'.toGrp.X.hom]
  {a' : T'.toGrp ⟶ E.G} (ha' : IsMaximalSplitTorus a')
  (hs' : ∀ s : GeometricLie.Points (SeparableClosure L) T'.toGrp, ∃ b, s ≫ a'.hom.hom = E.point b)

/-- Both maximal split tori induce the same set of integral directions on
the character lattice. -/
theorem match_direction (ht : C.Realizes t) (ht' : E.Realizes t) (ν : cocharacterLattice T) :
    ∃ ν' : cocharacterLattice T', ∀ χ, latticePairing T' (E.restrict ha' hs' χ) ν' =
      latticePairing T (C.restrict ha hs χ) ν := by
  obtain ⟨ψ, hψ⟩ := ht'.exists_inApartment _
    ((C.inApartment_restrict ha hs ν).weight_transport ht)
  obtain ⟨ν', hν'⟩ := hψ.exists_cocharacter ha' hs'
  exact ⟨ν', fun χ => LinearMap.congr_fun hν' χ⟩

/-- In particular a character vanishes on one split torus precisely when it
vanishes on the other. -/
theorem restrict_zero_iff (ht : C.Realizes t) (ht' : E.Realizes t) (χ : D.X) :
    C.restrict ha hs χ = 0 ↔ E.restrict ha' hs' χ = 0 := by
  constructor
  · intro h
    apply RelativeRoot.eq_zero_of_latticePairing_eq_zero ha'.1.1 (s := Set.univ) Submodule.span_univ
    intro ν' _
    obtain ⟨ν, hν⟩ := match_direction ha' hs' ha hs ht' ht ν'
    rw [← hν, h, map_zero, LinearMap.zero_apply]
  · intro h
    apply RelativeRoot.eq_zero_of_latticePairing_eq_zero ha.1.1 (s := Set.univ) Submodule.span_univ
    intro ν _
    obtain ⟨ν', hν'⟩ := match_direction ha hs ha' hs' ht ht' ν
    rw [← hν', h, map_zero, LinearMap.zero_apply]

/-- A compatible generic cocharacter on the second torus has its simple roots
represented by the same geometric roots. -/
theorem match_simple (ht : C.Realizes t) (ht' : E.Realizes t)
    {ν : cocharacterLattice T} (hν : IsGenericCocharacter a ν) :
    ∃ ν' : cocharacterLattice T', IsGenericCocharacter a' ν' ∧ ∀ α ∈ simpleRelativeRoots a' ν',
      ∃ β ∈ simpleRelativeRoots a ν, ∀ χ, C.restrict ha hs χ = β → E.restrict ha' hs' χ = α := by
  obtain ⟨ν', hν'⟩ := match_direction ha hs ha' hs' ht ht' ν
  have he (χ ψ : D.X) : C.restrict ha hs χ = C.restrict ha hs ψ ↔
      E.restrict ha' hs' χ = E.restrict ha' hs' ψ := by
    simpa only [map_sub, sub_eq_zero] using restrict_zero_iff ha hs ha' hs' ht ht' (χ - ψ)
  have hmem (b : R) : C.restrict ha hs (D.datum.root b) ∈ relativeRoots a ↔
      E.restrict ha' hs' (D.datum.root b) ∈ relativeRoots a' := by
    rw [C.mem_relativeRoots_iff ha hs, E.mem_relativeRoots_iff ha' hs']
    exact ⟨fun h => ⟨mt (restrict_zero_iff ha hs ha' hs' ht ht' _).mpr h.1, b.val, b.2, rfl⟩,
      fun h => ⟨mt (restrict_zero_iff ha hs ha' hs' ht ht' _).mp h.1, b.val, b.2, rfl⟩⟩
  refine ⟨ν', ?_, ?_⟩
  · intro α hα
    obtain ⟨-, b, hb, rfl⟩ := (E.mem_relativeRoots_iff ha' hs' α).mp hα
    rw [hν']
    exact hν _ ((hmem ⟨b, hb⟩).mpr hα)
  intro α hα
  obtain ⟨-, b, hb, rfl⟩ := (E.mem_relativeRoots_iff ha' hs' α).mp hα.1.1
  refine ⟨C.restrict ha hs (D.datum.root b), ⟨⟨(hmem ⟨b, hb⟩).mpr hα.1.1, ?_⟩, ?_⟩,
    fun χ => (he χ _).mp⟩
  · rw [← hν']
    exact hα.1.2
  · rintro ⟨β, hβ, β', hβ', heq⟩
    obtain ⟨-, c, hc, rfl⟩ := (C.mem_relativeRoots_iff ha hs β).mp hβ.1
    obtain ⟨-, d, hd, rfl⟩ := (C.mem_relativeRoots_iff ha hs β').mp hβ'.1
    apply hα.2
    refine ⟨_, ⟨(hmem ⟨c, hc⟩).mp hβ.1, ?_⟩, _, ⟨(hmem ⟨d, hd⟩).mp hβ'.1, ?_⟩, ?_⟩
    · rw [hν']
      exact hβ.2
    · rw [hν']
      exact hβ'.2
    · rw [← map_add, ← he, map_add]
      exact heq

include ha hs ha' hs' in
/-- Given any rational position, there is another at which all simple relative
roots for compatible choices of chambers have depth-zero jumps in both fields. -/
theorem exists_common_jumps (ht : C.Realizes t) (ht' : E.Realizes t) (hv : t.Position v) :
    ∃ (w : ToralPoint D ℚ) (ν : cocharacterLattice T) (ν' : cocharacterLattice T'),
      t.Position w ∧ IsGenericCocharacter a ν ∧ IsGenericCocharacter a' ν' ∧
      C.HasSimpleJumps w a ν ∧ E.HasSimpleJumps w a' ν' := by
  obtain ⟨ν, hν⟩ := ha.1.1.exists_genericCocharacter a
  obtain ⟨ν', hν', hmatch⟩ := match_simple ha hs ha' hs' ht ht' hν
  obtain ⟨w, hw, hgrade⟩ := exists_simple_grade ha hs ht hv hν
  refine ⟨w, ν, ν', hw, hν, hν', ?_, ?_⟩
  · intro α hα
    obtain ⟨c, hc, z, hz, hzc⟩ := hgrade α hα
    exact jump_of_grade ha hs ht hw hα.1.1 hc hz hzc
  · intro α hα
    obtain ⟨β, hβ, he⟩ := hmatch α hα
    obtain ⟨c, hc, z, hz, hzc⟩ := hgrade β hβ
    exact jump_of_grade ha' hs' ht' hw hα.1.1 (he _ hc) hz hzc

end CommonJumps
end Langlands.Endoscopy.Weighted.Facet
