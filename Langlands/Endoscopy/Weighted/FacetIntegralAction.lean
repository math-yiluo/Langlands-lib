import Langlands.Endoscopy.Weighted.FacetIntegralTests
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixerProof
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.Endoscopy.Weighted.FacetKernelOpenProof

/-! # The integral model subgroup acting on all origin grades -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.TestPinning

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u' g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  {C : LocalLevi π ρ S} {a : TestPinning C}
  {w : Words (Set.univ : Set D.I)} {t : Transport (Set.univ : Set D.I) k}
  {e : (a.data P).Expansion w} {N : ℕ}

/-- The integral points, identified with the full fixer in the expansion. -/
def integralEquiv (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (e : (a.data P).Expansion w) : C.B.integralPoints ≃* e.chart.fixer 0 where
  toFun g := ⟨g.val, (testFixer hp hr C hC a e g.val).mp g.property⟩
  invFun g := ⟨g.val, (testFixer hp hr C hC a e g.val).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- One homomorphism recording the action of integral points at every rational depth. -/
def integralPerm (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (ht : e.chart.Realizes t) (f : e.chart.Coordinates) :
    C.B.integralPoints →* ((d : ℚ) → Equiv.Perm (t.grade 0 d)) :=
  (f.gradePerm (fun d => ht.leading_range d (origin_admissible hp hr hC ht).1 f)).comp
    (integralEquiv hp hr hC e).toMonoidHom

variable (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
  (hC : C.Integral) (ht : e.chart.Realizes t) (f : e.chart.Coordinates)

theorem finite_integralPerm_range : Finite (integralPerm hp hr hC ht f).range := by
  have hv := (origin_admissible hp hr hC ht).1
  have hc := (fullFixerTopology hp hr e.fromWords.normalizedBy ht hv).2
  have hk := kernelOpen hp hr e.fromWords.normalizedBy ht hv f
  let p := f.gradePerm (fun d => ht.leading_range d hv f)
  have he : (integralPerm hp hr hC ht f).range = p.range := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨integralEquiv hp hr hC e g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(integralEquiv hp hr hC e).symm g, rfl⟩
  rw [he]
  exact f.finite_gradePerm_range _ hc hk

/-- Equivariance for the integral model lattice without changing its domain. -/
theorem integralReduction_smul (g : C.B.integralPoints) (X Y : ↥(RationalLie.lattice C.B))
    (hy : Y.val = g.val • X.val) :
    integralReduction hp hr hC ht f Y =
      integralPerm hp hr hC ht f g 0 (integralReduction hp hr hC ht f X) := by
  have hx := (Set.ext_iff.mp ((testLatticeStatement hp hr C hC a e).1 f) X.val).mpr X.property
  let h := integralEquiv hp hr hC e g
  have hv := (origin_admissible hp hr hC ht).1
  have he := f.gradePerm_reduce (fun d => ht.leading_range d hv f) h
    (⟨X.val, hx⟩ : f.lattice 0 0)
  exact (congrArg (f.reduce 0 0 t (ht.leading_range 0 hv f).le)
    (Subtype.ext hy : (⟨Y.val, (Set.ext_iff.mp ((testLatticeStatement hp hr C hC a e).1 f)
      Y.val).mpr Y.property⟩ : f.lattice 0 0) = f.latticeAct h 0 ⟨X.val, hx⟩)).trans he.symm

/-- The image depends only on the action of any full residual model. -/
theorem mem_integralPerm_range_iff {M : Residual t 0} {U : Compact f M} (hu : U.Full)
    (p : (d : ℚ) → Equiv.Perm (t.grade 0 d)) :
    p ∈ (integralPerm hp hr hC ht f).range ↔ ∃ m : M.H, ∀ d z, p d z = m • z := by
  have he (g : C.B.integralPoints) (j : U.K) (hj : j.val = g.val) (d : ℚ)
      (z : t.grade 0 d) : integralPerm hp hr hC ht f g d z = U.red j • z := by
    obtain ⟨X, rfl⟩ := f.reduce_surjective 0 d t (U.range_eq d) z
    have hv := (origin_admissible hp hr hC ht).1
    have h := f.gradePerm_reduce (fun b => ht.leading_range b hv f)
      (integralEquiv hp hr hC e g) X
    exact h.trans ((congrArg (f.reduce 0 d t (U.range_eq d).le)
      (Subtype.ext (congrArg (fun r : rationalPoints e.chart.G => r • X.val) hj.symm))).trans
        (U.equivariant d j X))
  constructor
  · rintro ⟨g, rfl⟩
    let j : U.K := ⟨g.val, (hu _).mpr ((testFixer hp hr C hC a e _).mp g.property)⟩
    exact ⟨U.red j, he g j rfl⟩
  · rintro ⟨m, hm⟩
    obtain ⟨j, rfl⟩ := U.onto m
    let g : C.B.integralPoints := ⟨j.val, (testFixer hp hr C hC a e _).mpr ((hu _).mp j.property)⟩
    exact ⟨g, funext fun d => Equiv.ext fun z => (he g j rfl d z).trans (hm d z).symm⟩

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {π' : UnramifiedQuotient F' Γ} {E : LocalLevi π' ρ S} {a' : TestPinning E}
  {e' : (a'.data Q).Expansion w}

/-- Equal images on the entire family of grades, with a single integral
point on the other side giving the required action at every depth. -/
theorem integralPerm_range_eq (hE : E.Integral) (ht' : e'.chart.Realizes t)
    (f' : e'.chart.Coordinates) (U : CommonModel f f' t 0) :
    (integralPerm hp hr hC ht f).range = (integralPerm hp hr hE ht' f').range := by
  ext p
  exact (mem_integralPerm_range_iff hp hr hC ht f U.full p).trans
    (mem_integralPerm_range_iff hp hr hE ht' f' U.full' p).symm

end Langlands.Endoscopy.Weighted.Facet.TestPinning
