import Langlands.Representation.CuspidalInduction.RationalInput
import Langlands.Representation.CuspidalInduction.UnionMinimum

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Cover
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe k u v t w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E] {q : E →* rationalPoints G}

variable {X : Type t}

/-- Compatibility includes conjugation between different parabolics,
even on a common element of radicals that are not conjugate. -/
structure Canonical.Coherent (C : Canonical q)
    (K : X → ℝ≥0 → Subgroup (rationalPoints G)) : Prop where
  onRadical : ∀ {P U : Subgroup (rationalPoints G)} (h : IsParabolicPair (G := G) P U)
    (s : ℝ≥0) (j : At K q s) (a : U),
    ∃ b : domain (fun x => K x s), b.val = a.val ∧ j.value b = C.lift h a
  conjugate : ∀ {P U R W : Subgroup (rationalPoints G)}
    (h : IsParabolicPair (G := G) P U) (l : IsParabolicPair (G := G) R W)
    (e : E) (a : U) (b : W), b.val = q e * a.val * (q e)⁻¹ →
    C.lift l b = e * C.lift h a * e⁻¹
  overlap : ∀ {P U R W : Subgroup (rationalPoints G)}
    (h : IsParabolicPair (G := G) P U) (l : IsParabolicPair (G := G) R W)
    (a : U) (b : W), a.val = b.val → C.lift h a = C.lift l b

variable [IsTopologicalGroup E] [T2Space E]
    (ext : Extension q) (hG : IsConnectedReductive G) (ks : LocalSplittingsStatement.{u,v})

include ext hG ks in
theorem canonical : Canonical q := ks_lifts ks hG ext

variable (contracts : ∀ P U, IsParabolicPair (G := G) P U → Contracts P U)
    [TopologicalSpace X] [MulAction (rationalPoints G) X] (D : DepthGeometry (rationalPoints G) X)
    (x : X)

include ext hG ks contracts x in
theorem coherent (C : Canonical q) : C.Coherent D.K := by
  let _ : Smooth G.X.hom := hG.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨B,ho,_,⟨t⟩⟩ := uniform_section ks hG ext
  obtain ⟨r,⟨j⟩⟩ := deep_section D ho t
  constructor
  · intro P U h s k a
    have ha := lift_agrees ext D x k.restrict (contracts P U h) (C.spec h) a
    obtain ⟨y,b,hb⟩ := ha
    refine ⟨intoDomain y b,?_,hb⟩
    exact (k.restrict.proj y b).symm.trans
      ((congrArg q hb).trans ((C.spec h).1.2 a))
  · intro P U R W h l
    exact radical_conjugate ext D x j (contracts P U h) (contracts R W l) (C.spec h) (C.spec l)
  intro P U R W h l
  exact radical_overlap ext D x j (contracts P U h) (contracts R W l) (C.spec h) (C.spec l)

end CuspidalInduction
