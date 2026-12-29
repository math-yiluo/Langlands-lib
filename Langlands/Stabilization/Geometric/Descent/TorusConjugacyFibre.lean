import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Finitely many representatives in one fixed geometric torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.JordanComponents
open Langlands.AlgebraicGeometry.PointTopology

section Linear

open Module.End

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

omit [IsAlgClosed K] [FiniteDimensional K V] in
private theorem eigenvalue_of_conj {f g : Module.End K V} (h : IsConj f g) {a : K}
    (ha : f.HasEigenvalue a) : g.HasEigenvalue a := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have he : g (c.val v) = a • (c.val v) := by
    change (g * c.val) v = _
    rw [← hc.eq, Module.End.mul_apply, hv.apply_eq_smul, map_smul]
  have hn : c.val v ≠ 0 := by
    intro hz
    apply hv.2
    have := congrArg (fun x : V => (c⁻¹).val x) hz
    change ((c⁻¹).val * c.val) v = (c⁻¹).val 0 at this
    simpa using this
  exact hasEigenvalue_of_hasEigenvector (x := c.val v) ⟨mem_eigenspace_iff.mpr he, hn⟩

/-- A commuting semisimple family with injective indexing has finite fibres
on passage to similarity classes. -/
theorem finite_commuting_fibre {I : Type*} (f : I → Module.End K V) (hi : Function.Injective f)
    (hc : Pairwise fun a b => Commute (f a) (f b)) (hs : ∀ i, (f i).IsSemisimple)
    (g : Module.End K V) : {i | IsConj (f i) g}.Finite := by
  let W (χ : I → K) := ⨅ i, (f i).eigenspace (χ i)
  have hw : ⨆ χ, W χ = ⊤ := by
    have he := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hc (fun i => iSup_maxGenEigenspace_eq_top (f i))
    simpa only [W, fun i => (hs i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using he
  have htop : IsCompactElement (⊤ : Submodule K V) :=
    (Submodule.fg_iff_compact _).mp (Module.Finite.fg_top)
  obtain ⟨s, hspan⟩ := htop.exists_finset_of_le_iSup W hw.ge
  let D := {i | IsConj (f i) g}
  let p (i : D) (χ : ↥s) : Option g.Eigenvalues :=
    if h : W χ.val = ⊥ then none else some ⟨χ.val i.val, eigenvalue_of_conj i.property
      (fun he => h (bot_unique ((iInf_le _ i.val).trans he.le)))⟩
  have hp : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    apply hi
    refine LinearMap.ext fun v => ?_
    have hle : (⨆ χ ∈ s, W χ) ≤ LinearMap.ker (f a.val - f b.val) := by
      refine iSup_le fun χ => iSup_le fun hχ => ?_
      by_cases h : W χ = ⊥
      · exact h.le.trans bot_le
      have e := congrFun hab ⟨χ, hχ⟩
      simp only [p, h, ↓reduceDIte, Option.some.injEq] at e
      have he : χ a.val = χ b.val := congrArg Subtype.val e
      intro x hx
      have hmem := (Submodule.mem_iInf _).mp hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, mem_eigenspace_iff.mp (hmem a.val),
        mem_eigenspace_iff.mp (hmem b.val), he, sub_self]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (hspan (Submodule.mem_top (x := v)))))
  exact Set.finite_coe_iff.mp (Finite.of_injective p hp)

end Linear

variable {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    {T : CommGroupScheme (Spec (CommRingCat.of K))}

/-- The intersection with a conjugacy class, pulled back to the torus. -/
def torusFibre (j : T.toGrp ⟶ G) (x : rationalPoints G) : Set (rationalPoints T.toGrp) :=
  {t | IsConj (rationalPoints.map j t) x}

omit [IsAlgClosed K] in
private theorem torus_semisimple (hT : IsTorus T.toGrp) (t : rationalPoints T.toGrp) :
    SemisimplePoint.IsSemisimple t := by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  intro n ρ
  let f : CommAlgCat.of K K ⟶ CommAlgCat.of K (AlgebraicClosure K) :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType T.toGrp
    hT.isMultiplicativeType ρ ((algSpec _).map f.op ≫ rationalPointEquiv K T.toGrp.X t)
  rw [MatrixRepresentation.affineMatrix_naturality, ← rationalMatrix_eq_affineMatrix] at h
  let M := (ρ.rationalMatrix t : Matrix (Fin n) (Fin n) K)
  let e := Lie.coordinateTensorEquiv (k := K) (K := AlgebraicClosure K) n
  have he : Module.End.IsSemisimple (M.toLin'.baseChange (AlgebraicClosure K)) ↔
      Lie.IsGeometricallySemisimpleMatrix M :=
    e.isSemisimple_iff _ _ (LinearMap.ext fun v => Lie.coordinateTensorEquiv_baseChange M v)
  exact Algebra.isSemisimple_of_baseChange M.toLin' (he.mpr h)

omit [IsAlgClosed K] in
private theorem injective_on_points {j : T.toGrp ⟶ G} (hj : IsClosedSubgroup j) :
    Function.Injective (rationalPoints.map j) := by
  let := hj.mono_overHom
  exact fun _ _ he => (cancel_mono j.hom.hom).mp he

theorem finite_torusFibre (hG : IsConnectedReductive G) {j : T.toGrp ⟶ G}
    (hT : IsTorus T.toGrp) (hj : IsClosedSubgroup j) (x : rationalPoints G) :
    (torusFibre j x).Finite := by
  let := hG.isAffineHom
  let := hG.smooth
  obtain ⟨n, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := G)
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  let f := e.toAlgHom.toMonoidHom.comp ((Units.coeHom _).comp ρ.rationalMatrix)
  let p := f.comp (rationalPoints.map j)
  have hp : Function.Injective p :=
    e.injective.comp (Units.val_injective.comp (ρ.rationalMatrix_injective.comp (injective_on_points hj)))
  refine (finite_commuting_fibre p hp (fun a b _ => (Commute.all a b).map p)
    (fun a => (SemisimplePoint.map (torus_semisimple hT a) j) n ρ) (f x)).subset ?_
  exact fun t ht => f.map_isConj ht

end Langlands.Stabilization.Geometric.Descent
