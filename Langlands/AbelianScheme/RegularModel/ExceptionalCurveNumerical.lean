import Langlands.AlgebraicGeometry.CurveConstantField
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import WeilConjectures.AlgebraicGeometry.Morphisms.FiberDegree

/-! # Numerical invariants over the constant field of an integral curve -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The field structure on the global sections of a proper integral scheme over a field. -/
@[instance_reducible]
noncomputable def constantFieldOfProperIntegral {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] (p : E ⟶ Spec (.of k)) [IsProper p] :
    Field Γ(E, ⊤) := by
  let : E.Over (Spec (.of k)) := ⟨p⟩
  have : IsProper (E ↘ Spec (.of k)) := ‹IsProper p›
  exact (Scheme.isField_globalSections_of_universallyClosed (k := k)).toField

/-- In a field tower, the degree defined by the difference of Euler characteristics
scales by the degree of the field extension. -/
theorem degree_eq_finrank_mul {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    {E : Scheme.{u}} [E.Over (Spec (.of k))] [E.Over (Spec (.of κ))]
    (h : (E ↘ Spec (.of κ)) ≫ Spec.algebraMap k κ = E ↘ Spec (.of k))
    (L : E.Modules) :
    L.degree k = (Module.finrank k κ : ℤ) * L.degree κ := by
  let O : E.Modules := SheafOfModules.unit E.ringCatSheaf
  change L.eulerChar k - O.eulerChar k = _ * (L.eulerChar κ - O.eulerChar κ)
  rw [Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul h L,
    Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul h O, mul_sub]

/-- A proper integral scheme with genus zero and a module of degree minus the
constant-field degree has the same genus and module degree minus one over its
field of constants. The degree here is the cohomological difference, which
gives the line-bundle degree on a proper integral curve. -/
theorem exists_constantField_genus_zero_degree_neg_one {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] (p : E ⟶ Spec (.of k)) [IsProper p] (L : E.Modules)
    (hgenus : letI : E.Over (Spec (.of k)) := ⟨p⟩; E.arithmeticGenus k = 0)
    (hdegree : letI : E.Over (Spec (.of k)) := ⟨p⟩
      letI := p.ΓAlgebra
      L.degree k = -(Module.finrank k Γ(E, ⊤) : ℤ)) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (q : E ⟶ Spec (.of κ)),
      FiniteDimensional k κ ∧ q ≫ Spec.algebraMap k κ = p ∧ IsProper q ∧
      letI : E.Over (Spec (.of κ)) := ⟨q⟩
      Scheme.GlobalSectionsBijective κ E ∧ E.arithmeticGenus κ = 0 ∧ L.degree κ = -1 := by
  let : E.Over (Spec (.of k)) := ⟨p⟩
  have : IsProper (E ↘ Spec (.of k)) := ‹IsProper p›
  let κ := Γ(E, ⊤)
  let : Field κ := constantFieldOfProperIntegral p
  let : Algebra k κ := p.ΓAlgebra
  have : FiniteDimensional k κ := Scheme.finite_globalSectionsRingHom_of_isProper
  let q : E ⟶ Spec (.of κ) := E.toSpecΓ
  have hqp : q ≫ Spec.algebraMap k κ = p := by
    change E.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) = p
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  have : IsProper (q ≫ Spec.algebraMap k κ) := hqp ▸ inferInstanceAs (IsProper p)
  have hq : IsProper q := IsProper.of_comp q (Spec.algebraMap k κ)
  let : E.Over (Spec (.of κ)) := ⟨q⟩
  have hconstants : Scheme.GlobalSectionsBijective κ E := by
    constructor
    change Function.Bijective ((Scheme.ΓSpecIso Γ(E, ⊤)).inv ≫ E.toSpecΓ.appTop).hom
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    exact Function.bijective_id
  have hd : 0 < Module.finrank k κ := Module.finrank_pos
  have hgenusκ : E.arithmeticGenus κ = 0 := by
    let O : E.Modules := SheafOfModules.unit E.ringCatSheaf
    change O.finrankH k 1 = 0 at hgenus
    rw [Langlands.AlgebraicGeometry.finrankH_eq_finrank_mul hqp O 1] at hgenus
    exact (Nat.mul_eq_zero.mp hgenus).resolve_left hd.ne'
  have hdegreeκ : L.degree κ = -1 := by
    rw [degree_eq_finrank_mul hqp, ← mul_neg_one] at hdegree
    exact mul_left_cancel₀ (by exact_mod_cast hd.ne') hdegree
  exact ⟨κ, inferInstance, inferInstance, q, inferInstance, hqp, hq,
    hconstants, hgenusκ, hdegreeκ⟩

end Langlands.AbelianScheme
