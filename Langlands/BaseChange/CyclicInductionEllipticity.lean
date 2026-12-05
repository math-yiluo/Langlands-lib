import Langlands.BaseChange.CyclicInductionCharpoly

/-! # Ellipticity under restriction of scalars on the regular locus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open _root_.Langlands.Polynomial Langlands.JacquetLanglands

private def regularCharpolyCentralizerAlgEquiv {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.charpoly.Separable) :
    AdjoinRoot A.charpoly ≃ₐ[K] Subalgebra.centralizer K {A} := by
  obtain ⟨_, _, hi, hr⟩ := regularMatrixCentralizerAlgebra K n A hA
  let e := charpolyRootEvaluation A
  let T := Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K))
  have hmem (x : Matrix (Fin n) (Fin n) K) : x ∈ T ↔ Commute x A := by
    rw [Subalgebra.mem_centralizer_iff]
    exact ⟨fun h => (h A (Set.mem_singleton _)).symm,
      fun h y hy => (Set.mem_singleton_iff.mp hy).symm ▸ h.eq.symm⟩
  let f := e.codRestrict T (fun x => (hmem _).mpr ((hr _).mp ⟨x, rfl⟩))
  apply AlgEquiv.ofBijective f
  refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := (hr y.val).mpr ((hmem _).mp y.property)
  exact ⟨x, Subtype.ext hx⟩

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}

private def centralizerRestrictionAlgebraEquiv (b : Module.Basis (Fin d) F E)
    (h : GeneralLinear m E) (hh : IsRegularSemisimple (restrictionEmbedding b m h)) :
    (Subalgebra.centralizer E {h.val}).restrictScalars F ≃ₐ[F]
      Subalgebra.centralizer F {(restrictionEmbedding b m h).val} := by
  let g := restrictionEmbedding b m h
  let A := (Subalgebra.centralizer E {h.val}).restrictScalars F
  let B := Subalgebra.centralizer F {g.val}
  let e := restrictionMatrixAlgHom b m
  let f : A →ₐ[F] B := (e.comp A.val).codRestrict B (fun x => by
    rw [Subalgebra.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have hc := (Subalgebra.mem_centralizer_iff E).mp x.property h.val (Set.mem_singleton _)
    change e h.val * e x.val = e x.val * e h.val
    rw [← map_mul, ← map_mul, hc])
  apply AlgEquiv.ofBijective f
  constructor
  · intro x y heq
    exact Subtype.ext (restrictionMatrixAlgHom_injective b (congrArg Subtype.val heq))
  · intro y
    have hy := (Subalgebra.mem_centralizer_iff F).mp y.property g.val (Set.mem_singleton _)
    obtain ⟨x, hx⟩ := mem_range_of_commute_restriction b hh (show Commute y.val g.val from hy.symm)
    have hxA : x ∈ A := by
      change x ∈ Subalgebra.centralizer E {h.val}
      rw [Subalgebra.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      apply restrictionMatrixAlgHom_injective b
      rw [map_mul, map_mul, hx]
      exact hy
    exact ⟨⟨x, hxA⟩, Subtype.ext hx⟩

/-- For elements whose restriction is regular semisimple, ellipticity over the
extension field and ellipticity over the base field are equivalent. -/
theorem isRegularElliptic_restrictionEmbedding_iff {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E)
    {h : GeneralLinear m E} (hh : IsRegularSemisimple (restrictionEmbedding b m h)) :
    IsRegularElliptic (restrictionEmbedding b m h) ↔ IsRegularElliptic h := by
  let g := restrictionEmbedding b m h
  have hH := isRegularSemisimple_of_restrictionEmbedding hσ b hh
  let eH := (regularCharpolyCentralizerAlgEquiv h.val hH).restrictScalars F
  let eG := regularCharpolyCentralizerAlgEquiv g.val hh
  let e := (eH.trans (centralizerRestrictionAlgebraEquiv b h hh)).trans eG.symm
  change (IsRegularSemisimple g ∧ Irreducible g.val.charpoly) ↔
    (IsRegularSemisimple h ∧ Irreducible h.val.charpoly)
  rw [and_iff_right hh, and_iff_right hH, ← AdjoinRoot.isField_iff_irreducible,
    ← AdjoinRoot.isField_iff_irreducible]
  exact e.toMulEquiv.isField_congr.symm

end Langlands.BaseChange
