import Langlands.AbelianScheme.CurveFiberPowerCoordinates
import Langlands.AbelianScheme.CurveGraphProductLocal

/-! # The locus of pairwise distinct points in a fibre power

For a separated morphism `f : X ⟶ S`, the coordinates `prᵢ : X^d ⟶ X` of the fibre power have
graphs `Γᵢ = ⟨prᵢ, 𝟙⟩ : X^d ⟶ X ×_S X^d`. This module defines the open subscheme
`fiberPowerDistinctLocus f d ⊆ X^d` of points `z` at which the graph points `Γᵢ(z)` are pairwise
different, and shows that for a smooth geometrically integral curve over a field it is
scheme-theoretically dense in `X^d`. -/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- In an irreducible space, finitely many nonempty open sets have a common point. -/
lemma nonempty_iInter_of_isOpen {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y]
    {ι : Type*} [Finite ι] (A : ι → Set Y) (hA : ∀ i, IsOpen (A i)) (hne : ∀ i, (A i).Nonempty) :
    (⋂ i, A i).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  have h := isIrreducible_iff_sInter.mp (IrreducibleSpace.isIrreducible_univ Y)
    (Finset.univ.image A) (by simpa using hA) (by simpa using hne)
  simpa [Set.sInter_image] using h

section General

variable {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ)

/-- The graph `⟨prᵢ, 𝟙⟩ : X^d ⟶ X ×_S X^d` of the `i`-th coordinate of the fibre power. -/
noncomputable abbrev fiberPowerGraph (i : Fin d) :
    (fiberPower f d).left ⟶ pullback f (fiberPower f d).hom :=
  graphSection f (fiberPowerProj f d i) (fiberPowerProj_comp f d i)

lemma isClosed_fiberPowerGraph_eq [IsSeparated f] (i i' : Fin d) :
    IsClosed {z | fiberPowerGraph f d i z = fiberPowerGraph f d i' z} := by
  have := isClosedImmersion_lift_id f (fiberPowerProj f d i') (fiberPowerProj_comp f d i')
  convert (fiberPowerGraph f d i').isClosedEmbedding.isClosed_range.preimage
    (fiberPowerGraph f d i).continuous using 1
  ext z
  constructor
  · intro h
    exact ⟨z, h.symm⟩
  · rintro ⟨z', hz'⟩
    obtain rfl := graphSection_eq_of_eq _ _ hz'
    exact hz'.symm

/-- The open subscheme of the fibre power `X^d` of the points `z` at which the graph points
`⟨prᵢ, 𝟙⟩(z)` of the coordinates are pairwise different. -/
noncomputable def fiberPowerDistinctLocus [IsSeparated f] : (fiberPower f d).left.Opens where
  carrier := {z | ∀ i i', i ≠ i' → fiberPowerGraph f d i z ≠ fiberPowerGraph f d i' z}
  is_open' := by
    have : {z | ∀ i i', i ≠ i' → fiberPowerGraph f d i z ≠ fiberPowerGraph f d i' z} =
        ⋂ i, ⋂ i', ⋂ (_ : i ≠ i'), {z | fiberPowerGraph f d i z = fiberPowerGraph f d i' z}ᶜ := by
      ext z
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun i' ↦
      isOpen_iInter_of_finite fun _ ↦ (isClosed_fiberPowerGraph_eq f d i i').isOpen_compl

lemma mem_fiberPowerDistinctLocus [IsSeparated f] {z : (fiberPower f d).left} :
    z ∈ fiberPowerDistinctLocus f d ↔
      ∀ i i', i ≠ i' → fiberPowerGraph f d i z ≠ fiberPowerGraph f d i' z :=
  Iff.rfl

end General

section Curve

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- For a smooth geometrically integral curve, two different coordinates of `C^d` have
different graph points somewhere: otherwise the two projections `C ×_k C ⟶ C` would agree on
points, forcing `C` to have a single point. -/
lemma exists_fiberPowerGraph_ne [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {d : ℕ} {i i' : Fin d} (hne : i ≠ i') :
    ∃ z, fiberPowerGraph c d i z ≠ fiberPowerGraph c d i' z := by
  by_contra! h
  have hpr : ∀ z, fiberPowerProj c d i z = fiberPowerProj c d i' z := by
    intro z
    have := congrArg (pullback.fst c (fiberPower c d).hom) (h z)
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst,
      pullback.lift_fst] at this
  let T : Over (Spec (.of k)) := Over.mk (pullback.fst c c ≫ c)
  let m := fiberPowerTuple c d (T := T)
    (fun l ↦ if l = i' then pullback.snd c c else pullback.fst c c)
    (by
      intro l
      split_ifs
      exacts [pullback.condition.symm, rfl])
  have hm : ∀ w, pullback.fst c c w = pullback.snd c c w := by
    intro w
    have := hpr (m.left w)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, fiberPowerTuple_proj,
      fiberPowerTuple_proj] at this
    simpa [hne] using this
  have : Subsingleton C := ⟨fun a b ↦ by
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := c) a b
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    rw [← hw₁, ← hw₂, hm]⟩
  obtain ⟨a, ha⟩ := exists_not_isClosed_singleton_of_smoothOfRelativeDimension_one c
  have hsingle : ({a} : Set C) = Set.univ := Set.eq_univ_of_forall fun b ↦ Subsingleton.elim b a
  exact ha (hsingle ▸ isClosed_univ)

variable [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] [IsSeparated c]

lemma fiberPowerDistinctLocus_nonempty (d : ℕ) :
    (fiberPowerDistinctLocus c d : Set (fiberPower c d).left).Nonempty := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let A : Fin d × Fin d → Set (fiberPower c d).left := fun p ↦
    {z | p.1 ≠ p.2 → fiberPowerGraph c d p.1 z ≠ fiberPowerGraph c d p.2 z}
  have hA : ∀ p, IsOpen (A p) := by
    intro p
    by_cases hp : p.1 = p.2
    · simp [A, hp]
    · convert (isClosed_fiberPowerGraph_eq c d p.1 p.2).isOpen_compl using 1
      ext z
      simp [A, hp]
  have hne : ∀ p, (A p).Nonempty := by
    intro p
    by_cases hp : p.1 = p.2
    · obtain ⟨z⟩ := (inferInstance : Nonempty (fiberPower c d).left)
      exact ⟨z, fun h ↦ (h hp).elim⟩
    · obtain ⟨z, hz⟩ := exists_fiberPowerGraph_ne c hp
      exact ⟨z, fun _ ↦ hz⟩
  obtain ⟨z, hz⟩ := nonempty_iInter_of_isOpen A hA hne
  exact ⟨z, fun i i' hii' ↦ Set.mem_iInter.mp hz (i, i') hii'⟩

/-- The locus of pairwise distinct points is scheme-theoretically dense in `C^d`. -/
instance isSchemeTheoreticallyDominant_fiberPowerDistinctLocus (d : ℕ) :
    IsSchemeTheoreticallyDominant (fiberPowerDistinctLocus c d).ι := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsDominant (fiberPowerDistinctLocus c d).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (fiberPowerDistinctLocus c d).isOpen.dense (fiberPowerDistinctLocus_nonempty c d)⟩
  exact .of_isDominant _

end Curve

end Langlands.AbelianScheme
