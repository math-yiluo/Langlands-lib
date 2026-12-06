import Langlands.AlgebraicGeometry.PointManifold.Analytic.PointIdentityTheorem
import Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapReduction
import Langlands.AlgebraicGeometry.RationalPointBirationalIso
import Langlands.Cohomology.ArtinComparison.ConnectedComplexPoints

/-! # Algebraicity of sections from closed analytic images -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

private theorem isIrreducible_of_closed_rationalImage
    {T : Over (Spec (CommRingCat.of ℂ))} {N n : ℕ} (hT : SmoothOfRelativeDimension N T.hom)
    {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] (s : M → RationalPoint ℂ T)
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    {C : Set T.left} (hC : IsClosed C)
    (hCs : ∀ q : RationalPoint ℂ T, q.left (IsLocalRing.closedPoint ℂ) ∈ C ↔ q ∈ range s) :
    IsIrreducible C := by
  let := smoothSchemePointCharts hT
  have : Smooth T.hom := @SmoothOfRelativeDimension.smooth N _ _ T.hom hT
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  let pt (x : M) := (s x).left (IsLocalRing.closedPoint ℂ)
  have hpt (x : M) : pt x ∈ C := (hCs (s x)).2 ⟨x, rfl⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine ⟨⟨pt x, hpt x⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro D E hD hE hsub
  by_cases hCE : C ⊆ E
  · exact Or.inr hCE
  apply Or.inl
  obtain ⟨z, ⟨hzC, hzE⟩, hzc⟩ := nonempty_inter_closedPoints (Set.not_subset.mp hCE)
    (hC.isLocallyClosed.inter hE.isOpen_compl.isLocallyClosed)
  obtain ⟨q, hq⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed z hzc
  obtain ⟨y, rfl⟩ := (hCs q).1 (hq ▸ hzC)
  let O : Set M := pt ⁻¹' Eᶜ
  have hO : IsOpen O :=
    isOpen_setOf_closedPoint_mem hT hs.continuous ⟨Eᶜ, hE.isOpen_compl⟩
  have hOne : O.Nonempty := ⟨y, by
    change pt y ∉ E
    rwa [show pt y = z from hq]⟩
  have hDall := closedPoint_mem_of_isPreconnected hT hs
    (U := Set.univ) isPreconnected_univ hO (Set.subset_univ _) hOne hD
    (fun w hw => (hsub (hpt w)).resolve_right hw)
  have hCD : C ∩ closedPoints T.left ⊆ D := by
    intro t ht
    obtain ⟨r, hr⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed t ht.2
    obtain ⟨w, rfl⟩ := (hCs r).1 (hr ▸ ht.1)
    exact hr ▸ hDall w (Set.mem_univ _)
  rw [← hC.closure_eq, ← JacobsonSpace.closure_inter_closedPoints_eq_closure hC.isLocallyClosed]
  exact closure_minimal hCD hD

universe u

private theorem exists_section_of_irreducible_closedImage
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {X T : Over (Spec (CommRingCat.of K))} [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    (hX : HasNormalStalks X.left) (p : T ⟶ X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [QuasiCompact p.left]
    (s : RationalPoint K X → RationalPoint K T) (hps : ∀ x, s x ≫ p = x)
    {C : Set T.left} (hC : IsClosed C) (hCi : IsIrreducible C)
    (hCs : ∀ q : RationalPoint K T, q.left (IsLocalRing.closedPoint K) ∈ C ↔ q ∈ range s) :
    ∃ σ : X ⟶ T, σ ≫ p = 𝟙 X ∧ ∀ x : RationalPoint K X, x ≫ σ = s x := by
  let Cl : Closeds T.left := ⟨C, hC⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Cl
  let i := I.subschemeι
  have hi : Set.range i = C := ReducedSubscheme.range_subschemeι_vanishingIdeal Cl
  let Z := Over.mk (i ≫ T.hom)
  let j : Z ⟶ T := Over.homMk i rfl
  let π := j ≫ p
  have : IsReduced Z.left := ReducedSubscheme.isReduced_vanishingIdeal_subscheme Cl
  have : IrreducibleSpace C := isIrreducible_iff_irreducibleSpace.mp hCi
  have : IrreducibleSpace Z.left :=
    (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hi)).irreducibleSpace_iff.mpr
      inferInstance
  have : IsIntegral Z.left := isIntegral_of_irreducibleSpace_of_isReduced Z.left
  have hlift (q : RationalPoint K T) (hq : q.left (IsLocalRing.closedPoint K) ∈ C) :
      ∃ z : RationalPoint K Z, z ≫ j = q := by
    have : QuasiCompact q.left := quasiCompact_of_rationalPoint q.left
    have : Subsingleton (Over.mk (𝟙 (Spec (CommRingCat.of K)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have : IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of K)))).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
    have hr : Set.range q.left ⊆ (Cl : Set T.left) := by
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    obtain ⟨l, hl⟩ := ReducedSubscheme.exists_lift_vanishingIdeal q.left Cl hr
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    change l ≫ i ≫ T.hom = 𝟙 _
    rw [← Category.assoc, hl]
    exact Over.w q
  have hmem (z : RationalPoint K Z) : (z ≫ j).left (IsLocalRing.closedPoint K) ∈ C := by
    rw [← hi]
    exact ⟨_, rfl⟩
  have hproj (z : RationalPoint K Z) (x : RationalPoint K X) (h : z ≫ j = s x) :
      z ≫ π = x := by
    rw [show π = j ≫ p from rfl, ← Category.assoc, h, hps]
  have hbij : Function.Bijective (fun z : RationalPoint K Z => z ≫ π) := by
    constructor
    · intro z z' hh
      obtain ⟨x, hx⟩ := (hCs (z ≫ j)).1 (hmem z)
      obtain ⟨x', hx'⟩ := (hCs (z' ≫ j)).1 (hmem z')
      have hxx' := (hproj z x hx.symm).symm.trans (hh.trans (hproj z' x' hx'.symm))
      have hz : z ≫ j = z' ≫ j := by rw [← hx, ← hx', hxx']
      apply Over.OverMorphism.ext
      exact (cancel_mono i).mp (congrArg (fun r => r.left) hz)
    · intro x
      obtain ⟨z, hz⟩ := hlift (s x) ((hCs _).2 ⟨x, rfl⟩)
      exact ⟨z, hproj z x hz⟩
  have : LocallyOfFiniteType π.left := inferInstanceAs (LocallyOfFiniteType (i ≫ p.left))
  have : IsSeparated π.left := inferInstanceAs (IsSeparated (i ≫ p.left))
  have : QuasiCompact π.left := inferInstanceAs (QuasiCompact (i ≫ p.left))
  have : IsIso ((Over.forget _).map π) :=
    isIso_of_bijective_rationalPoints_of_isIntegral π hX hbij
  have : IsIso π := isIso_of_reflects_iso π (Over.forget _)
  refine ⟨inv π ≫ j, ?_, ?_⟩
  · rw [Category.assoc, ← show π = j ≫ p from rfl, IsIso.inv_hom_id]
  · intro x
    obtain ⟨z, hz⟩ := hlift (s x) ((hCs _).2 ⟨x, rfl⟩)
    calc
      x ≫ (inv π ≫ j) = (z ≫ π) ≫ (inv π ≫ j) := by rw [hproj z x hz]
      _ = s x := by rw [Category.assoc, IsIso.hom_inv_id_assoc, hz]

/-- Assume `CompactImmersionZariskiClosedStatement`. Let `X` and `T` be smooth complex schemes
of pure relative dimensions `n` and `N`, with `X` integral and proper over `ℂ`, and let
`p : T ⟶ X` be a separated finite-type morphism over `ℂ`. Every holomorphic section `s` of `p`
on complex points comes from a morphism `σ : X ⟶ T` with `σ ≫ p = 𝟙 X` and `x ≫ σ = s x`
for every complex point `x` of `X`. -/
theorem exists_algebraic_section_of_compactImmersion
    (hC : CompactImmersionZariskiClosedStatement)
    {X T : Over (Spec (CommRingCat.of ℂ))} {n N : ℕ}
    (hX : SmoothOfRelativeDimension n X.hom) (hT : SmoothOfRelativeDimension N T.hom)
    [IsIntegral X.left] [IsProper X.hom]
    (p : T ⟶ X) [LocallyOfFiniteType p.left] [IsSeparated p.left] [QuasiCompact p.left]
    (s : RationalPoint ℂ X → RationalPoint ℂ T) (hps : ∀ x, s x ≫ p = x)
    (hs : letI := smoothSchemePointCharts hX
      letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s) :
    ∃ σ : X ⟶ T, σ ≫ p = 𝟙 X ∧ ∀ x : RationalPoint ℂ X, x ≫ σ = s x := by
  let := smoothSchemePointCharts hX
  let := smoothSchemePointCharts hT
  have := smoothSchemePointIsManifold hX
  have := smoothSchemePointIsManifold hT
  have := compactSpace_rationalPoint_complex X
  have : ConnectedSpace (RationalPoint ℂ X) := by
    let := schemePointTopology ℂ X ℂ
    exact (rationalSchemePointHomeomorph ℂ X).connectedSpace_iff.mpr
      (Langlands.Cohomology.ArtinComparison.connectedSpace_complexPoints_of_isIntegral X)
  let f (q : RationalPoint ℂ T) := q ≫ p
  have hf : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f :=
    contMDiff_rationalSchemePointsMap hT hX p
  have hcomp : f ∘ s = id := funext hps
  have hinj : Function.Injective s := (show Function.LeftInverse f s from hps).injective
  have hderiv x : Function.Injective
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x) := by
    intro v w hvw
    have hd := mfderiv_comp_apply x (hf.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [hcomp, mfderiv_id] at hd
    exact (hd v).trans (by rw [hvw]; exact (hd w).symm)
  have : IsSeparated T.hom := by rw [← Over.w p]; infer_instance
  have : QuasiCompact T.hom := by rw [← Over.w p]; infer_instance
  obtain ⟨C, hCcl, hCs⟩ := hC T N hT inferInstance inferInstance n (RationalPoint ℂ X)
    s hs hinj hderiv
  have : Smooth X.hom := @SmoothOfRelativeDimension.smooth n _ _ X.hom hX
  exact exists_section_of_irreducible_closedImage
    (smoothNormalDomainStalks (.of ℂ) X.hom inferInstance) p s hps hCcl
    (isIrreducible_of_closed_rationalImage hT s hs hCcl hCs) hCs

/-- Under the hypotheses of `exists_algebraic_section_of_compactImmersion`, including
`CompactImmersionZariskiClosedStatement`: the algebraic section realizing the given holomorphic
section on complex points. -/
noncomputable def algebraicSectionOfCompactImmersion
    (hC : CompactImmersionZariskiClosedStatement)
    {X T : Over (Spec (CommRingCat.of ℂ))} {n N : ℕ}
    (hX : SmoothOfRelativeDimension n X.hom) (hT : SmoothOfRelativeDimension N T.hom)
    [IsIntegral X.left] [IsProper X.hom]
    (p : T ⟶ X) [LocallyOfFiniteType p.left] [IsSeparated p.left] [QuasiCompact p.left]
    (s : RationalPoint ℂ X → RationalPoint ℂ T) (hps : ∀ x, s x ≫ p = x)
    (hs : letI := smoothSchemePointCharts hX
      letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s) :
    {σ : X ⟶ T // σ ≫ p = 𝟙 X ∧ ∀ x : RationalPoint ℂ X, x ≫ σ = s x} :=
  let e := exists_algebraic_section_of_compactImmersion hC hX hT p s hps hs
  ⟨e.choose, e.choose_spec⟩

end Langlands.AlgebraicGeometry.PointManifold
