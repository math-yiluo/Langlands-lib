import Langlands.AlgebraicGeometry.PointManifold.Analytic.CompactImmersionComponent
import Langlands.Analysis.SeveralComplex.HolomorphicImageDimension
import Langlands.CommutativeAlgebra.IntegralAlgebraicDependence
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Algebraic dependence along a compact submanifold with Zariski-closed image

Let `s` be a holomorphic map from a compact complex manifold `M` of dimension `d` to the complex
points of a smooth complex scheme `T`, whose image is exactly the set of complex points of a
closed subset `C` of `T`. Then any `d + 1` regular functions on an affine open `W` of `T`
satisfy a nonzero polynomial relation over `ℂ` at every point of `M` sent into `W`.

The algebra of functions on `C ∩ W(ℂ)` given by regular functions on `W` is reduced and of finite
type, so by Noether normalization it is integral over a polynomial ring in some `r` coordinates
`z`. Lying over and the Nullstellensatz give, for every `v ∈ ℂ^r`, a complex point of `W` at
which `z` takes the value `v` and at which every regular function vanishing on `C ∩ W(ℂ)`
vanishes; since `C` is closed, this point lies in `C`, hence in the image of `s`. Thus `z ∘ s`
maps the open set `s⁻¹(W)` onto `ℂ^r`, which forces `r ≤ d` by a Hausdorff dimension count, and
`d + 1` elements of an algebra integral over `r ≤ d` coordinates are algebraically
dependent. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology Langlands.Analysis.SeveralComplex Langlands.CommutativeAlgebra

attribute [local instance] rationalSchemeTopology

variable {T : Over (Spec (CommRingCat.of ℂ))}

theorem coordValue_sectionsCoordEquiv (W : T.left.Opens) (f : Γ(T.left, W))
    (q : RationalPoint ℂ T) :
    coordValue W (sectionsCoordEquiv W f) q = localValue T W f q := by
  rw [coordValue, RingEquiv.symm_apply_apply]

variable {N : ℕ} (hT : SmoothOfRelativeDimension N T.hom)

include hT in
/-- **Algebraic dependence along a submanifold with Zariski-closed image.** Let `s` be a
holomorphic map from a compact complex manifold of dimension `d` to the complex points of a
smooth complex scheme `T`, and let `C` be a closed subset of `T` whose complex points are exactly
the points of the image of `s`. Then any `d + 1` sections of the structure sheaf over an affine
open `W` satisfy a nonzero polynomial relation over `ℂ` at the image of every point of the
source sent into `W`. -/
theorem exists_relation_of_isClosed {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M]
    {s : M → RationalPoint ℂ T}
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    (C : TopologicalSpace.Closeds T.left)
    (hCs : ∀ q : RationalPoint ℂ T, q.left (IsLocalRing.closedPoint ℂ) ∈ C ↔ q ∈ range s)
    {W : T.left.Opens} (hW : IsAffineOpen W) (b : Fin (d + 1) → Γ(T.left, W)) :
    ∃ Q : MvPolynomial (Fin (d + 1)) ℂ, Q ≠ 0 ∧
      ∀ (x : M) (hx : (s x).left (IsLocalRing.closedPoint ℂ) ∈ W),
        MvPolynomial.eval
          (fun i => Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i))) Q = 0 := by
  classical
  let := smoothSchemePointCharts hT
  have : SmoothOfRelativeDimension N T.hom := hT
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth N T.hom
  have : LocallyOfFiniteType T.hom := inferInstance
  have : IsAffine (openOver ℂ T W).left := hW
  have : LocallyOfFiniteType (openOver ℂ T W).hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ T.hom))
  have : Algebra.FiniteType ℂ (AffineCoordinateRing ℂ (openOver ℂ T W)) := inferInstance
  -- the algebra of regular functions on the complex points of `C` over `W`
  let R : Set (RationalPoint ℂ (openOver ℂ T W)) := {r | r ≫ openOverι ℂ T W ∈ range s}
  let E : R → (AffineCoordinateRing ℂ (openOver ℂ T W) →ₐ[ℂ] ℂ) := fun r =>
    Analytic.regularEvaluation (rationalPointEquiv ℂ _ r.1)
  let Φ : AffineCoordinateRing ℂ (openOver ℂ T W) →ₐ[ℂ] (R → ℂ) := AlgHom.pi E
  have hΦ : ∀ c (r : R), Φ c r = coordValue W c (r.1 ≫ openOverι ℂ T W) := by
    intro c r
    rw [coordValue_comp]
    rfl
  have : Algebra.FiniteType ℂ Φ.range :=
    Algebra.FiniteType.of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
  have : IsNoetherianRing Φ.range := Algebra.FiniteType.isNoetherianRing ℂ _
  have : IsReduced Φ.range := isReduced_of_injective Φ.range.val Subtype.val_injective
  let c : Fin (d + 1) → Φ.range := fun i => Φ.rangeRestrict (sectionsCoordEquiv W (b i))
  -- a relation in the algebra gives the required relation
  suffices hB : ∃ Q : MvPolynomial (Fin (d + 1)) ℂ, Q ≠ 0 ∧ MvPolynomial.aeval c Q = 0 by
    obtain ⟨Q, hQ0, hQ⟩ := hB
    refine ⟨Q, hQ0, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := exists_rationalPoint_lift W (s x) hx
    have hrR : r ∈ R := ⟨x, hr.symm⟩
    let ev : Φ.range →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : R => ℂ) ⟨r, hrR⟩).comp Φ.range.val
    have key : ∀ i, Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i)) = ev (c i) := by
      intro i
      rw [← localValue_of_mem _ hx]
      change _ = Φ (sectionsCoordEquiv W (b i)) ⟨r, hrR⟩
      rw [hΦ, hr, coordValue_sectionsCoordEquiv]
    have h := congrArg ev hQ
    rw [map_zero, MvPolynomial.comp_aeval_apply] at h
    rw [show (fun i => Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i))) =
      fun i => ev (c i) from funext key]
    exact h
  by_cases hnt : Nontrivial Φ.range
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩
  -- Noether normalization
  obtain ⟨r', g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg ℂ Φ.range
  let z : Fin r' → Φ.range := fun i => g (MvPolynomial.X i)
  have hgz : (MvPolynomial.aeval z : MvPolynomial (Fin r') ℂ →ₐ[ℂ] Φ.range) = g :=
    (MvPolynomial.aeval_unique g).symm
  -- every value of the normalizing coordinates is taken at a complex point of `C`
  have hsurjpt : ∀ v : Fin r' → ℂ, ∃ ρ : R, ∀ i, (z i : R → ℂ) ρ = v i := by
    intro v
    let : Algebra (MvPolynomial (Fin r') ℂ) Φ.range := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin r') ℂ) Φ.range := ⟨hgint⟩
    let ev : MvPolynomial (Fin r') ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval v
    have hevs : Function.Surjective ev := fun t => ⟨MvPolynomial.C t, by simp [ev]⟩
    have : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hevs
    obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Φ.range)
      (RingHom.ker ev) (by
        intro p hp
        have hp0 : g p = 0 := hp
        rw [hginj (hp0.trans (map_zero g).symm)]
        exact zero_mem _)
    let := Ideal.Quotient.field Q
    have : Module.Finite ℂ (Φ.range ⧸ Q) := finite_of_finite_type_of_isJacobsonRing ℂ _
    have : Algebra.IsIntegral ℂ (Φ.range ⧸ Q) := Algebra.IsIntegral.of_finite ℂ _
    have : Algebra.IsAlgebraic ℂ (Φ.range ⧸ Q) := Algebra.IsIntegral.isAlgebraic
    have : Algebra.IsSeparable ℂ (Φ.range ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have hbij : Function.Bijective (Algebra.ofId ℂ (Φ.range ⧸ Q)) :=
      IsSepClosed.algebraMap_bijective ℂ _
    let χ : Φ.range →ₐ[ℂ] ℂ :=
      (AlgEquiv.ofBijective _ hbij).symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q)
    have hχz : ∀ i, χ (z i) = v i := by
      intro i
      have hmem : MvPolynomial.X i - MvPolynomial.C (v i) ∈ RingHom.ker ev := by
        simp [ev, RingHom.mem_ker]
      rw [← hQ] at hmem
      have h2 : z i - algebraMap ℂ Φ.range (v i) ∈ Q := by
        have hz : algebraMap (MvPolynomial (Fin r') ℂ) Φ.range
            (MvPolynomial.X i - MvPolynomial.C (v i)) = z i - algebraMap ℂ Φ.range (v i) := by
          change g _ = _
          rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        rw [← hz]
        exact hmem
      have h4 : Ideal.Quotient.mkₐ ℂ Q (z i - algebraMap ℂ Φ.range (v i)) = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
      have h3 : χ (z i - algebraMap ℂ Φ.range (v i)) = 0 := by
        simp only [χ, AlgHom.comp_apply, h4, map_zero]
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h3
      exact h3
    -- the complex point of `W` given by `χ`
    let χA : AffineCoordinateRing ℂ (openOver ℂ T W) →ₐ[ℂ] ℂ := χ.comp Φ.rangeRestrict
    let p : RationalPoint ℂ (openOver ℂ T W) :=
      (rationalPointEquiv ℂ _).symm ((affineSchemePointEquiv ℂ _ ℂ).symm χA)
    have hpev : ∀ a, Analytic.regularEvaluation (rationalPointEquiv ℂ _ p) a = χA a := by
      intro a
      change ((affineSchemePointEquiv ℂ _ ℂ) ((rationalPointEquiv ℂ _)
        ((rationalPointEquiv ℂ _).symm ((affineSchemePointEquiv ℂ _ ℂ).symm χA)))).toAlgHom a = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    -- it lies in `C`, since `C` is closed
    have hpR : p ∈ R := by
      refine (hCs _).mp ?_
      by_contra hpC
      obtain ⟨f, hfle, hpf⟩ := hW.exists_basicOpen_le
        (V := (⟨(C : Set T.left)ᶜ, C.isClosed.isOpen_compl⟩ : T.left.Opens))
        ⟨_, hpC⟩ (mem_of_openOverι W p)
      have hΦf : Φ (sectionsCoordEquiv W f) = 0 := by
        funext ρ
        rw [hΦ, coordValue_sectionsCoordEquiv]
        by_contra hne
        exact hfle ((mem_basicOpen_iff_localValue_ne_zero f _).mpr hne) ((hCs _).mpr ρ.2)
      have h0 : χA (sectionsCoordEquiv W f) = 0 := by
        change χ (Φ.rangeRestrict _) = 0
        rw [show Φ.rangeRestrict (sectionsCoordEquiv W f) = 0 from Subtype.ext hΦf, map_zero]
      rw [← hpev, ← coordValue_comp, coordValue_sectionsCoordEquiv] at h0
      exact (mem_basicOpen_iff_localValue_ne_zero f _).mp hpf h0
    refine ⟨⟨p, hpR⟩, fun i => ?_⟩
    obtain ⟨a', ha'⟩ := Φ.rangeRestrict_surjective (z i)
    rw [← hχz i, ← ha']
    exact hpev a'
  -- the dimension bound `r' ≤ d`
  have hr'd : r' ≤ d := by
    choose a ha using fun i => Φ.rangeRestrict_surjective (z i)
    refine le_of_image_eq_univ (S := {x | (s x).left (IsLocalRing.closedPoint ℂ) ∈ W})
      (Z := fun x i => coordValue W (a i) (s x)) (fun x hx => ?_) ?_
    · exact contMDiffAt_pi_module_iff.mpr fun i =>
        (contMDiffAt_coordValue W hT (a i) hx).comp x (hs x)
    · refine eq_univ_of_forall fun v => ?_
      obtain ⟨ρ, hρ⟩ := hsurjpt v
      obtain ⟨x, hx⟩ := ρ.2
      refine ⟨x, ?_, ?_⟩
      · change (s x).left (IsLocalRing.closedPoint ℂ) ∈ W
        rw [hx]
        exact mem_of_openOverι W ρ.1
      · funext i
        change coordValue W (a i) (s x) = v i
        rw [hx, ← hΦ, ← hρ i, ← ha i]
        rfl
  -- algebraic dependence of `d + 1` elements
  exact exists_aeval_eq_zero_of_isIntegral z (hgz ▸ hgint) (by omega) c

end Langlands.AlgebraicGeometry.PointManifold
