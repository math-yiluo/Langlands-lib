import Langlands.GroupScheme.SmoothTorsionEtale
import Langlands.AlgebraicGeometry.ProperOfFibres.NoetherianCore
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.ResidueField

/-! # Torsion in the kernel of a generically injective homomorphism over a domain -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

/-- A section of an étale morphism of schemes is an open immersion. -/
theorem isOpenImmersion_of_etale_section {X Y : Scheme.{u}} (p : X ⟶ Y) [Etale p]
    (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) : IsOpenImmersion s := by
  let : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
      fun _ _ _ _ ↦ inferInstanceAs (IsOpenImmersion _)
  have : IsOpenImmersion (s ≫ p) := by rw [hs]; infer_instance
  exact MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale) s p inferInstance
    inferInstance

/-- If the unit section of a monoid object over `S` is an open immersion, then a point whose
image lies in the image of the unit section is the unit point. -/
theorem eq_one_of_range_subset_unit {S : Scheme.{u}} {M : Over S} [MonObj M]
    [IsOpenImmersion η[M].left] {Y : Over S} (g : Y ⟶ M)
    (h : Set.range g.left ⊆ Set.range η[M].left) : g = 1 := by
  apply Over.OverMorphism.ext
  have hl := IsOpenImmersion.lift_fac η[M].left g.left h
  have hl' : IsOpenImmersion.lift η[M].left g.left h = Y.hom := by
    have h1 := congrArg (· ≫ M.hom) hl
    simp only [Category.assoc, Over.w] at h1
    simpa using h1
  calc g.left = IsOpenImmersion.lift η[M].left g.left h ≫ η[M].left := hl.symm
    _ = Y.hom ≫ η[M].left := by rw [hl']
    _ = (1 : Y ⟶ M).left := by rw [Hom.one_def]; rfl

variable {V : Type u} [CommRing V] [IsDomain V] (K : Type u) [Field K] [Algebra V K]
  [IsFractionRing V K]

/-- Let `V` be a domain with fraction field `K`, and let `φ : G ⟶ H` be a homomorphism of
commutative group schemes over `Spec V`, smooth over `Spec V`, with `G` separated. Suppose
that `φ` has trivial kernel on points over the generic point: for every scheme `T` over
`Spec K`, every point of `G` over `T` (viewed over `Spec V`) that is killed by `φ` is the
unit. If `m` is invertible in `V`,
then every `m`-torsion point of `G`, over any test object, that is killed by `φ` is the unit.

The torsion schemes `G[m]` and `H[m]` are étale, so their unit sections are open; the unit
section of `G[m]` is also closed. A point of `G[m]` mapping into the unit section of `H[m]`
and lying outside the unit section of `G[m]` would generize, by flatness, to such a point over
the generic point of `Spec V`, which the generic hypothesis excludes. -/
theorem eq_one_of_pow_eq_one_of_comp_eq_one
    (G H : Grp (Over (Spec (CommRingCat.of V)))) [IsCommMonObj G.X] [IsCommMonObj H.X]
    [Smooth G.X.hom] [IsSeparated G.X.hom] [Smooth H.X.hom] (φ : G ⟶ H)
    (hgen : ∀ (T : Over (Spec (CommRingCat.of K)))
      (a : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap V K)))).obj T ⟶ G.X),
      a ≫ φ.hom.hom = 1 → a = 1)
    {m : ℕ} (hm : IsUnit (m : V)) {Y : Over (Spec (CommRingCat.of V))} (y : Y ⟶ G.X)
    (hy : y ^ m = 1) (hφ : y ≫ φ.hom.hom = 1) : y = 1 := by
  let S := Spec (CommRingCat.of V)
  let j := Spec.map (CommRingCat.ofHom (algebraMap V K))
  have hmΓ : IsUnit (m : Γ(S, ⊤)) := by
    simpa using hm.map (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom
  let E := torsion G (m : ℤ)
  let F := torsion H (m : ℤ)
  let ιG := (torsionι G (m : ℤ)).hom.hom
  let ιF := (torsionι H (m : ℤ)).hom.hom
  have : Etale E.X.hom := torsion_etale_of_smooth G m hmΓ
  have : Etale F.X.hom := torsion_etale_of_smooth H m hmΓ
  -- The homomorphism restricted to torsion.
  have hpow : (ιG ≫ φ.hom.hom) ^ m = 1 := by
    have hι : ιG ^ m = 1 := (exists_torsion_lift_iff_pow G m ιG).mp ⟨𝟙 _, Category.id_comp _⟩
    rw [← MonObj.pow_comp, hι, MonObj.one_comp]
  obtain ⟨φm, hφm⟩ := (exists_torsion_lift_iff_pow H m (ιG ≫ φ.hom.hom)).mpr hpow
  -- Unit sections of the torsion schemes.
  have hsE : η[E.X].left ≫ E.X.hom = 𝟙 (Spec (CommRingCat.of V)) := (Over.w η[E.X]).trans rfl
  have hsF : η[F.X].left ≫ F.X.hom = 𝟙 (Spec (CommRingCat.of V)) := (Over.w η[F.X]).trans rfl
  have : IsOpenImmersion η[E.X].left := isOpenImmersion_of_etale_section E.X.hom _ hsE
  have : IsOpenImmersion η[F.X].left := isOpenImmersion_of_etale_section F.X.hom _ hsF
  have : IsSeparated E.X.hom := by
    rw [← Over.w ιG]
    infer_instance
  have : IsClosedImmersion η[E.X].left := by
    have : IsClosedImmersion (η[E.X].left ≫ E.X.hom) := by
      rw [hsE]
      exact MorphismProperty.id_mem @IsClosedImmersion _
    exact IsClosedImmersion.of_comp η[E.X].left E.X.hom
  -- Points over the generic point.
  let ξ : PrimeSpectrum V := ⟨⊥, Ideal.isPrime_bot⟩
  have hgenpt : ∀ z : E.X.left, E.X.hom z = ξ →
      φm.left z ∈ Set.range η[F.X].left → z ∈ Set.range η[E.X].left := by
    intro z hz hφz
    have hzr : z ∈ Set.range (pullback.fst E.X.hom j) := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hz]
      exact Langlands.AlgebraicGeometry.ProperOfFibres.bot_mem_range_SpecMap_of_injective
        (algebraMap V K) (IsFractionRing.injective V K)
    obtain ⟨w, rfl⟩ := hzr
    let r := (pullback E.X.hom j).fromSpecResidueField w
    let p := r ≫ pullback.fst E.X.hom j
    let Y' : Over S := (Over.map j).obj (Over.mk (r ≫ pullback.snd E.X.hom j))
    let P : Y' ⟶ E.X := Over.homMk p (by
      change (r ≫ pullback.fst E.X.hom j) ≫ E.X.hom = (r ≫ pullback.snd E.X.hom j) ≫ j
      rw [Category.assoc, pullback.condition, Category.assoc])
    obtain ⟨x₀, hx₀⟩ : w ∈ Set.range r := by
      rw [Scheme.range_fromSpecResidueField]
      exact Set.mem_singleton w
    have hp : ∀ x, p x = pullback.fst E.X.hom j w := by
      intro x
      have hx : r x = w := by
        have : r x ∈ Set.range r := ⟨x, rfl⟩
        rwa [Scheme.range_fromSpecResidueField] at this
      change pullback.fst E.X.hom j (r x) = _
      rw [hx]
    have hP1 : P ≫ φm = 1 := by
      apply eq_one_of_range_subset_unit
      rintro _ ⟨x, rfl⟩
      change φm.left (p x) ∈ _
      rw [hp x]
      exact hφz
    have hgP : P ≫ ιG = 1 := by
      refine hgen (Over.mk (r ≫ pullback.snd E.X.hom j)) (P ≫ ιG) ?_
      rw [Category.assoc, ← hφm, ← Category.assoc, hP1, MonObj.one_comp]
    have hP : P = 1 := by
      apply (cancel_mono ιG).mp
      rw [hgP, MonObj.one_comp]
    refine ⟨Y'.hom x₀, ?_⟩
    have h1 : P.left x₀ = (1 : Y' ⟶ E.X).left x₀ := by rw [hP]
    rw [← hp x₀]
    change _ = P.left x₀
    rw [h1, Hom.one_def]
    rfl
  -- Every point of the torsion killed by `φ` lies in the unit section.
  have hkey : ∀ z : E.X.left, φm.left z ∈ Set.range η[F.X].left →
      z ∈ Set.range η[E.X].left := by
    intro z hφz
    by_contra hz
    let O : Set E.X.left :=
      (Set.range η[E.X].left)ᶜ ∩ φm.left ⁻¹' Set.range η[F.X].left
    have hO : IsOpen O :=
      (η[E.X].left.isClosedEmbedding.isClosed_range.isOpen_compl).inter
        (η[F.X].left.isOpenEmbedding.isOpen_range.preimage φm.left.continuous)
    have hzO : z ∈ O := ⟨hz, hφz⟩
    have hspec : ξ ⤳ E.X.hom z := by
      rw [← PrimeSpectrum.le_iff_specializes]
      exact bot_le (a := (E.X.hom z : PrimeSpectrum V).asIdeal)
    obtain ⟨z', hz'z, hz'⟩ := Flat.generalizingMap E.X.hom hspec
    have hz'O : z' ∈ O := hz'z.mem_open hO hzO
    exact hz'O.1 (hgenpt z' hz' hz'O.2)
  -- Conclusion.
  obtain ⟨σ, hσ⟩ := (exists_torsion_lift_iff_pow G m y).mpr hy
  have hσφ : σ ≫ φm = 1 := by
    apply (cancel_mono ιF).mp
    rw [Category.assoc, hφm, ← Category.assoc, hσ, hφ, MonObj.one_comp]
  have hσ1 : σ = 1 := by
    apply eq_one_of_range_subset_unit
    rintro _ ⟨x, rfl⟩
    apply hkey
    change (σ ≫ φm).left x ∈ _
    rw [hσφ, Hom.one_def]
    exact ⟨Y.hom x, rfl⟩
  rw [← hσ, hσ1, MonObj.one_comp]

end Langlands.GroupScheme
