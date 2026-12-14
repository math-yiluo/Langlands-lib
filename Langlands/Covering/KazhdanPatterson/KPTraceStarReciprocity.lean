import Langlands.Covering.KazhdanPatterson.KPTraceCompletedSigns
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
import Langlands.Covering.KazhdanPatterson.KPTraceCommutingEllipticity
import Langlands.Covering.KazhdanPatterson.KPStarSignNonvanishing

/-! # Reciprocity of the elliptic star signs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Polynomial KTheory NumberField IsDedekindDomain Global.AdelicFunctoriality JacquetLanglands
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {r n : ℕ} [NeZero n]

/-- Restrict both finite and infinite places of the extension to the ground field. -/
def kpTracePlaceBelow (K : Type) [Field K] [NumberField K] [Algebra K L] :
    NumberFieldPlace L → NumberFieldPlace K :=
  Sum.map (fun w => w.under (𝓞 K)) (fun w => w.comap (algebraMap K L))

/-- The extension-field sign over a base place, times the discriminant sign. -/
def kpTraceFieldSign (a d : Lˣ) (R : Kˣ) (v : NumberFieldPlace K) : ℤˣ :=
  (∏ᶠ w ∈ {w | kpTracePlaceBelow K w = v}, kpTraceQuadraticSign a d w) *
    kpTraceQuadraticSign (-1) R v

theorem kpTraceFieldSign_reciprocity (a d : Lˣ) (R : Kˣ) :
    Function.HasFiniteMulSupport (kpTraceFieldSign a d R) ∧ (∏ᶠ v, kpTraceFieldSign a d R v) = 1 := by
  obtain ⟨hf, hp⟩ := kpTraceQuadraticSign_group (kpTracePlaceBelow K) a d
  have hg := kpTraceQuadraticSign_finite (-1) R
  refine ⟨hf.mul hg, ?_⟩
  unfold kpTraceFieldSign
  rw [finprod_mul_distrib hf hg, hp, kpTraceQuadraticSign_product, mul_one]

theorem kpTraceFieldSign_finitePlace (a d : Lˣ) (R : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    kpTraceFieldSign a d R (.inl v) =
      (∏ w : FinitePlacesAbove L v, kpTraceQuadraticSign a d (.inl w.1)) *
        kpTraceQuadraticSign (-1) R (.inl v) := by
  let j : FinitePlacesAbove L v → NumberFieldPlace L := fun w => .inl w.val
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Sum.inl.inj h)
  have he : {w : NumberFieldPlace L | kpTracePlaceBelow K w = .inl v} = Set.range j := by
    ext w
    constructor
    · intro hw
      cases w with
      | inl w =>
        have e : w.under (𝓞 K) = v := Sum.inl.inj hw
        exact ⟨⟨w, ⟨congrArg HeightOneSpectrum.asIdeal e.symm⟩⟩, rfl⟩
      | inr w => cases (show Sum.inr (w.comap (algebraMap K L)) = (Sum.inl v : NumberFieldPlace K) from hw)
    · rintro ⟨w, rfl⟩
      exact congrArg Sum.inl (finitePlacesAbove_under v w)
  rw [kpTraceFieldSign, he, finprod_mem_range hj, finprod_eq_prod_of_fintype]

private theorem quadratic_complex (a d : Kˣ) {v : InfinitePlace K} (hv : v.IsComplex) :
    kpTraceQuadraticSign a d (.inr v) = 1 := by
  unfold kpTraceQuadraticSign
  have h (hζ : (primitiveRoots 2 K).Nonempty) : placeSteinbergSymbol hζ (.inr v)
      (Units.map (algebraMap K (placeCompletion K (.inr v))).toMonoidHom a)
      (Units.map (algebraMap K (placeCompletion K (.inr v))).toMonoidHom d) = 1 :=
    (infinitePlaceSteinbergSymbol_algebraMap hζ v a d).trans
      (infiniteHilbertSymbol_of_isComplex hζ hv a d)
  rw [h, map_one]

theorem kpTraceFieldSign_complex (a d : Lˣ) (R : Kˣ) {v : InfinitePlace K} (hv : v.IsComplex) :
    kpTraceFieldSign a d R (.inr v) = 1 := by
  rw [kpTraceFieldSign, quadratic_complex _ _ hv, mul_one]
  apply finprod_mem_eq_one_of_forall_eq_one
  rintro (w | w) hw
  · cases (show Sum.inl (w.under (𝓞 K)) = (Sum.inr v : NumberFieldPlace K) from hw)
  · apply quadratic_complex
    have e : w.comap (algebraMap K L) = v := Sum.inr.inj hw
    exact InfinitePlace.not_isReal_iff_isComplex.mp fun h =>
      (InfinitePlace.not_isReal_iff_isComplex.mpr hv) (e ▸ h.comap (algebraMap K L))

variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)

theorem kpTraceStarFamily_of_even (he : Even n) (x : GeneralLinear r K) (b : PowerBasis K L)
    (a d : Lˣ) (R : Kˣ) (hχ : x.val.charpoly = minpoly K b.gen)
    (ha : b.gen = (a : L)) (hd : kpStarSecondEntry r (minpoly K b.gen) b.gen = (d : L))
    (hR : kpRootSumDiscriminant x.val = (R : K)) :
    kpTraceStarFamily C x (fun v => kpSignRootOfUnity he (kpTraceFieldSign a d R v)) := by
  obtain ⟨hf, hp⟩ := kpTraceFieldSign_reciprocity a d R
  apply kpTrace_exists_star_family
  · refine hf.subset ?_
    intro v hv h
    exact hv (by dsimp only; rw [h, map_one])
  · rw [← MonoidHom.map_finprod _ hf, hp, map_one]
  · intro v
    rw [kpTraceFieldSign_finitePlace, kpTraceFiniteSign, dite_eq_left he,
      ← kpTraceCompletedStarSign v x b a d R hχ ha hd hR]
    rfl

/-- An elliptic regular power has a reciprocal star family with no complex sign. -/
theorem kpTraceStarFamily_of_elliptic (x : GeneralLinear r K) (hx : IsRegularElliptic (x ^ n)) :
    ∃ u : NumberFieldPlace K → rootsOfUnity n K, kpTraceStarFamily C x u ∧
      ∀ v : InfinitePlace K, v.IsComplex → u (.inr v) = 1 := by
  by_cases he : Even n
  · have hi := (kpTrace_elliptic_of_commute hx (kpRegular_of_regular_pow hx.1)
      ((Commute.refl x).pow_left n)).2
    let L := AdjoinRoot x.val.charpoly
    let : Fact (Irreducible x.val.charpoly) := ⟨hi⟩
    let b : PowerBasis K L := AdjoinRoot.powerBasis hi.ne_zero
    have : FiniteDimensional K L := b.finite
    let : NumberField L := NumberField.of_module_finite K L
    have hχ : x.val.charpoly = minpoly K b.gen :=
      (AdjoinRoot.minpoly_powerBasis_gen_of_monic x.val.charpoly_monic hi.ne_zero).symm
    obtain ⟨hR, hs⟩ := kpStarSignNonvanishing (NeZero.ne n) he x hx.1
    obtain ⟨ha, hd⟩ := hs b.gen ((congrArg (aeval b.gen) hχ).trans (minpoly.aeval _ _))
    let a := Units.mk0 _ ha
    let d := Units.mk0 _ hd
    let R := Units.mk0 _ hR
    refine ⟨_, kpTraceStarFamily_of_even C he x b a d R hχ rfl ?_ rfl, ?_⟩
    · rw [← hχ]
      rfl
    · intro v hv
      rw [kpTraceFieldSign_complex _ _ _ hv, map_one]
  · exact ⟨1, kpTraceStarFamily_of_odd C x (Nat.not_even_iff_odd.mp he), fun _ _ => rfl⟩

end Langlands.KazhdanPatterson
