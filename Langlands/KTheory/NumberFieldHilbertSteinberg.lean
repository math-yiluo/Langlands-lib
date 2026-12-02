import Langlands.KTheory.ArchimedeanHilbertSymbolProof
import Langlands.KTheory.HilbertNormResidueSteinbergProof
import Langlands.KTheory.HilbertNormResidueTameProof
import Langlands.KTheory.NumberFieldHilbertProductProof

/-! # The Hilbert symbols of a number field as Steinberg symbols on its completions

For a number field `K` containing a primitive `n`-th root of unity, the local Hilbert symbols
at all places, finite and infinite, are Steinberg symbols on the completions of `K` with values
in the group of `n`-th roots of unity of `K`. Almost all of them are trivial on the local units,
every element of `Kˣ` is a local unit at almost all places, and their product over all places
is trivial on pairs of elements of `Kˣ`. -/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Filter
open Langlands.ClassFieldTheory.Local ValuativeRel

universe u

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

section Finite

variable (v : HeightOneSpectrum (𝓞 K))

/-- On the completion at a finite place the valuation relation is the comparison of norms. -/
theorem finitePlaceCompletion_vle_iff (x y : (HeightOneSpectrum.adicAbv K v).Completion) :
    x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖ :=
  (NNReal.coe_le_coe (r₁ := ‖x‖₊) (r₂ := ‖y‖₊)).symm

/-- The norm of the image of an element of `K` in the completion at a finite place is its
`v`-adic absolute value. -/
theorem norm_algebraMap_finitePlaceCompletion (a : K) :
    ‖algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a‖ =
      HeightOneSpectrum.adicAbv K v a := by
  change ‖(((WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).symm a :
    WithAbs (HeightOneSpectrum.adicAbv K v)) : (HeightOneSpectrum.adicAbv K v).Completion)‖ = _
  rw [UniformSpace.Completion.norm_coe]
  rfl

/-- The units of the completion of `K` at a finite place: the unit group of the valuation ring
of the normalized valuation. -/
def finitePlaceUnits : Subgroup (HeightOneSpectrum.adicAbv K v).Completionˣ :=
  (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion).valuationSubring.unitGroup

variable {v} in
/-- A unit of the completion at a finite place is a local unit exactly when its norm is one. -/
theorem mem_finitePlaceUnits_iff (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    a ∈ finitePlaceUnits v ↔ ‖(a : (HeightOneSpectrum.adicAbv K v).Completion)‖ = 1 := by
  rw [finitePlaceUnits, Valuation.mem_unitGroup_iff, ← norm_one
    (α := (HeightOneSpectrum.adicAbv K v).Completion), le_antisymm_iff, le_antisymm_iff,
    ← finitePlaceCompletion_vle_iff, ← finitePlaceCompletion_vle_iff,
    Valuation.vle_iff_le (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion),
    Valuation.vle_iff_le (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion),
    map_one]

/-- The image in the completion at `v` of an element of `Kˣ` of `v`-adic absolute value one is
a local unit. -/
theorem units_map_algebraMap_mem_finitePlaceUnits {a : Kˣ}
    (ha : HeightOneSpectrum.adicAbv K v (a : K) = 1) :
    Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a ∈
      finitePlaceUnits v := by
  rw [mem_finitePlaceUnits_iff]
  exact (norm_algebraMap_finitePlaceCompletion v (a : K)).trans ha

/-- A nonzero element of a number field has absolute value one at almost all finite places. -/
theorem eventually_adicAbv_eq_one {a : K} (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, HeightOneSpectrum.adicAbv K v a = 1 := by
  have h : (Function.mulSupport fun w : FinitePlace K => w a).Finite :=
    FinitePlace.hasFiniteMulSupport ha
  rw [eventually_cofinite]
  refine (h.image FinitePlace.equivHeightOneSpectrum).subset ?_
  intro v hv
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm v, ?_, Equiv.apply_symm_apply _ _⟩
  rw [Function.mem_mulSupport, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding]
  exact hv

omit [NeZero n] in
/-- If `n` has `v`-adic absolute value one, it is nonzero in the residue field of the
completion at `v`. -/
theorem natCast_residue_finitePlaceCompletion_ne_zero
    (hv : HeightOneSpectrum.adicAbv K v (n : K) = 1) :
    (n : 𝓀[(HeightOneSpectrum.adicAbv K v).Completion]) ≠ 0 := by
  have hn : ((n : 𝒪[(HeightOneSpectrum.adicAbv K v).Completion]) :
      (HeightOneSpectrum.adicAbv K v).Completion) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion (n : K) := by
    rw [map_natCast]
    rfl
  have hnorm : ‖((n : 𝒪[(HeightOneSpectrum.adicAbv K v).Completion]) :
      (HeightOneSpectrum.adicAbv K v).Completion)‖ = 1 := by
    rw [hn, norm_algebraMap_finitePlaceCompletion, hv]
  have hval : valuation (HeightOneSpectrum.adicAbv K v).Completion
      ((n : 𝒪[(HeightOneSpectrum.adicAbv K v).Completion]) :
        (HeightOneSpectrum.adicAbv K v).Completion) = 1 := by
    rw [← map_one (valuation (HeightOneSpectrum.adicAbv K v).Completion), le_antisymm_iff,
      ← Valuation.vle_iff_le, ← Valuation.vle_iff_le, finitePlaceCompletion_vle_iff,
      finitePlaceCompletion_vle_iff, hnorm, norm_one]
    exact ⟨le_rfl, le_rfl⟩
  have hu : IsUnit (n : 𝒪[(HeightOneSpectrum.adicAbv K v).Completion]) :=
    (Valuation.integer.integers
      (valuation (HeightOneSpectrum.adicAbv K v).Completion)).isUnit_of_one' hval
  have h := hu.map (IsLocalRing.residue 𝒪[(HeightOneSpectrum.adicAbv K v).Completion])
  rw [map_natCast] at h
  exact h.ne_zero

/-- **The Hilbert symbol at a finite place as a Steinberg symbol.** The arithmetic Hilbert
norm-residue symbol of the completion of `K` at `v`, with values carried back to the `n`-th
roots of unity of `K`. -/
def finitePlaceSteinbergSymbol (hζ : (primitiveRoots n K).Nonempty) :
    SteinbergSymbol (HeightOneSpectrum.adicAbv K v).Completion (rootsOfUnity n K) where
  toFun a b :=
    (rootsOfUnityEquivOfRingHom
        (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion) hζ).symm
      (hilbertNormResidue (primitiveRoots_finitePlaceCompletion_nonempty hζ v) a b)
  map_mul_left' a₁ a₂ b := by rw [hilbertNormResidue_mul_left, map_mul]
  map_mul_right' a b₁ b₂ := by rw [hilbertNormResidue_mul_right, map_mul]
  steinberg' a b h := by rw [hilbertNormResidue_steinberg _ a b h, map_one]

/-- On the images of elements of `Kˣ` the Steinberg symbol at a finite place is the finite
Hilbert symbol. -/
theorem finitePlaceSteinbergSymbol_algebraMap (hζ : (primitiveRoots n K).Nonempty) (a b : Kˣ) :
    finitePlaceSteinbergSymbol v hζ
        (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a)
        (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom b) =
      finiteHilbertSymbol hζ v a b :=
  rfl

/-- **Tame triviality on units.** At a finite place where `n` has absolute value one, the
Hilbert symbol is trivial on pairs of local units. -/
theorem finitePlaceSteinbergSymbol_units (hζ : (primitiveRoots n K).Nonempty)
    (hv : HeightOneSpectrum.adicAbv K v (n : K) = 1)
    {a b : (HeightOneSpectrum.adicAbv K v).Completionˣ} (ha : a ∈ finitePlaceUnits v)
    (hb : b ∈ finitePlaceUnits v) : finitePlaceSteinbergSymbol v hζ a b = 1 := by
  have ht : tameSymbol (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion) a b =
      1 :=
    tameSymbol_unitGroup_unitGroup
      (v := discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion) ⟨a, ha⟩ ⟨b, hb⟩
  rw [show finitePlaceSteinbergSymbol v hζ a b =
      (rootsOfUnityEquivOfRingHom
          (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion) hζ).symm
        (hilbertNormResidue (primitiveRoots_finitePlaceCompletion_nonempty hζ v) a b) from rfl,
    hilbertNormResidue_tame (natCast_residue_finitePlaceCompletion_ne_zero v hv)
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v) a b,
    ht, map_one, inv_one, map_one, map_one]

end Finite

section Infinite

variable {w : InfinitePlace K}

/-- **The Hilbert symbol at a real place as a Steinberg symbol** on the completion: the real
Hilbert symbol of the images under the extension of the real embedding, with values carried
back to the `n`-th roots of unity of `K`. -/
def realPlaceSteinbergSymbol (hζ : (primitiveRoots n K).Nonempty) (hw : w.IsReal) :
    SteinbergSymbol w.Completion (rootsOfUnity n K) where
  toFun a b :=
    (rootsOfUnityEquivOfRingHom (InfinitePlace.embedding_of_isReal hw) hζ).symm
      (realHilbertSymbol n (eq_one_or_eq_two_of_isReal hζ hw)
        (Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).toMonoidHom a)
        (Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).toMonoidHom b))
  map_mul_left' a₁ a₂ b := by rw [map_mul, map_mul, MonoidHom.mul_apply, map_mul]
  map_mul_right' a b₁ b₂ := by rw [map_mul, map_mul, map_mul]
  steinberg' a b h := by
    rw [(archimedeanHilbertSymbol_laws.1 n (eq_one_or_eq_two_of_isReal hζ hw)).1, map_one]
    change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion) +
      InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (b : w.Completion) = 1
    rw [← map_add, h, map_one]

omit [NumberField K] in
/-- On the images of elements of `Kˣ` the Steinberg symbol at a real place is the real-place
Hilbert symbol. -/
theorem realPlaceSteinbergSymbol_algebraMap (hζ : (primitiveRoots n K).Nonempty)
    (hw : w.IsReal) (a b : Kˣ) :
    realPlaceSteinbergSymbol hζ hw
        (Units.map (algebraMap K w.Completion).toMonoidHom a)
        (Units.map (algebraMap K w.Completion).toMonoidHom b) =
      realPlaceHilbertSymbol hζ hw a b := by
  have hc (x : Kˣ) :
      Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).toMonoidHom
          (Units.map (algebraMap K w.Completion).toMonoidHom x) =
        Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom x := by
    apply Units.ext
    change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (((WithAbs.equiv w.1).symm (x : K) : WithAbs w.1) : w.Completion) = _
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
    rfl
  change (rootsOfUnityEquivOfRingHom _ hζ).symm (realHilbertSymbol n _ _ _) = _
  rw [hc, hc]
  rfl

open Classical in
/-- **The Hilbert symbol at an infinite place as a Steinberg symbol** on the completion: the
real-place symbol at a real place, the trivial symbol at a complex place. -/
def infinitePlaceSteinbergSymbol (hζ : (primitiveRoots n K).Nonempty) (w : InfinitePlace K) :
    SteinbergSymbol w.Completion (rootsOfUnity n K) :=
  if hw : w.IsReal then realPlaceSteinbergSymbol hζ hw
  else
    { toFun := fun _ _ => 1
      map_mul_left' := fun _ _ _ => (mul_one 1).symm
      map_mul_right' := fun _ _ _ => (mul_one 1).symm
      steinberg' := fun _ _ _ => rfl }

omit [NumberField K] in
/-- On the images of elements of `Kˣ` the Steinberg symbol at an infinite place is the
infinite Hilbert symbol. -/
theorem infinitePlaceSteinbergSymbol_algebraMap (hζ : (primitiveRoots n K).Nonempty)
    (w : InfinitePlace K) (a b : Kˣ) :
    infinitePlaceSteinbergSymbol hζ w
        (Units.map (algebraMap K w.Completion).toMonoidHom a)
        (Units.map (algebraMap K w.Completion).toMonoidHom b) =
      infiniteHilbertSymbol hζ w a b := by
  by_cases hw : w.IsReal
  · rw [infinitePlaceSteinbergSymbol, dite_eq_left hw, realPlaceSteinbergSymbol_algebraMap,
      infiniteHilbertSymbol_of_isReal hζ hw]
  · rw [infinitePlaceSteinbergSymbol, dite_eq_right hw,
      infiniteHilbertSymbol_of_isComplex hζ (InfinitePlace.not_isReal_iff_isComplex.mp hw)]
    rfl

end Infinite

section Places

variable (K)

/-- The places of a number field: the finite places, as maximal ideals of the ring of
integers, and the infinite places. -/
abbrev NumberFieldPlace : Type u := HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K

/-- The completion of a number field at a place. -/
def placeCompletion : NumberFieldPlace K → Type u
  | .inl v => (HeightOneSpectrum.adicAbv K v).Completion
  | .inr w => w.Completion

instance placeCompletionField : ∀ v : NumberFieldPlace K, Field (placeCompletion K v)
  | .inl v => inferInstanceAs (Field (HeightOneSpectrum.adicAbv K v).Completion)
  | .inr w => inferInstanceAs (Field w.Completion)

instance placeCompletionAlgebra : ∀ v : NumberFieldPlace K, Algebra K (placeCompletion K v)
  | .inl v => inferInstanceAs (Algebra K (HeightOneSpectrum.adicAbv K v).Completion)
  | .inr w => inferInstanceAs (Algebra K w.Completion)

/-- The local units at a place: the units of the valuation ring at a finite place, all units
of the completion at an infinite place. -/
def placeUnits : ∀ v : NumberFieldPlace K, Subgroup (placeCompletion K v)ˣ
  | .inl v => finitePlaceUnits v
  | .inr _ => ⊤

variable {K}

/-- **The Hilbert symbols of a number field at all places**, as Steinberg symbols on the
completions with values in the `n`-th roots of unity of the number field. -/
def placeSteinbergSymbol (hζ : (primitiveRoots n K).Nonempty) :
    ∀ v : NumberFieldPlace K, SteinbergSymbol (placeCompletion K v) (rootsOfUnity n K)
  | .inl v => finitePlaceSteinbergSymbol v hζ
  | .inr w => infinitePlaceSteinbergSymbol hζ w

/-- **Almost all Hilbert symbols are trivial on the local units.** -/
theorem eventually_placeSteinbergSymbol_units (hζ : (primitiveRoots n K).Nonempty) :
    ∀ᶠ v : NumberFieldPlace K in cofinite,
      ∀ u ∈ placeUnits K v, ∀ u' ∈ placeUnits K v, placeSteinbergSymbol hζ v u u' = 1 := by
  have hn : ((n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eventually_cofinite]
  refine (((eventually_cofinite.mp (eventually_adicAbv_eq_one hn)).image Sum.inl).union
    (Set.finite_range Sum.inr)).subset ?_
  rintro (v | w) hv
  · exact Or.inl ⟨v, fun h => hv fun u hu u' hu' =>
      finitePlaceSteinbergSymbol_units v hζ h hu hu', rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- **Every element of `Kˣ` is a local unit at almost all places.** -/
theorem eventually_units_map_mem_placeUnits (a : Kˣ) :
    ∀ᶠ v : NumberFieldPlace K in cofinite,
      Units.map (algebraMap K (placeCompletion K v)).toMonoidHom a ∈ placeUnits K v := by
  rw [eventually_cofinite]
  refine ((eventually_cofinite.mp (eventually_adicAbv_eq_one a.ne_zero)).image Sum.inl).subset ?_
  rintro (v | w) hv
  · exact ⟨v, fun h => hv (units_map_algebraMap_mem_finitePlaceUnits v h), rfl⟩
  · exact (hv (Subgroup.mem_top _)).elim

/-- **Hilbert reciprocity as a product formula over all places** for the Steinberg symbols on
the completions. -/
theorem finprod_placeSteinbergSymbol (hζ : (primitiveRoots n K).Nonempty) (a b : Kˣ) :
    ∏ᶠ v : NumberFieldPlace K,
      placeSteinbergSymbol hζ v (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom a)
        (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom b) = 1 := by
  classical
  obtain ⟨hfin, hprod⟩ := numberFieldHilbertProduct hζ a b
  have hg : (fun v : NumberFieldPlace K =>
      placeSteinbergSymbol hζ v (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom a)
        (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom b)) =
      Sum.elim (fun v => finiteHilbertSymbol hζ v a b)
        (fun w => infiniteHilbertSymbol hζ w a b) := by
    funext v
    rcases v with v | w
    · exact finitePlaceSteinbergSymbol_algebraMap v hζ a b
    · exact infinitePlaceSteinbergSymbol_algebraMap hζ w a b
  have hfin' : (Function.mulSupport fun v => finiteHilbertSymbol hζ v a b).Finite := hfin
  have hsub : Function.mulSupport (Sum.elim (fun v => finiteHilbertSymbol hζ v a b)
      (fun w => infiniteHilbertSymbol hζ w a b)) ⊆
      ↑(hfin'.toFinset.disjSum (Finset.univ : Finset (InfinitePlace K))) := by
    rintro (v | w) hv
    · exact Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr (hfin'.mem_toFinset.mpr hv))
    · exact Finset.mem_coe.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ w))
  rw [hg, finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← finprod_eq_prod _ hfin', mul_comm]
  exact hprod

end Places

end Langlands.KTheory
