import Langlands.KTheory.HilbertNormResidue
import Langlands.KTheory.ArchimedeanHilbertSymbol
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Construction
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Local Hilbert symbols of a number field

Let `K` be a number field containing a primitive `n`-th root of unity. For units
`a b : Kˣ` this module constructs the local Hilbert symbols of `a` and `b` at every
place of `K`. All of them take values in the global group `rootsOfUnity n K`.

* `finiteHilbertSymbol hζ v a b`: here `v` is a finite place. Map `a` and `b` into the
  completion `(adicAbv K v).Completion` with the valuation relation and local-field
  structure of the finite-place local Artin map. Evaluate the arithmetic Hilbert
  norm-residue symbol `hilbertNormResidue` there. Then transport the value back along
  the isomorphism `rootsOfUnity n K ≃* rootsOfUnity n K_v` induced by the completion
  embedding.
* `realPlaceHilbertSymbol hζ hw a b`: here `w` is a real place. Evaluate the real
  Hilbert symbol on the images of `a` and `b` under the real embedding of `w`, and
  transport the value back in the same way. The primitive root condition forces
  `n = 1` or `n = 2` (`eq_one_or_eq_two_of_isReal`), and the value is `-1` exactly
  when `n = 2` and both embedded units are negative.
* `complexPlaceHilbertSymbol hζ w a b`: the complex Hilbert symbol transported along
  the complex embedding of `w`. It is trivial.
* `infiniteHilbertSymbol hζ w a b`: the real or complex value, according to the type
  of the infinite place `w`.

Moore, *Group extensions of p-adic and adelic linear groups* (1968), §7, p. 186
(`moore-1968-group-extensions`), identifies all local symbols with values in the
global roots of unity before stating the product formula. The arithmetic convention,
in which the first argument acts on a radical of the second, follows Milnor,
*Introduction to Algebraic K-Theory* (1971), Remarks 15.9–15.10, pp. 151–152
(`milnor-1971-introduction-algebraic-k-theory`).
-/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Langlands.ClassFieldTheory.Local.Artin

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- A primitive `n`-th root of unity maps to a primitive `n`-th root of unity under an
injective ring homomorphism. -/
theorem primitiveRoots_nonempty_of_injective {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {n : ℕ} [NeZero n] (f : R →+* S) (hf : Function.Injective f)
    (hζ : (primitiveRoots n R).Nonempty) : (primitiveRoots n S).Nonempty := by
  obtain ⟨ζ, hζ⟩ := hζ
  exact ⟨f ζ, (mem_primitiveRoots (NeZero.pos n)).mpr
    (((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective hf)⟩

/-- The isomorphism `rootsOfUnity n F ≃* rootsOfUnity n E` induced by a field
homomorphism `f : F →+* E` when `F` contains a primitive `n`-th root of unity. This is
`rootsOfUnityEquivOfPrimitiveRoots` with the ring structures of both groups taken from
the field structures. -/
def rootsOfUnityEquivOfRingHom {F E : Type*} [Field F] [Field E] {n : ℕ} [NeZero n]
    (f : F →+* E) (hζ : (primitiveRoots n F).Nonempty) :
    rootsOfUnity n F ≃* rootsOfUnity n E :=
  rootsOfUnityEquivOfPrimitiveRoots f.injective hζ

/-- `rootsOfUnityEquivOfRingHom f hζ` is given by applying `f`. -/
theorem coe_rootsOfUnityEquivOfRingHom_apply {F E : Type*} [Field F] [Field E] {n : ℕ}
    [NeZero n] (f : F →+* E) (hζ : (primitiveRoots n F).Nonempty) (η : rootsOfUnity n F) :
    ((rootsOfUnityEquivOfRingHom f hζ η : Eˣ) : E) = f (η : Fˣ) := by
  rw [rootsOfUnityEquivOfRingHom, val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe]

/-- `f` carries the preimage of a root of unity of `E` under
`rootsOfUnityEquivOfRingHom f hζ` to that root of unity. -/
theorem rootsOfUnityEquivOfRingHom_symm_apply {F E : Type*} [Field F] [Field E] {n : ℕ}
    [NeZero n] (f : F →+* E) (hζ : (primitiveRoots n F).Nonempty) (η : rootsOfUnity n E) :
    f ((rootsOfUnityEquivOfRingHom f hζ).symm η : Fˣ) = (η : Eˣ) :=
  rootsOfUnityEquivOfPrimitiveRoots_symm_apply f.injective hζ η

variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

section Finite

variable [NumberField K]

/-- The completion of `K` at a finite place contains a primitive `n`-th root of
unity whenever `K` does. -/
theorem primitiveRoots_finitePlaceCompletion_nonempty (hζ : (primitiveRoots n K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) :
    (primitiveRoots n (HeightOneSpectrum.adicAbv K v).Completion).Nonempty :=
  primitiveRoots_nonempty_of_injective _ (algebraMap K _).injective hζ

/-- The local Hilbert symbol of `a` and `b` at the finite place `v`, with values in the
global roots of unity. It is the arithmetic Hilbert norm-residue symbol of the images
of `a` and `b` in the completion of `K` at `v`, carried back to `rootsOfUnity n K` by
the inverse of the isomorphism induced by the completion embedding. -/
def finiteHilbertSymbol (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
    (a b : Kˣ) : rootsOfUnity n K :=
  (rootsOfUnityEquivOfRingHom
      (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion) hζ).symm
    (hilbertNormResidue (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a)
      (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom b))

/-- The completion embedding sends the finite Hilbert symbol to the Hilbert
norm-residue symbol of the completed units. -/
theorem algebraMap_finiteHilbertSymbol (hζ : (primitiveRoots n K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    algebraMap K (HeightOneSpectrum.adicAbv K v).Completion
        (finiteHilbertSymbol hζ v a b : Kˣ) =
      (hilbertNormResidue (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
        (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a)
      (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom b) :
          (HeightOneSpectrum.adicAbv K v).Completionˣ) := by
  rw [finiteHilbertSymbol, rootsOfUnityEquivOfRingHom_symm_apply]

/-- The finite Hilbert symbol is the only global root of unity whose image in the
completion is the Hilbert norm-residue symbol of the completed units. -/
theorem finiteHilbertSymbol_eq_iff (hζ : (primitiveRoots n K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) (η : rootsOfUnity n K) :
    finiteHilbertSymbol hζ v a b = η ↔
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion (η : Kˣ) =
        (hilbertNormResidue (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
          (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a)
      (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom b) :
            (HeightOneSpectrum.adicAbv K v).Completionˣ) := by
  rw [← algebraMap_finiteHilbertSymbol]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Subtype.ext (Units.ext ((algebraMap K _).injective h).symm)

/-- In a finite abelian extension `E` of the completion containing an `n`-th root `β`
of `b`, the image of the finite Hilbert symbol is the quotient of the arithmetic Artin
conjugate of `β` under the completed unit `a` by `β`. -/
theorem algebraMap_finiteHilbertSymbol_eq_div (hζ : (primitiveRoots n K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) {E : Type*} [Field E]
    [Algebra (HeightOneSpectrum.adicAbv K v).Completion E]
    [FiniteDimensional (HeightOneSpectrum.adicAbv K v).Completion E]
    [IsAbelianGalois (HeightOneSpectrum.adicAbv K v).Completion E] {β : E}
    (hβ : β ^ n =
      algebraMap _ E (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion (b : K))) :
    algebraMap _ E
        (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion
          (finiteHilbertSymbol hζ v a b : Kˣ)) =
      arithmeticFiniteArtin _ E
        (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a)
        β / β := by
  rw [algebraMap_finiteHilbertSymbol]
  exact algebraMap_hilbertNormResidue _ _ hβ

/-- The local Artin input of the principal idèle component of `a` at `v` is the image
of `a` in the completion used by `finiteHilbertSymbol`. -/
theorem finitePlaceLocalArtinInput_units_map_algebraMap (v : HeightOneSpectrum (𝓞 K))
    (a : Kˣ) :
    finitePlaceLocalArtinInput v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a) =
      Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a := by
  change (finitePlaceCompletionUnitsContinuousMulEquiv v).symm _ = _
  rw [ContinuousMulEquiv.symm_apply_eq]
  apply Units.ext
  change algebraMap K (v.adicCompletion K) (a : K) =
    finitePlaceCompletionRingHom v
      (((WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).symm (a : K) :
        WithAbs _) : (HeightOneSpectrum.adicAbv K v).Completion)
  rw [finitePlaceCompletionRingHom_coe, finitePlaceCompletionBaseMap_apply,
    RingEquiv.apply_symm_apply, FinitePlace.embedding_apply,
    HeightOneSpectrum.algebraMap_adicCompletion]
  rfl

end Finite

section Infinite

variable {w : InfinitePlace K}

/-- If `K` has a real place and contains a primitive `n`-th root of unity, then
`n = 1` or `n = 2`. -/
theorem eq_one_or_eq_two_of_isReal (hζ : (primitiveRoots n K).Nonempty) (hw : w.IsReal) :
    n = 1 ∨ n = 2 := by
  obtain ⟨ζ, hζ⟩ := hζ
  exact (exists_isPrimitiveRoot_real_iff n (NeZero.pos n)).mp
    ⟨InfinitePlace.embedding_of_isReal hw ζ,
      ((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective
        (InfinitePlace.embedding_of_isReal hw).injective⟩

/-- The local Hilbert symbol at a real place `w`: the real Hilbert symbol of the
images of `a` and `b` under the real embedding of `w`, carried back to
`rootsOfUnity n K`. -/
def realPlaceHilbertSymbol (hζ : (primitiveRoots n K).Nonempty) (hw : w.IsReal)
    (a b : Kˣ) : rootsOfUnity n K :=
  (rootsOfUnityEquivOfRingHom (InfinitePlace.embedding_of_isReal hw) hζ).symm
    (realHilbertSymbol n (eq_one_or_eq_two_of_isReal hζ hw)
      (Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom a)
      (Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom b))

/-- The real-place Hilbert symbol is `-1` when `n = 2` and both real images are
negative, and `1` otherwise. -/
theorem coe_realPlaceHilbertSymbol (hζ : (primitiveRoots n K).Nonempty) (hw : w.IsReal)
    (a b : Kˣ) :
    ((realPlaceHilbertSymbol hζ hw a b : Kˣ) : K) =
      if n = 2 ∧ InfinitePlace.embedding_of_isReal hw (a : K) < 0 ∧
          InfinitePlace.embedding_of_isReal hw (b : K) < 0 then -1 else 1 := by
  have hc (x : Kˣ) : ((Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom x : ℝˣ) :
      ℝ) = InfinitePlace.embedding_of_isReal hw (x : K) := rfl
  apply (InfinitePlace.embedding_of_isReal hw).injective
  rw [realPlaceHilbertSymbol, rootsOfUnityEquivOfRingHom_symm_apply,
    realHilbertSymbol_coe, hc, hc]
  split_ifs <;> simp

/-- The real-place Hilbert symbol takes the value `-1` exactly when `n = 2` and both
real images are negative. -/
theorem coe_realPlaceHilbertSymbol_eq_neg_one_iff (hζ : (primitiveRoots n K).Nonempty)
    (hw : w.IsReal) (a b : Kˣ) :
    ((realPlaceHilbertSymbol hζ hw a b : Kˣ) : K) = -1 ↔
      n = 2 ∧ InfinitePlace.embedding_of_isReal hw (a : K) < 0 ∧
        InfinitePlace.embedding_of_isReal hw (b : K) < 0 := by
  have hne : (1 : K) ≠ -1 := by
    intro h
    have h' := congrArg (InfinitePlace.embedding_of_isReal hw) h
    rw [map_one, map_neg, map_one] at h'
    norm_num at h'
  rw [coe_realPlaceHilbertSymbol]
  split
  · simp_all
  · simp_all

/-- The local Hilbert symbol at a complex place `w`: the complex Hilbert symbol of the
images of `a` and `b` under the complex embedding of `w`, carried back to
`rootsOfUnity n K`. -/
def complexPlaceHilbertSymbol (hζ : (primitiveRoots n K).Nonempty) (w : InfinitePlace K)
    (a b : Kˣ) : rootsOfUnity n K :=
  (rootsOfUnityEquivOfRingHom w.embedding hζ).symm
    (complexHilbertSymbol n (Units.map w.embedding.toMonoidHom a)
      (Units.map w.embedding.toMonoidHom b))

/-- The complex-place Hilbert symbol is trivial. -/
@[simp]
theorem complexPlaceHilbertSymbol_apply (hζ : (primitiveRoots n K).Nonempty)
    (w : InfinitePlace K) (a b : Kˣ) : complexPlaceHilbertSymbol hζ w a b = 1 := by
  rw [complexPlaceHilbertSymbol, complexHilbertSymbol_apply, map_one]

open Classical in
/-- The local Hilbert symbol at the infinite place `w`, with values in the global roots
of unity: the real-place symbol if `w` is real, and the complex-place symbol otherwise. -/
def infiniteHilbertSymbol (hζ : (primitiveRoots n K).Nonempty) (w : InfinitePlace K)
    (a b : Kˣ) : rootsOfUnity n K :=
  if hw : w.IsReal then realPlaceHilbertSymbol hζ hw a b
  else complexPlaceHilbertSymbol hζ w a b

theorem infiniteHilbertSymbol_of_isReal (hζ : (primitiveRoots n K).Nonempty) (hw : w.IsReal)
    (a b : Kˣ) : infiniteHilbertSymbol hζ w a b = realPlaceHilbertSymbol hζ hw a b := by
  simp only [infiniteHilbertSymbol, hw, dite_true]

/-- At a real place the infinite Hilbert symbol is the sign evaluation: `-1` when
`n = 2` and both real images are negative, `1` otherwise. -/
theorem coe_infiniteHilbertSymbol_of_isReal (hζ : (primitiveRoots n K).Nonempty)
    (hw : w.IsReal) (a b : Kˣ) :
    ((infiniteHilbertSymbol hζ w a b : Kˣ) : K) =
      if n = 2 ∧ InfinitePlace.embedding_of_isReal hw (a : K) < 0 ∧
          InfinitePlace.embedding_of_isReal hw (b : K) < 0 then -1 else 1 := by
  rw [infiniteHilbertSymbol_of_isReal hζ hw, coe_realPlaceHilbertSymbol]

/-- At a real place the infinite Hilbert symbol is `-1` exactly when `n = 2` and both
real images are negative. -/
theorem coe_infiniteHilbertSymbol_eq_neg_one_iff_of_isReal
    (hζ : (primitiveRoots n K).Nonempty) (hw : w.IsReal) (a b : Kˣ) :
    ((infiniteHilbertSymbol hζ w a b : Kˣ) : K) = -1 ↔
      n = 2 ∧ InfinitePlace.embedding_of_isReal hw (a : K) < 0 ∧
        InfinitePlace.embedding_of_isReal hw (b : K) < 0 := by
  rw [infiniteHilbertSymbol_of_isReal hζ hw, coe_realPlaceHilbertSymbol_eq_neg_one_iff]

/-- At a complex place the infinite Hilbert symbol is trivial. -/
theorem infiniteHilbertSymbol_of_isComplex (hζ : (primitiveRoots n K).Nonempty)
    (hw : w.IsComplex) (a b : Kˣ) : infiniteHilbertSymbol hζ w a b = 1 := by
  simp only [infiniteHilbertSymbol, InfinitePlace.not_isReal_iff_isComplex.mpr hw, dite_false,
    complexPlaceHilbertSymbol_apply]

end Infinite

end Langlands.KTheory
