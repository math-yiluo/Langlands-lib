import Langlands.Automorphic.Unramified.CyclicWeakBaseChangeComplexPlaceStatement
import Langlands.Automorphic.Unramified.WeakInductionTowerChain
import Langlands.Automorphic.Unramified.ComplexPlaceParameterNorm
import Langlands.Automorphic.ComplexPlaceParameterArithmeticTransport

/-!
# Complex-place parameters read in the coordinate of an embedding

A complex place `x` of a number field `K` is read in the coordinate of its selected embedding
`x.embedding : K →+* ℂ`. A list of complex character blocks given in the coordinate of another
embedding `τ` of the place `mk τ` is read at `mk τ` unchanged when `τ` is the selected
embedding, and conjugated otherwise (`readParameters`). With this bookkeeping the
identity-or-conjugation conventions of the following comparisons become uniform:

* the transport of `complexPlaceParameterTransport` between a complex place and a place above
  it, as in the cyclic complex-place compatibility statements;
* arithmetic pullback of isobaric data along a field isomorphism, which carries the
  parameters of every constituent by `ComplexPlaceArithmeticTransport.parameterList`;
* pullback of Hecke characters along a field isomorphism and norm pullback of Hecke
  characters.

For a prime cyclic tower `F = K₀ ⊆ ⋯ ⊆ Kₙ = K` over a totally complex base, and a unitary chain
of successive weak base changes, the third (isobaric) clause of
`CyclicWeakBaseChangeComplexPlaceTCStatement` then carries a parameter of the terminal datum
at the place of an embedding `ψ : K →+* ℂ`, given in the coordinate of `ψ`, down to the
starting datum at the place of `ψ` restricted to `F`, in the coordinate of that restriction
(`PrimeCyclicBaseChangeTower.IsobaricChain.hasComplexPlaceParameter_start`).
-/

noncomputable section

universe uK uL uM uV

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open NumberField NumberField.InfinitePlace
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.LocalFactor.Archimedean
open Langlands.Global.ArchimedeanCompactTransport
open Langlands.Automorphic.ComplexPlaceArithmeticTransport

namespace ComplexPlaceReading

section Reading

variable {K : Type uK} [Field K]

open Classical in
/-- A complex character block given in the coordinate of the embedding `τ`, read in the
selected coordinate of the place `mk τ`: unchanged when `τ` is the selected embedding of that
place, conjugated otherwise. -/
def readParameter (τ : K →+* ℂ) (d : ComplexCharacterData) : ComplexCharacterData :=
  if (mk τ).embedding = τ then d else d.conj

open Classical in
/-- A list of complex character blocks given in the coordinate of the embedding `τ`, read in
the selected coordinate of the place `mk τ`. -/
def readParameters (τ : K →+* ℂ) (ds : List ComplexCharacterData) :
    List ComplexCharacterData :=
  if (mk τ).embedding = τ then ds else ds.map ComplexCharacterData.conj

/-- Conjugation of complex character data is an involution. -/
@[simp]
theorem conj_comp_conj :
    ComplexCharacterData.conj ∘ ComplexCharacterData.conj = id :=
  funext ComplexCharacterDataLemmas.conj_conj

/-- Conjugating every block twice is the identity. -/
theorem map_conj_map_conj (ds : List ComplexCharacterData) :
    (ds.map ComplexCharacterData.conj).map ComplexCharacterData.conj = ds := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ds]
  exact List.map_congr_left fun d _ => ComplexCharacterDataLemmas.conj_conj d

/-- Reading twice in the same coordinate is the identity. -/
@[simp]
theorem readParameter_readParameter (τ : K →+* ℂ) (d : ComplexCharacterData) :
    readParameter τ (readParameter τ d) = d := by
  unfold readParameter
  split_ifs <;> simp [ComplexCharacterDataLemmas.conj_conj]

/-- Lists are read blockwise. -/
theorem readParameters_ofFn (τ : K →+* ℂ) {n : ℕ} (d : Fin n → ComplexCharacterData) :
    readParameters τ (List.ofFn d) = List.ofFn fun i => readParameter τ (d i) := by
  unfold readParameters readParameter
  split_ifs
  · rfl
  · rw [List.map_ofFn]
    rfl

/-- In the selected coordinate nothing changes. -/
theorem readParameters_of_embedding_eq (τ : K →+* ℂ) (h : (mk τ).embedding = τ)
    (ds : List ComplexCharacterData) : readParameters τ ds = ds := by
  classical
  unfold readParameters
  rw [ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The selected embedding of `mk τ` is `τ` or its conjugate. -/
theorem embedding_mk_eq_or (τ : K →+* ℂ) :
    (mk τ).embedding = τ ∨ (mk τ).embedding = ComplexEmbedding.conjugate τ := by
  rcases mk_eq_iff.mp (mk_embedding (mk τ)) with h | h
  · exact Or.inl h
  · right
    have h' := congrArg ComplexEmbedding.conjugate h
    rwa [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (mk τ).embedding) =
      (mk τ).embedding from star_star ((mk τ).embedding : K →+* ℂ)] at h'

/-- The orientation of a composite: for `f : K →+* L` and `τ : L →+* ℂ` with `τ ∘ f`
nonreal, the selected embedding of `mk τ` restricts along `f` to the selected embedding of
`mk (τ ∘ f)` exactly when the two places are read in `τ` and `τ ∘ f` with the same
orientation. -/
theorem comp_embedding_iff {L : Type uL} [Field L] (f : K →+* L) (τ : L →+* ℂ)
    (hτ : ¬ComplexEmbedding.IsReal (τ.comp f)) :
    (mk τ).embedding.comp f = (mk (τ.comp f)).embedding ↔
      ((mk τ).embedding = τ ↔ (mk (τ.comp f)).embedding = τ.comp f) := by
  have hne : ComplexEmbedding.conjugate (τ.comp f) ≠ τ.comp f := fun h =>
    hτ (ComplexEmbedding.isReal_iff.mpr h)
  have hne' : ComplexEmbedding.conjugate τ ≠ τ := fun h => by
    apply hne
    rw [← ComplexEmbedding.conjugate_comp, h]
  rcases embedding_mk_eq_or τ with h1 | h1 <;>
    rcases embedding_mk_eq_or (τ.comp f) with h2 | h2 <;> rw [h1, h2] <;>
    simp [ComplexEmbedding.conjugate_comp, hne, hne', Ne.symm hne]

end Reading

section Places

variable {F : Type uK} {E : Type uL} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E]

omit [NumberField F] [NumberField E] in
/-- The place of `E` of an embedding `τ` lies over the place of `τ` restricted to `F`. -/
theorem liesOver_mk (τ : E →+* ℂ) :
    (mk τ).LiesOver (mk (τ.comp (algebraMap F E))) :=
  Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof.liesOver_of_comap_eq (comap_mk τ (algebraMap F E))

omit [NumberField F] in
/-- For a place `w = mk τ` above the complex place `v`, the selected embedding of `w`
restricts to that of `v` exactly when `w` and `v` are read in `τ` and `τ ∘ (F → E)` with the
same orientation. -/
theorem embedding_comp_eq_iff
    (v : {v : NumberField.InfinitePlace F // v.IsComplex}) (w : InfinitePlacesAbove E v.1)
    (τ : E →+* ℂ) (hw : w.1 = mk τ) :
    w.1.embedding.comp (algebraMap F E) = v.1.embedding ↔
      ((mk τ).embedding = τ ↔
        (mk (τ.comp (algebraMap F E))).embedding = τ.comp (algebraMap F E)) := by
  have hv : v.1 = mk (τ.comp (algebraMap F E)) := by
    rw [← InfinitePlace.LiesOver.comap_eq w.1 v.1, hw, comap_mk]
  have hreal : ¬ComplexEmbedding.IsReal (τ.comp (algebraMap F E)) := by
    rw [← isComplex_mk_iff, ← hv]
    exact v.2
  rw [hw, hv]
  exact comp_embedding_iff (algebraMap F E) τ hreal

/-- Transport between a complex place `v` and a place `w = mk τ` above it, read in the
coordinates of `τ ∘ (F → E)` and of `τ`. -/
theorem complexPlaceParameterTransport_readParameters
    (v : {v : NumberField.InfinitePlace F // v.IsComplex}) (w : InfinitePlacesAbove E v.1)
    (τ : E →+* ℂ) (hw : w.1 = mk τ) (ds : List ComplexCharacterData) :
    complexPlaceParameterTransport v w (readParameters (τ.comp (algebraMap F E)) ds) =
      readParameters τ ds := by
  classical
  have key := embedding_comp_eq_iff v w τ hw
  unfold complexPlaceParameterTransport readParameters
  by_cases hA : (mk τ).embedding = τ <;>
    by_cases hB : (mk (τ.comp (algebraMap F E))).embedding = τ.comp (algebraMap F E) <;>
    simp [hA, hB, key]

end Places

section Transport

variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Arithmetic pullback of a mixed-rank cuspidal class carries its complex-place parameters
as `parameterList`. -/
theorem positiveRank_hasComplexPlaceParameter_arithmeticComap
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (e : K ≃+* L) (c : PositiveRankCuspidalClass L)
    {w : {w : NumberField.InfinitePlace L // w.IsComplex}} {ds : List ComplexCharacterData}
    (h : c.HasComplexPlaceParameter w ds) :
    (c.arithmeticComap e).HasComplexPlaceParameter (complexPlace e w)
      (parameterList e w ds) := by
  obtain ⟨n, c⟩ := c
  induction c using Quotient.inductionOn with
  | h S => exact cuspidal_hasComplexPlaceParameter_arithmeticComap e S h

/-- Arithmetic pullback of isobaric data carries the aggregate complex-place parameters as
`parameterList`. -/
theorem isobaric_hasComplexPlaceParameter_arithmeticComap
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (e : K ≃+* L) (D : IsobaricData L)
    {w : {w : NumberField.InfinitePlace L // w.IsComplex}} {ds : List ComplexCharacterData}
    (h : D.HasComplexPlaceParameter w ds) :
    (D.arithmeticComap e).HasComplexPlaceParameter (complexPlace e w)
      (parameterList e w ds) := by
  obtain ⟨b, σ, hσ, d, hd, hp⟩ := h
  refine ⟨b, fun j => (σ j).arithmeticComap e, ?_, fun j => parameterList e w (d j),
    fun j => positiveRank_hasComplexPlaceParameter_arithmeticComap e (σ j) (hd j), ?_⟩
  · rw [← hσ, IsobaricData.arithmeticComap, Multiset.map_map]
    rfl
  · rw [← parameterList_flatten_ofFn]
    exact perm_parameterList hp

omit [NumberField K] [NumberField L] in
/-- The alignment of a place `mk τ` under `e` in terms of the reading orientations. -/
theorem isAligned_iff (e : K ≃+* L) (τ : L →+* ℂ)
    (w : {w : NumberField.InfinitePlace L // w.IsComplex}) (hw : w.1 = mk τ) :
    IsAligned e w ↔ ((mk τ).embedding = τ ↔
      (mk (τ.comp e.toRingHom)).embedding = τ.comp e.toRingHom) := by
  have hc : (complexPlace e w).1 = mk (τ.comp e.toRingHom) := by
    change infinitePlaceEquiv e w.1 = _
    rw [hw]
    rfl
  have hreal : ¬ComplexEmbedding.IsReal (τ.comp e.toRingHom) := by
    rw [← isComplex_mk_iff, ← hc]
    exact (complexPlace e w).2
  unfold IsAligned
  rw [hc, hw]
  exact comp_embedding_iff e.toRingHom τ hreal

omit [NumberField K] [NumberField L] in
/-- `parameterList` in reading coordinates. -/
theorem parameterList_readParameters (e : K ≃+* L) (τ : L →+* ℂ)
    (w : {w : NumberField.InfinitePlace L // w.IsComplex}) (hw : w.1 = mk τ)
    (ds : List ComplexCharacterData) :
    parameterList e w (readParameters τ ds) = readParameters (τ.comp e.toRingHom) ds := by
  classical
  have key := isAligned_iff e τ w hw
  unfold parameterList readParameters
  by_cases hA : (mk τ).embedding = τ <;>
    by_cases hB : (mk (τ.comp (e : K →+* L))).embedding = τ.comp (e : K →+* L) <;>
    simp [hA, hB, key]

omit [NumberField K] [NumberField L] in
/-- `parameter` in reading coordinates. -/
theorem parameter_readParameter (e : K ≃+* L) (τ : L →+* ℂ)
    (w : {w : NumberField.InfinitePlace L // w.IsComplex}) (hw : w.1 = mk τ)
    (d : ComplexCharacterData) :
    parameter e w (readParameter τ d) = readParameter (τ.comp e.toRingHom) d := by
  classical
  have key := isAligned_iff e τ w hw
  unfold parameter readParameter
  by_cases hA : (mk τ).embedding = τ <;>
    by_cases hB : (mk (τ.comp (e : K →+* L))).embedding = τ.comp (e : K →+* L) <;>
    simp [hA, hB, key, ComplexCharacterDataLemmas.conj_conj]

/-- Isobaric arithmetic pullback in reading coordinates: a parameter at `mk τ` read in `τ`
gives a parameter of the pullback along `e` at `mk (τ ∘ e)` read in `τ ∘ e`. -/
theorem isobaric_hasComplexPlaceParameter_arithmeticComap_read
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (e : K ≃+* L) (D : IsobaricData L) (τ : L →+* ℂ)
    (w : {w : NumberField.InfinitePlace L // w.IsComplex}) (hw : w.1 = mk τ)
    (σ : K →+* ℂ) (hσ : σ = τ.comp e.toRingHom)
    (x : {x : NumberField.InfinitePlace K // x.IsComplex}) (hx : x.1 = mk σ)
    (ds : List ComplexCharacterData)
    (h : D.HasComplexPlaceParameter w (readParameters τ ds)) :
    (D.arithmeticComap e).HasComplexPlaceParameter x (readParameters σ ds) := by
  subst hσ
  have hxe : complexPlace e w = x := by
    apply Subtype.ext
    change infinitePlaceEquiv e w.1 = x.1
    rw [hx, hw]
    rfl
  have h1 := isobaric_hasComplexPlaceParameter_arithmeticComap e D h
  rw [hxe, parameterList_readParameters e τ w hw] at h1
  exact h1

/-- Pullback of Hecke characters along a field isomorphism in reading coordinates. -/
theorem heckeCharacter_hasComplexPlaceParameter_comap_read (e : K ≃+* L)
    {χ : HeckeCharacter L} (τ : L →+* ℂ)
    (w : {w : NumberField.InfinitePlace L // w.IsComplex}) (hw : w.1 = mk τ)
    (σ : K →+* ℂ) (hσ : σ = τ.comp e.toRingHom)
    (x : {x : NumberField.InfinitePlace K // x.IsComplex}) (hx : x.1 = mk σ)
    (d : ComplexCharacterData)
    (h : χ.HasComplexPlaceParameter w (readParameter τ d)) :
    (HeckeCharacter.comap e χ).HasComplexPlaceParameter x (readParameter σ d) := by
  subst hσ
  have hxe : complexPlace e w = x := by
    apply Subtype.ext
    change infinitePlaceEquiv e w.1 = x.1
    rw [hx, hw]
    rfl
  have h1 := hasComplexPlaceParameter_comap e h
  rw [hxe, parameter_readParameter e τ w hw] at h1
  exact h1

end Transport

section Norm

variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- Norm pullback of Hecke characters in reading coordinates: if `μ` has at the place `v` of
`τ ∘ (K → L)` the block `d` read in that coordinate, then `μ ∘ N_{L/K}` has at the place `mk τ`
the block `d` read in `τ`. -/
theorem hasComplexPlaceParameter_comp_ideleClassNorm_read {μ : HeckeCharacter K}
    (v : {v : NumberField.InfinitePlace K // v.IsComplex}) (τ : L →+* ℂ)
    (hv : v.1 = mk (τ.comp (algebraMap K L)))
    (x : {x : NumberField.InfinitePlace L // x.IsComplex}) (hx : x.1 = mk τ)
    (d : ComplexCharacterData)
    (h : μ.HasComplexPlaceParameter v (readParameter (τ.comp (algebraMap K L)) d)) :
    HeckeCharacter.HasComplexPlaceParameter (μ.comp (ideleClassNorm (K := K) (L := L))) x
      (readParameter τ d) := by
  classical
  have hlies : (mk τ).LiesOver v.1 := by
    rw [hv]
    exact liesOver_mk τ
  let w : InfinitePlacesAbove L v.1 := ⟨mk τ, hlies⟩
  have h1 := hasComplexPlaceParameter_comp_ideleClassNorm h w
  have hxw : complexPlaceAbove v w = x := Subtype.ext hx.symm
  have hp : normParameter v w (readParameter (τ.comp (algebraMap K L)) d) =
      readParameter τ d := by
    have key := embedding_comp_eq_iff v w τ rfl
    unfold normParameter readParameter
    by_cases hA : (mk τ).embedding = τ <;>
      by_cases hB : (mk (τ.comp (algebraMap K L))).embedding = τ.comp (algebraMap K L) <;>
      simp [hA, hB, key, ComplexCharacterDataLemmas.conj_conj]
  rw [hxw, hp] at h1
  exact h1

end Norm

end ComplexPlaceReading

end Langlands.Automorphic.Unramified

namespace Langlands.Automorphic.IsobaricData

open Langlands.Global

variable {K : Type uK} {L : Type uL} {M : Type uM} [Field K] [NumberField K] [Field L]
  [NumberField L] [Field M] [NumberField M] [CompactSpace (AdeleQuotient K)]
  [CompactSpace (AdeleQuotient L)] [CompactSpace (AdeleQuotient M)]

/-- Successive arithmetic pullbacks of isobaric data compose. -/
theorem arithmeticComap_arithmeticComap (e : K ≃+* L) (a : L ≃+* M) (D : IsobaricData M) :
    (D.arithmeticComap a).arithmeticComap e = D.arithmeticComap (e.trans a) := by
  unfold arithmeticComap
  rw [Multiset.map_map]
  congr 1
  funext c
  exact (PositiveRankCuspidalClass.arithmeticComap_trans e a c).symm

/-- Arithmetic pullback along the identity is the identity. -/
theorem arithmeticComap_refl (D : IsobaricData K) :
    D.arithmeticComap (RingEquiv.refl K) = D := by
  unfold arithmeticComap
  conv_rhs => rw [← Multiset.map_id D]
  congr 1
  funext c
  exact PositiveRankCuspidalClass.arithmeticComap_refl c

end Langlands.Automorphic.IsobaricData

namespace Langlands.Automorphic.Unramified

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.LocalFactor.Archimedean ComplexPlaceReading

namespace PrimeCyclicBaseChangeTower.IsobaricChain

variable {F K : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field K] [NumberField K]
  [Algebra F K] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient K)]
  {T : PrimeCyclicBaseChangeTower F K} [∀ i, CompactSpace (AdeleQuotient (T.level i))]

/-- **Descent of complex-place parameters along a chain.** Over a totally complex base, let
`D` be a unitary chain of successive weak base changes along a prime cyclic tower `T`
from `F` to `K`, starting at `DF`. If the terminal datum over `K` has at the place of
`ψ : K →+* ℂ` the list `ds` read in the coordinate of `ψ`, then `DF` has at the place of
`ψ ∘ (F → K)` the list `ds` read in the coordinate of `ψ ∘ (F → K)`. Each step applies the
isobaric clause of `CyclicWeakBaseChangeComplexPlaceTCStatement`; the ends use arithmetic
pullback along the identifications of the end levels with `F` and `K`. -/
theorem hasComplexPlaceParameter_start
    (hB7 : CyclicWeakBaseChangeComplexPlaceTCStatement.{0, 0, uV, uV})
    {D : T.IsobaricChain} (hU : D.IsUnitary) (hD : D.IsSuccessiveWeakBaseChange.{0, 0, uV, uV})
    {DF : IsobaricData F} (h0 : D.StartsAt DF) (ψ : K →+* ℂ)
    (u : {u : NumberField.InfinitePlace K // u.IsComplex})
    (hu : u.1 = NumberField.InfinitePlace.mk ψ)
    (v : {v : NumberField.InfinitePlace F // v.IsComplex})
    (hv : v.1 = NumberField.InfinitePlace.mk (ψ.comp (algebraMap F K)))
    (ds : List ComplexCharacterData)
    (htop : D.terminal.HasComplexPlaceParameter u (readParameters ψ ds)) :
    DF.HasComplexPlaceParameter v (readParameters (ψ.comp (algebraMap F K)) ds) := by
  classical
  let τ : ∀ i, T.level i →+* ℂ := fun i => ψ.comp (algebraMap (T.level i) K)
  have hTC : ∀ i, IsTotallyComplex (T.level i) := fun i => isTotallyComplex_of_algebra F _
  let x : ∀ i, {x : NumberField.InfinitePlace (T.level i) // x.IsComplex} := fun i =>
    ⟨NumberField.InfinitePlace.mk (τ i), (hTC i).isComplex _⟩
  have hP : ∀ i, (D i).HasComplexPlaceParameter (x i) (readParameters (τ i) ds) := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      have h := isobaric_hasComplexPlaceParameter_arithmeticComap_read
        T.topEquiv.toRingEquiv D.terminal ψ u hu (τ (Fin.last T.length))
        (RingHom.ext fun _ => rfl) (x (Fin.last T.length)) rfl ds htop
      have he : D.terminal.arithmeticComap T.topEquiv.toRingEquiv = D (Fin.last T.length) := by
        rw [terminal, IsobaricData.arithmeticComap_arithmeticComap]
        have : T.topEquiv.toRingEquiv.trans T.topEquiv.symm.toRingEquiv =
            RingEquiv.refl _ := by
          ext y
          simp
        rw [this, IsobaricData.arithmeticComap_refl]
      rw [he] at h
      exact h
    | cast i ih =>
      let := T.stepAlgebra i
      have := hTC i.castSucc
      obtain ⟨hG, hC, hp⟩ := T.primeCyclic_step i
      have hB := (hB7 (T.level i.castSucc) (T.level i.succ) hp).2.2 (D i.castSucc) (D i.succ)
        (hU _) (hU _) (hD i)
      have hτ : (τ i.succ).comp (algebraMap (T.level i.castSucc) (T.level i.succ)) =
          τ i.castSucc := RingHom.ext fun _ => rfl
      have hlies : (x i.succ).1.LiesOver (x i.castSucc).1 := by
        have h := liesOver_mk (F := T.level i.castSucc) (τ i.succ)
        rw [hτ] at h
        exact h
      let w : InfinitePlacesAbove (T.level i.succ) (x i.castSucc).1 := ⟨(x i.succ).1, hlies⟩
      have htr :=
        complexPlaceParameterTransport_readParameters (x i.castSucc) w (τ i.succ) rfl ds
      rw [hτ] at htr
      refine (hB (x i.castSucc) w (readParameters (τ i.castSucc) ds)).mpr ?_
      exact (congrArg (fun l => (D i.succ).HasComplexPlaceParameter
        (complexPlaceAbove (x i.castSucc) w) l) htr).mpr ih
  have h := isobaric_hasComplexPlaceParameter_arithmeticComap_read
    T.bottomEquiv.symm.toRingEquiv (D 0) (τ 0) (x 0) rfl (ψ.comp (algebraMap F K)) ?_ v hv ds
    (hP 0)
  · rw [h0, IsobaricData.arithmeticComap_arithmeticComap] at h
    have : T.bottomEquiv.symm.toRingEquiv.trans T.bottomEquiv.toRingEquiv =
        RingEquiv.refl _ := by
      ext y
      simp
    rw [this, IsobaricData.arithmeticComap_refl] at h
    exact h
  · ext y
    change ψ (algebraMap F K y) = ψ (algebraMap (T.level 0) K (T.bottomEquiv.symm y))
    rw [← T.algebraMap_bottomEquiv, AlgEquiv.apply_symm_apply]

end PrimeCyclicBaseChangeTower.IsobaricChain

end Langlands.Automorphic.Unramified
