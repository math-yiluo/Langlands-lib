import Langlands.Global.Arithmetic.HarrisProposition48ChildComplexParametersStatement
import Langlands.Combinatorics.SingletonLists
import Langlands.Automorphic.Unramified.ComplexPlaceTowerDescent
import Langlands.Automorphic.Unramified.UniquePlaceCyclicTower
import Langlands.Automorphic.Unramified.InductionBaseChangeHeckeFamily
import Langlands.Automorphic.CuspidalArithmeticSpectralTransportProof
import Langlands.Automorphic.ComplexPlaceParameterHeckeTwist
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters

/-!
# The induced complex-place parameters of a one-place child in Harris's Proposition 4.8

Proof of `Proposition48AuxiliaryChildComplexParametersStatement`. Let `S` be an actual cuspidal
realization over `E` with unitary central character weakly inducing `ξ` from `E'`, and `L` the
normal closure of `E'/E`. Since `L` has a unique place over the auxiliary place, `Gal(L/E)` is
solvable and `L/E` has a prime cyclic tower. The one-constituent datum of `S` starts a unitary
chain of successive weak base changes along it, ending at the Hecke family of the conjugates
`ξ ∘ N_{L/E'} ∘ ρ i` for right coset representatives `ρ i` of `Gal(L/E')` in `Gal(L/E)`. At
a complex place `v` of `E`, choose an embedding `ψ : L →+* ℂ` extending the selected embedding
of `v`. The Hecke-family endpoint gives the terminal parameter at the place of `ψ`; the
isobaric clause of the cyclic complex-place compatibility carries it down the tower. In the
coordinate of `ψ`, the conjugate characters have the parameters of `ξ` at the places of `E'`
of the embeddings `ψ ∘ (ρ i)⁻¹ |_{E'}`, which enumerate the places of `E'` above `v`.
-/

noncomputable section

universe u uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField NumberField.InfinitePlace
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.Global.AdelicFunctoriality
open Langlands.LocalFactor.Archimedean Langlands.Automorphic.Unramified.ComplexPlaceReading

section Embeddings

variable {E E' L : Type u} [Field E] [Field E'] [Field L] [Algebra E E'] [Algebra E L]
  [Algebra E' L] [IsScalarTower E E' L]

/-- An automorphism of `L/E` fixing the image of `E'` comes from `Gal(L/E')`. -/
theorem mem_range_restrictScalarsHom_of_forall (g : L ≃ₐ[E] L)
    (hg : ∀ x : E', g (algebraMap E' L x) = algebraMap E' L x) :
    g ∈ (AlgEquiv.restrictScalarsHom E : (L ≃ₐ[E'] L) →* (L ≃ₐ[E] L)).range :=
  ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv) hg, AlgEquiv.ext fun _ => rfl⟩

/-- If `L/E` is normal, every embedding `τ : E' →+* ℂ` agreeing on `E` with an embedding
`ψ : L →+* ℂ` is `ψ ∘ g` on `E'` for some `g ∈ Gal(L/E)`. -/
theorem exists_algEquiv_apply_algebraMap [Normal E L] [FiniteDimensional E E']
    (ψ : L →+* ℂ) (τ : E' →+* ℂ)
    (h : τ.comp (algebraMap E E') = ψ.comp (algebraMap E L)) :
    ∃ g : L ≃ₐ[E] L, ∀ x : E', ψ (g (algebraMap E' L x)) = τ x := by
  have hmem : ∀ x : E', ∃ y : L, ψ y = τ x := by
    intro x
    have hint : IsIntegral E x := IsIntegral.of_finite E x
    have hsplit := Normal.splits (inferInstance : Normal E L) (algebraMap E' L x)
    rw [minpoly.algebraMap_eq (algebraMap E' L).injective] at hsplit
    have hne : (minpoly E x).map (algebraMap E L) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hint)
    have hroot : (((minpoly E x).map (algebraMap E L)).map ψ).IsRoot (τ x) := by
      rw [Polynomial.map_map, ← h, ← Polynomial.map_map, Polynomial.IsRoot.def,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_map,
        ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    exact hsplit.mem_range_of_isRoot hne hroot
  choose f hf using hmem
  have hinj := ψ.injective
  let φ : E' →ₐ[E] L :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hf, map_add, map_add, hf, hf])
      commutes' := fun a => hinj (by rw [hf]; exact RingHom.congr_fun h a) }
  refine ⟨AlgEquiv.ofBijective (φ.liftNormal L) (AlgHom.normal_bijective E L L _), fun x => ?_⟩
  rw [AlgEquiv.ofBijective_apply, AlgHom.liftNormal_commutes]
  exact hf x

/-- The embedding `ψ ∘ (ρ i)⁻¹` of `L`, restricted to `E'`. -/
def cosetEmbedding (ψ : L →+* ℂ) {ι : Type*} (ρ : ι → L ≃ₐ[E] L) (i : ι) : E' →+* ℂ :=
  (ψ.comp (ρ i).toRingEquiv.symm.toRingHom).comp (algebraMap E' L)

/-- The coset embeddings all restrict to `ψ` on `E`. -/
theorem cosetEmbedding_comp (ψ : L →+* ℂ) {ι : Type*} (ρ : ι → L ≃ₐ[E] L) (i : ι) :
    (cosetEmbedding ψ ρ i).comp (algebraMap E E') = ψ.comp (algebraMap E L) := by
  ext a
  change ψ ((ρ i).symm (algebraMap E' L (algebraMap E E' a))) = ψ (algebraMap E L a)
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

/-- Different right coset representatives give different embeddings of `E'`. -/
theorem cosetEmbedding_injective {ι : Type*} {ρ : ι → L ≃ₐ[E] L} (hρ : IsRightCosetFamily E' ρ)
    (ψ : L →+* ℂ) : Function.Injective (cosetEmbedding (E' := E') ψ ρ) := by
  intro i j h
  have hfix : ∀ x : E', (ρ j * (ρ i)⁻¹) (algebraMap E' L x) = algebraMap E' L x := by
    intro x
    have hx : (ρ i).symm (algebraMap E' L x) = (ρ j).symm (algebraMap E' L x) :=
      ψ.injective (RingHom.congr_fun h x)
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, hx, AlgEquiv.apply_symm_apply]
  obtain ⟨k, -, hk⟩ := hρ (ρ j)
  have hi := hk i (mem_range_restrictScalarsHom_of_forall _ hfix)
  have hj := hk j (by
    change ρ j * (ρ j)⁻¹ ∈ _
    rw [mul_inv_cancel]
    exact one_mem _)
  rw [hi, hj]

/-- If `L/E` is normal, every embedding of `E'` agreeing with `ψ` on `E` is a coset
embedding. -/
theorem exists_cosetEmbedding_eq [Normal E L] [FiniteDimensional E E'] {ι : Type*}
    {ρ : ι → L ≃ₐ[E] L} (hρ : IsRightCosetFamily E' ρ) (ψ : L →+* ℂ) (τ : E' →+* ℂ)
    (hτ : τ.comp (algebraMap E E') = ψ.comp (algebraMap E L)) :
    ∃ i, cosetEmbedding ψ ρ i = τ := by
  obtain ⟨g, hg⟩ := exists_algEquiv_apply_algebraMap ψ τ hτ
  obtain ⟨i, ⟨h, hh⟩, -⟩ := hρ g⁻¹
  refine ⟨i, RingHom.ext fun x => ?_⟩
  have h1 : (ρ i)⁻¹ = g * AlgEquiv.restrictScalarsHom E h := by
    rw [hh, mul_inv_cancel_left]
  have h2 : (ρ i).symm (algebraMap E' L x) = g (algebraMap E' L x) := by
    have := congrArg (fun f : L ≃ₐ[E] L => f (algebraMap E' L x)) h1
    simp only [AlgEquiv.aut_inv, AlgEquiv.mul_apply] at this
    rw [this]
    exact congrArg g (h.commutes x)
  change ψ ((ρ i).symm (algebraMap E' L x)) = τ x
  rw [h2, hg]

end Embeddings

section Places

variable {E E' L : Type u} [Field E] [Field E'] [Field L] [NumberField E] [NumberField E']
  [NumberField L] [Algebra E E'] [Algebra E L] [Algebra E' L] [IsScalarTower E E' L]

/-- The place of `E'` of a coset embedding, above the complex place `v` of `E` whose selected
embedding is `ψ` on `E`. -/
def cosetPlace (v : {v : NumberField.InfinitePlace E // v.IsComplex}) (ψ : L →+* ℂ)
    (hψ : ψ.comp (algebraMap E L) = v.1.embedding) {ι : Type*} (ρ : ι → L ≃ₐ[E] L) (i : ι) :
    InfinitePlacesAbove E' v.1 :=
  ⟨mk (cosetEmbedding ψ ρ i), by
    apply Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof.liesOver_of_comap_eq
    rw [comap_mk, cosetEmbedding_comp, hψ, mk_embedding]⟩

omit [NumberField L] in
/-- Right coset representatives enumerate the places of `E'` above a complex place `v` of
`E`, through the coset embeddings `ψ ∘ (ρ i)⁻¹ |_{E'}`. -/
theorem cosetPlace_bijective [Normal E L] {ι : Type*} {ρ : ι → L ≃ₐ[E] L}
    (hρ : IsRightCosetFamily E' ρ) (v : {v : NumberField.InfinitePlace E // v.IsComplex})
    (ψ : L →+* ℂ) (hψ : ψ.comp (algebraMap E L) = v.1.embedding) :
    Function.Bijective (cosetPlace (E' := E') v ψ hψ ρ) := by
  have hreal : ¬ComplexEmbedding.IsReal v.1.embedding := isComplex_iff.mp v.2
  constructor
  · intro i j h
    have h' : mk (cosetEmbedding (E' := E') ψ ρ i) = mk (cosetEmbedding ψ ρ j) :=
      congrArg Subtype.val h
    apply cosetEmbedding_injective hρ ψ
    rcases mk_eq_iff.mp h' with h'' | h''
    · exact h''
    · exfalso
      apply hreal
      rw [ComplexEmbedding.isReal_iff]
      have := congrArg (fun φ : E' →+* ℂ => φ.comp (algebraMap E E')) h''
      simp only [ComplexEmbedding.conjugate_comp, cosetEmbedding_comp, hψ] at this
      exact this
  · intro w
    obtain ⟨τ, hτw, hτ⟩ : ∃ τ : E' →+* ℂ, mk τ = w.1 ∧
        τ.comp (algebraMap E E') = v.1.embedding := by
      rcases InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq w.1 v.1
        with h | h
      · exact ⟨w.1.embedding, w.1.mk_embedding, h⟩
      · exact ⟨ComplexEmbedding.conjugate w.1.embedding,
          (mk_conjugate_eq _).trans w.1.mk_embedding, h⟩
    obtain ⟨i, hi⟩ := exists_cosetEmbedding_eq hρ ψ τ (hτ.trans hψ.symm)
    exact ⟨i, Subtype.ext ((congrArg mk hi).trans hτw)⟩

end Places

/-- **The induced complex-place parameters of a one-place child** (the complex-place part of
Harris (1998), Proposition 4.8). Under prime isobaric base change, its complex-place
compatibility, the Hecke-family endpoint and Euler constituent recovery, all over totally
complex fields, an actual cuspidal realization over `E` with unitary central character that
weakly induces `ξ` has, at every complex place of `E`, the parameters of the representation
induced from `ξ`. -/
theorem proposition48AuxiliaryChildComplexParameters :
    Proposition48AuxiliaryChildComplexParametersStatement.{uF, uV} := by
  intro hBC hB7 hEnd hEuler R b hR r S hS hind
  obtain ⟨-, -, -, hnormal, -, -, hunique, -⟩ := hR
  let : IsNormalClosure R.E R.E' R.L := hnormal
  have : Normal R.E R.L := IsNormalClosure.normal (K := R.E')
  have : IsGalois R.E R.L := ⟨⟩
  have : Group.IsSolvable (R.L ≃ₐ[R.E] R.L) :=
    isSolvable_of_hasUniquePlaceAbove R.Ps.v hunique
  obtain ⟨Tw⟩ := PrimeCyclicBaseChangeTower.nonempty_of_isSolvable R.E R.L
  have : CompactSpace (AdeleQuotient R.L) := compactSpace_adeleQuotient R.L
  have : ∀ i, CompactSpace (AdeleQuotient (Tw.level i)) := fun i => compactSpace_adeleQuotient _
  have : IsTotallyComplex R.L := isTotallyComplex_of_algebra R.E R.L
  obtain ⟨ρ, hρ⟩ := exists_isRightCosetFamily (K := R.E) (L := R.L) (M := R.E') (r + 1)
    hind.rank_eq
  obtain ⟨Dc, hU, hDs, hD0, hEnds⟩ := Tw.exists_isobaricChain_endsAtHeckeFamily
    Langlands.Automorphic.cuspidalArithmeticSpectralTransport.{0, 0, uV}
    (fun i DF hDF => Tw.exists_weakBaseChange_step_of_isTotallyComplex hBC i DF hDF)
    S hS R.ξ hind ρ hρ
  intro v
  -- an embedding of `L` extending the selected embedding of `v`
  let ψ : R.L →+* ℂ := ComplexEmbedding.lift R.L v.1.embedding
  have hψ : ψ.comp (algebraMap R.E R.L) = v.1.embedding :=
    ComplexEmbedding.lift_comp_algebraMap R.L v.1.embedding
  have hψE : (mk (ψ.comp (algebraMap R.E R.L))).embedding = ψ.comp (algebraMap R.E R.L) := by
    rw [hψ, mk_embedding]
  let en : Fin (r + 1) → InfinitePlacesAbove R.E' v.1 := cosetPlace v ψ hψ ρ
  let e : Fin (r + 1) ≃ InfinitePlacesAbove R.E' v.1 :=
    Equiv.ofBijective en (cosetPlace_bijective hρ v ψ hψ)
  -- the parameters of `ξ` above `v`
  let dξ : InfinitePlacesAbove R.E' v.1 → ComplexCharacterData := fun w =>
    (ComplexPlaceHeckeTwist.exists_hasComplexPlaceParameter R.ξ (complexPlaceAbove v w)).choose
  have hdξ : ∀ w, R.ξ.HasComplexPlaceParameter (complexPlaceAbove v w) (dξ w) := fun w =>
    (ComplexPlaceHeckeTwist.exists_hasComplexPlaceParameter R.ξ (complexPlaceAbove v w)).choose_spec
  -- the same parameters in the coordinates of the coset embeddings
  let Z : Fin (r + 1) → ComplexCharacterData := fun i =>
    readParameter (cosetEmbedding (E' := R.E') ψ ρ i) (dξ (en i))
  let uψ : {u : NumberField.InfinitePlace R.L // u.IsComplex} :=
    ⟨mk ψ, IsTotallyComplex.isComplex _⟩
  have hμ : ∀ i, (WeakInduction.conjugateNormFamily R.ξ ρ i).HasComplexPlaceParameter uψ
      (readParameter ψ (Z i)) := by
    intro i
    let τ' : R.L →+* ℂ := ψ.comp (ρ i).toRingEquiv.symm.toRingHom
    have hξi : R.ξ.HasComplexPlaceParameter (complexPlaceAbove v (en i))
        (readParameter (τ'.comp (algebraMap R.E' R.L)) (Z i)) := by
      change R.ξ.HasComplexPlaceParameter (complexPlaceAbove v (en i))
        (readParameter (cosetEmbedding (E' := R.E') ψ ρ i)
          (readParameter (cosetEmbedding (E' := R.E') ψ ρ i) (dξ (en i))))
      rw [readParameter_readParameter]
      exact hdξ (en i)
    have hnorm := hasComplexPlaceParameter_comp_ideleClassNorm_read
      (complexPlaceAbove v (en i)) τ' rfl ⟨mk τ', IsTotallyComplex.isComplex _⟩ rfl (Z i) hξi
    exact heckeCharacter_hasComplexPlaceParameter_comap_read (ρ i).toRingEquiv τ'
      ⟨mk τ', IsTotallyComplex.isComplex _⟩ rfl ψ
      (RingHom.ext fun x => by simp [τ']) uψ rfl (Z i) hnorm
  have hfam : HeckeCharacter.FamilyHasComplexPlaceParameter
      (WeakInduction.conjugateNormFamily R.ξ ρ) uψ (readParameters ψ (List.ofFn Z)) :=
    ⟨fun i => readParameter ψ (Z i), hμ, by rw [readParameters_ofFn]⟩
  have htop := (hEnd hEuler R.L (r + 1) Dc.terminal _ hEnds uψ _).mpr hfam
  have hbot := PrimeCyclicBaseChangeTower.IsobaricChain.hasComplexPlaceParameter_start hB7 hU
    hDs hD0 ψ uψ rfl v (by rw [hψ, mk_embedding]) (List.ofFn Z) htop
  rw [readParameters_of_embedding_eq _ hψE] at hbot
  obtain ⟨ds', hds', hperm⟩ :=
    (IsobaricData.hasComplexPlaceParameter_ofCuspidal _ v _).mp hbot
  refine ⟨ds', hds', r + 1, e, dξ, hdξ, ?_⟩
  have hsum : complexPlaceLanglandsSum v e (fun w => [dξ w]) = List.ofFn Z := by
    unfold complexPlaceLanglandsSum
    rw [← List.flatten_ofFn_singleton Z]
    congr 1
    congr 1
    funext i
    have htr := complexPlaceParameterTransport_readParameters v (en i)
      (cosetEmbedding (E' := R.E') ψ ρ i) rfl [dξ (en i)]
    rw [cosetEmbedding_comp, readParameters_of_embedding_eq _ hψE] at htr
    change complexPlaceParameterTransport v (en i) [dξ (en i)] = [Z i]
    rw [htr]
    change readParameters (cosetEmbedding (E' := R.E') ψ ρ i) [dξ (en i)] =
      [readParameter (cosetEmbedding (E' := R.E') ψ ρ i) (dξ (en i))]
    unfold readParameters readParameter
    split_ifs <;> rfl
  rw [hsum]
  exact hperm.symm

end Langlands.Global.Harris
