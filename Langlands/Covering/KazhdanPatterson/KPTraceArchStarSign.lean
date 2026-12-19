import Langlands.Covering.KazhdanPatterson.KPTraceRealRootSign
import Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison

/-! # Spectral formula for the archimedean factors of the reciprocal star family -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.Polynomial KTheory NumberField JacquetLanglands
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical ComplexConjugate
open private kpStarSecondEntry_of_split map_kpStarSecondEntry
  exists_diagonalUnits_with_nonzero_sums map_kpRootSumDiscriminant
  from Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {r n : ℕ}

section Roots

variable [Algebra K ℂ] {v : InfinitePlace K}

private def conjugateOver (hv : v.IsReal) (hφ : algebraMap K ℂ = v.embedding)
    (τ : L →ₐ[K] ℂ) : L →ₐ[K] ℂ where
  toRingHom := ComplexEmbedding.conjugate τ.toRingHom
  commutes' x := by
    change conj (τ (algebraMap K L x)) = _
    rw [τ.commutes, hφ]
    exact DFunLike.congr_fun (InfinitePlace.conjugate_embedding_eq_of_isReal hv) x

omit [NumberField K] [NumberField L] in
private theorem root_homs (b : PowerBasis K L) (z : Fin r → ℂ)
    (hz : Function.Injective z) (hχ : (minpoly K b.gen).map (algebraMap K ℂ) =
      ∏ i, (X - C (z i))) :
    ∃ τ : Fin r ≃ (L →ₐ[K] ℂ), ∀ i, τ i b.gen = z i := by
  have he (y : ℂ) : aeval y (minpoly K b.gen) = 0 ↔ ∃ i, y = z i := by
    rw [aeval_def, eval₂_eq_eval_map, hχ, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  let f (i : Fin r) := b.lift (z i) ((he _).mpr ⟨i, rfl⟩)
  have hf (i) : f i b.gen = z i := b.lift_gen _ _
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      exact hz (by rw [← hf, ← hf, h])
    · intro τ
      have h : aeval (τ b.gen) (minpoly K b.gen) = 0 := by
        rw [aeval_algHom_apply, minpoly.aeval, map_zero]
      obtain ⟨i, hi⟩ := (he _).mp h
      exact ⟨i, b.algHom_ext ((hf _).trans hi.symm)⟩
  exact ⟨Equiv.ofBijective f hb, hf⟩

omit [NumberField K] [NumberField L] in
private theorem conjugate_indices (hv : v.IsReal) (hφ : algebraMap K ℂ = v.embedding)
    (b : PowerBasis K L) (z : Fin r → ℂ) (hz : Function.Injective z)
    (τ : Fin r ≃ (L →ₐ[K] ℂ)) (hτ : ∀ i, τ i b.gen = z i) :
    ∃ c : Fin r → Fin r, Function.Involutive c ∧ ∀ i, z (c i) = conj (z i) := by
  let c (i : Fin r) := τ.symm (conjugateOver hv hφ (τ i))
  have hc (i) : z (c i) = conj (z i) := by
    rw [← hτ, ← hτ, show τ (c i) = _ from τ.apply_symm_apply _]
    rfl
  exact ⟨c, fun i => hz (by rw [hc, hc, starRingEnd_self_apply]), hc⟩

omit [NumberField K] in
private theorem real_root_product (hv : v.IsReal) (hφ : algebraMap K ℂ = v.embedding)
    (b : PowerBasis K L) (z : Fin r → ℂ) (τ : Fin r ≃ (L →ₐ[K] ℂ))
    (hτ : ∀ i, τ i b.gen = z i) (d : L) :
    (∏ i with (z i).im = 0 ∧ (z i).re < 0, kpTraceRealSign (τ i d).re) =
      ∏ w : InfinitePlace L with w.comap (algebraMap K L) = v ∧
        w.IsReal ∧ (w.embedding b.gen).re < 0, kpTraceRealSign (w.embedding d).re := by
  let w (i) := InfinitePlace.mk (τ i).toRingHom
  have hw (i) : (w i).comap (algebraMap K L) = v := by
    have e : (τ i).toRingHom.comp (algebraMap K L) = v.embedding := by
      rw [← hφ]
      exact RingHom.ext (τ i).commutes
    unfold w
    rw [InfinitePlace.comap_mk, e, InfinitePlace.mk_embedding]
  have hr (i) (hi : (z i).im = 0) : ComplexEmbedding.IsReal (τ i).toRingHom := by
    have e : conjugateOver hv hφ (τ i) = τ i := by
      apply b.algHom_ext
      change conj (τ i b.gen) = τ i b.gen
      rw [hτ, Complex.conj_eq_iff_im]
      exact hi
    exact ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom e)
  have he (i) (hi : (z i).im = 0) : (w i).embedding = (τ i).toRingHom :=
    InfinitePlace.embedding_mk_eq_of_isReal (hr _ hi)
  apply Finset.prod_bij (fun i _ => w i)
  · intro i hi
    obtain ⟨hi, hneg⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw i,
      InfinitePlace.isReal_mk_iff.mpr (hr _ hi), ?_⟩
    rw [he _ hi]
    change (τ i b.gen).re < 0
    rwa [hτ]
  · intro i hi j hj h
    have e := congrArg InfinitePlace.embedding h
    rw [he _ (Finset.mem_filter.mp hi).2.1, he _ (Finset.mem_filter.mp hj).2.1] at e
    exact τ.injective (AlgHom.ext fun x => DFunLike.congr_fun e x)
  · intro u hu
    obtain ⟨hu, hur, hneg⟩ := (Finset.mem_filter.mp hu).2
    have eu : u.embedding.comp (algebraMap K L) = algebraMap K ℂ := by
      rw [← InfinitePlace.comap_embedding_of_isReal _ (hu.symm ▸ hv), hu, hφ]
    let f : L →ₐ[K] ℂ := { u.embedding with commutes' := DFunLike.congr_fun eu }
    obtain ⟨i, hi⟩ := τ.surjective f
    have e : z i = u.embedding b.gen := by rw [← hτ, hi]; rfl
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [e, ← Complex.conj_eq_iff_im]
      exact ⟨DFunLike.congr_fun (InfinitePlace.conjugate_embedding_eq_of_isReal hur) _, hneg⟩
    · unfold w
      rw [hi]
      exact InfinitePlace.mk_embedding u
  · intro i hi
    rw [he _ (Finset.mem_filter.mp hi).2.1]
    rfl

end Roots

/-- Over a real place the reciprocal field sign is the sign of the
unordered pairs of eigenvalues in any complex diagonalization. -/
theorem kpTraceFieldSign_real_diagonal (x : GeneralLinear r K) (b : PowerBasis K L)
    (a d : Lˣ) (R : Kˣ) (hχ : x.val.charpoly = minpoly K b.gen)
    (ha : b.gen = (a : L)) (hd : kpStarSecondEntry r (minpoly K b.gen) b.gen = (d : L))
    (hR : kpRootSumDiscriminant x.val = (R : K)) {v : InfinitePlace K} (hv : v.IsReal)
    (h : GeneralLinear r ℂ) (z : Fin r → ℂˣ)
    (hz : h⁻¹ * Matrix.GeneralLinearGroup.map v.embedding x * h = diagonalUnits z) :
    kpTraceFieldSign a d R (.inr v) = kpTraceRealRootSign (fun i => (z i : ℂ)) := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  have hφ : algebraMap K ℂ = v.embedding := rfl
  have hs : (minpoly K b.gen).map (algebraMap K ℂ) = ∏ i, (X - C (z i : ℂ)) := by
    rw [← hχ, hφ, ← Matrix.charpoly_map]
    change (Matrix.GeneralLinearGroup.map v.embedding x).val.charpoly = _
    rw [← BaseChange.charpoly_conj h, hz, diagonalUnits_val, Matrix.charpoly_diagonal]
  have hinj : Function.Injective (fun i => (z i : ℂ)) := by
    have hsep : ((minpoly K b.gen).map (algebraMap K ℂ)).Separable :=
      (minpoly.irreducible b.isIntegral_gen).separable.map
    rwa [hs, separable_prod_X_sub_C_iff] at hsep
  have hp : v.embedding R = ∏ p : KPIndexPair r, ((z p.val.1 : ℂ) + z p.val.2) := by
    rw [← hR, map_kpRootSumDiscriminant]
    change kpRootSumDiscriminant (Matrix.GeneralLinearGroup.map v.embedding x).val = _
    rw [← kpRootSumDiscriminant_conj h, hz, diagonalUnits_val, kpRootSumDiscriminant_diagonal]
  have hn : ∀ i j, i ≠ j → (z i : ℂ) + z j ≠ 0 := by
    have hne : v.embedding R ≠ 0 := (_root_.map_ne_zero v.embedding).mpr R.ne_zero
    rw [hp] at hne
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact Finset.prod_ne_zero_iff.mp hne ⟨(i,j), hij⟩ (Finset.mem_univ _)
    · rw [add_comm]
      exact Finset.prod_ne_zero_iff.mp hne ⟨(j,i), hij⟩ (Finset.mem_univ _)
  obtain ⟨τ, hτ⟩ := root_homs b _ hinj hs
  obtain ⟨c, hc, hconj⟩ := conjugate_indices hv hφ b _ hinj τ hτ
  rw [kpTraceFieldSign_real _ _ _ hv, ← ha, ← real_root_product hv hφ b _ τ hτ, hp,
    ← kpTraceRealRootSign_eq c hc _ hinj hconj hn]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← hd, map_kpStarSecondEntry, hτ, kpStarSecondEntry_of_split _ z hs]

variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)

/-- Archimedean coefficient in the even-degree star family for an enumeration
of the eigenvalues over the chosen embedding. -/
def kpTraceArchStarSign (he : Even n) (v : InfinitePlace K) (z : Fin r → ℂˣ) :
    rootsOfUnity n K :=
  if v.IsReal then kpSignRootOfUnity he (kpTraceRealRootSign fun i => (z i : ℂ)) else 1

theorem kpTraceStarFamily_of_elliptic_even (he : Even n) (x : GeneralLinear r K)
    (hx : IsRegularElliptic (x ^ n)) :
    ∃ u : NumberFieldPlace K → rootsOfUnity n K, kpTraceStarFamily C x u ∧
      ∀ (v : InfinitePlace K) (h : GeneralLinear r ℂ) (z : Fin r → ℂˣ),
        h⁻¹ * Matrix.GeneralLinearGroup.map v.embedding x * h = diagonalUnits z →
        u (.inr v) = kpTraceArchStarSign he v z := by
  have hi := (kpTrace_elliptic_of_commute hx (kpRegular_of_regular_pow hx.1)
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
  have ed : kpStarSecondEntry r (minpoly K b.gen) b.gen = (d : L) := by rw [← hχ]; rfl
  refine ⟨_, kpTraceStarFamily_of_even C he x b a d R hχ rfl ed rfl, ?_⟩
  intro v h z hz
  unfold kpTraceArchStarSign
  split
  · rw [kpTraceFieldSign_real_diagonal x b a d R hχ rfl ed rfl ‹_› h z hz]
  · rw [kpTraceFieldSign_complex _ _ _ (InfinitePlace.not_isReal_iff_isComplex.mp ‹_›), map_one]

set_option quotPrecheck false
attribute [local instance] trivialCoefficientAction
local notation "V" => KTheory.NumberFieldPlace K
local notation "D" => C.datum

/-- For even degree, it suffices to match at each infinite place with the
explicit spectral sign from a complex diagonalization. -/
theorem kpTraceInfiniteMatch.of_even (he : Even n)
    (f : ∀ w : V, GeneralLinear r (placeCompletion K w) → ℂ)
    (u : ∀ w : V, ((D).localCocycle w).Extension → ℂ)
    (hm : ∀ x : GeneralLinear r K, IsRegularElliptic (x ^ n) →
      ∀ (v : InfinitePlace K) (h : GeneralLinear r ℂ) (z : Fin r → ℂˣ),
        h⁻¹ * Matrix.GeneralLinearGroup.map v.embedding x * h = diagonalUnits z →
        kpTracePlaceMatch D (.inr v) x (kpTraceStarCoordinate C x (.inr v)
          (kpTraceArchStarSign he v z)) (f (.inr v)) (u (.inr v))) :
    kpTraceInfiniteMatch C f u := by
  intro x hx
  obtain ⟨a, ha, hsign⟩ := kpTraceStarFamily_of_elliptic_even C he x hx
  refine ⟨a, ha, fun v => ?_⟩
  let : Algebra K ℂ := v.embedding.toAlgebra
  obtain ⟨h, z, hz, -⟩ := exists_diagonalUnits_with_nonzero_sums (E := ℂ) x he hx.1
  rw [hsign v h z hz]
  exact hm x hx v h z hz

end Langlands.KazhdanPatterson
