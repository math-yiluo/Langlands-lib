import Langlands.Covering.KazhdanPatterson.KPStarFactorStability
import Langlands.Covering.KazhdanPatterson.KPStarSignNonvanishing
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.EllipticConjugationCompactness

/-! # Local constancy of the star sign along the regular centralizer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands Filter LocalField UniqueFactorizationMonoid _root_.Polynomial
open scoped _root_.Topology

private theorem rootEvaluation_le {F : Type} [Field F] {r : ℕ}
    {x y : GeneralLinear r F} (hx : IsRegularSemisimple x) (hxy : Commute x y) :
    (charpolyRootEvaluation y.val).range ≤ (charpolyRootEvaluation x.val).range := by
  have hm := (regularMatrixCentralizerAlgebra F r x.val hx).2.2.2
  obtain ⟨z, hz⟩ := (hm y.val).mpr (hxy.symm.map (Units.coeHom _))
  rintro _ ⟨a, rfl⟩
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  refine ⟨aeval z p, ?_⟩
  change charpolyRootEvaluation x.val (aeval z p) = charpolyRootEvaluation y.val (AdjoinRoot.mk y.val.charpoly p)
  rw [← aeval_algHom_apply, hz, charpolyRootEvaluation_mk]

/-- The two regular commuting elements generate the same matrix algebra, and
the equivalence of the two presentations takes the new generator to the new matrix. -/
theorem exists_kpCommutingRootEquiv {F : Type} [Field F] {r : ℕ}
    {x y : GeneralLinear r F} (hx : IsRegularSemisimple x) (hy : IsRegularSemisimple y)
    (hxy : Commute x y) :
    ∃ e : AdjoinRoot y.val.charpoly ≃ₐ[F] AdjoinRoot x.val.charpoly,
      charpolyRootEvaluation x.val (e (AdjoinRoot.root y.val.charpoly)) = y.val := by
  let a := AlgEquiv.ofInjective (charpolyRootEvaluation x.val)
    (regularMatrixCentralizerAlgebra F r x.val hx).2.2.1
  let b := AlgEquiv.ofInjective (charpolyRootEvaluation y.val)
    (regularMatrixCentralizerAlgebra F r y.val hy).2.2.1
  let c := Subalgebra.equivOfEq _ _ (le_antisymm (rootEvaluation_le hx hxy)
    (rootEvaluation_le hy hxy.symm))
  refine ⟨(b.trans c).trans a.symm, ?_⟩
  let z := c (b (AdjoinRoot.root y.val.charpoly))
  exact (congrArg Subtype.val (a.apply_symm_apply z)).trans (charpolyRootEvaluation_root y.val)

/-- Local constancy along a family of commuting regular elements tending to a
matrix with regular semisimple even power. -/
def KPStarSignCommutingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ}, n ≠ 0 → Even n →
  ∀ (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
  ∀ {I : Type} {l : Filter I} (y : I → GeneralLinear r F), Tendsto y l (𝓝 x) →
    (∀ i, IsRegularSemisimple (y i)) → (∀ i, Commute x (y i)) →
      ∀ᶠ i in l, kpStarSign (y i) = kpStarSign x

set_option maxHeartbeats 800000 in
theorem kpStarSignCommuting : KPStarSignCommutingStatement := by
  classical
  intro F _ _ _ _ _ r n hn he x hx I l y hy hr hc
  have hx' := kpRegular_of_regular_pow hx
  obtain ⟨hR, hne⟩ := kpStarSignNonvanishing hn he x hx
  let χ := x.val.charpoly
  let ψ := fun i => (y i).val.charpoly
  have hχ : χ.Monic := Matrix.charpoly_monic _
  have hψ (i) : (ψ i).Monic := Matrix.charpoly_monic _
  have hdeg : χ.natDegree = r := by simp [χ]
  have hdeg' (i) : (ψ i).natDegree = r := by simp [ψ]
  have hcoeff (k) : Tendsto (fun i => (ψ i).coeff k) l (𝓝 (χ.coeff k)) :=
    ((continuous_generalLinear_charpoly_coeff F r k).tendsto x).comp hy
  choose e heval using fun i => exists_kpCommutingRootEquiv hx' (hr i) (hc i)
  obtain ⟨L, hL⟩ := (charpolyRootEvaluation x.val).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (regularMatrixCentralizerAlgebra F r x.val hx').2.2.1)
  have hleft (z) : L (charpolyRootEvaluation x.val z) = z := DFunLike.congr_fun hL z
  have hv : Tendsto (fun i => (y i).val) l (𝓝 x.val) :=
    (Units.continuous_val.tendsto x).comp hy
  have hf : ∀ᶠ i in l, ∀ P ∈ (normalizedFactors χ).toFinset,
      ∀ Q ∈ normalizedFactors (ψ i), ∀ (hP : P ∣ χ) (hQ : Q ∣ ψ i),
        KPFactorCorresponds (e i) hP hQ → kpStarSignFactor r χ P = kpStarSignFactor r (ψ i) Q := by
    refine (eventually_all_finset _).mpr fun P hP => ?_
    obtain ⟨hi, -, hd⟩ := (Polynomial.mem_normalizedFactors_iff hχ.ne_zero).mp
      (Multiset.mem_toFinset.mp hP)
    let E := AdjoinRoot P
    let : Fact (Irreducible P) := ⟨hi⟩
    let : FiniteDimensional F E := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let := LocalGalois.localNormedField F
    let := FiniteExtension.normedField F E
    let := FiniteExtension.normedAlgebra F E
    let := FiniteExtension.valuativeRel F E
    have := FiniteExtension.isLocalField F E
    have : NeZero (2 : E) :=
      ⟨fun h => two_ne_zero ((algebraMap F E).injective (by rw [map_ofNat, map_zero]; exact h))⟩
    let u := AdjoinRoot.root P
    have hu : aeval u χ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hd
    obtain ⟨hu₀, hu₁⟩ := hne u hu
    let p : Matrix (Fin r) (Fin r) F →ₗ[F] E := (kpFactorProjection hd).toLinearMap.comp L
    have : IsModuleTopology F (Matrix (Fin r) (Fin r) F) :=
      inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
    have hp : Continuous p := IsModuleTopology.continuous_of_linearMap p
    have hp' (z) : p (charpolyRootEvaluation x.val z) = kpFactorProjection hd z :=
      congrArg (kpFactorProjection hd) (hleft z)
    have hx0 : p x.val = u := by
      have h := hp' (AdjoinRoot.root x.val.charpoly)
      rw [charpolyRootEvaluation_root] at h
      exact h.trans (kpFactorProjection_root hd)
    have ht : Tendsto (fun i => p (y i).val) l (𝓝 u) := hx0 ▸ (hp.tendsto _).comp hv
    have halg : Continuous (algebraMap F E) := continuous_algebraMap F E
    filter_upwards [kpStarFactorStability halg hdeg hdeg' hcoeff ht hu₀ hu₁] with i h
    intro Q hQ hpχ hqψ hcorr
    obtain ⟨v, hcomm⟩ := hcorr
    have heq : v (AdjoinRoot.root Q) = p (y i).val := by
      have h' := hcomm (AdjoinRoot.root (ψ i))
      rw [kpFactorProjection_root] at h'
      exact h'.trans ((hp' _).symm.trans (congrArg p (heval i)))
    have hiQ := ((Polynomial.mem_normalizedFactors_iff (hψ i).ne_zero).mp hQ).1
    exact (kpStarSignFactor_eq_entrySign r χ P hi (AlgEquiv.refl : AdjoinRoot P ≃ₐ[F] E)).trans (h Q hiQ v heq).symm
  have hRt := ((continuous_kpRootSumDiscriminant r).tendsto x.val).comp hv
  filter_upwards [hf, kpQuadraticEntrySign_eventually (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
    hR tendsto_const_nhds hRt] with i hi hiR
  have hprod := kpStarFactorTransport hχ hx' (hψ i) (hr i) (e i)
    (kpStarSignFactor r χ) (kpStarSignFactor r (ψ i))
    (fun P hP => hi P (Multiset.mem_toFinset.mpr hP))
  have hsign (z : F) : (if h : z ≠ 0 then LocalClassField.hilbertSymbol F (-1) (Units.mk0 z h)
      else 1) = kpQuadraticEntrySign (-1) z := by
    by_cases hz : z = 0
    · simp [hz, kpQuadraticEntrySign]
    rw [dite_eq_left hz, kpQuadraticEntrySign, dite_eq_left ⟨neg_ne_zero.mpr one_ne_zero, hz⟩]
    rfl
  exact congrArg₂ (· * ·) hprod.symm ((hsign _).trans (hiR.trans (hsign _).symm))

end Langlands.KazhdanPatterson
