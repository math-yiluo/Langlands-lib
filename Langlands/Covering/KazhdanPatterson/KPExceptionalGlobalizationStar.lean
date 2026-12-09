import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationBoxProduct
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRationalTorus

/-! # Rational elements of the covered torus modulo box subgroups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global KTheory IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "dU" => GeneralLinear.Iwasawa.diagonalUnits

section Integrality

/-- At a finite place, a global element lies in the valuation ring of the completion exactly when
its valuation is at most one. -/
theorem algebraMap_mem_kpNumberFieldIntegralRings_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    algebraMap K (F (.inl v)) x ∈ O (.inl v) ↔ v.valuation K x ≤ 1 := by
  refine (mem_kpNumberFieldIntegralRings_iff_norm v _).trans ?_
  have h : ‖(show (HeightOneSpectrum.adicAbv K v).Completion from algebraMap K (F (.inl v)) x)‖ =
      HeightOneSpectrum.adicAbv K v x := by
    change ‖((WithAbs.toAbs (HeightOneSpectrum.adicAbv K v) x :
      WithAbs (HeightOneSpectrum.adicAbv K v)) : (HeightOneSpectrum.adicAbv K v).Completion)‖ = _
    rw [UniformSpace.Completion.norm_coe]
    rfl
  rw [h, HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)

/-- A nonzero global element that is a unit of the valuation ring of the completion at every
finite place is a unit of the ring of integers. -/
theorem exists_integerUnitsMap_eq_of_forall_mem_units (d : Kˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 K),
      Units.map (algebraMap K (F (.inl v))).toMonoidHom d ∈ (O (.inl v)).toSubmonoid.units) :
    ∃ u : (𝓞 K)ˣ, Global.Arithmetic.LocalGlobalUnitPowers.integerUnitsMap u = d := by
  have h₁ (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (d : K) ≤ 1 :=
    (algebraMap_mem_kpNumberFieldIntegralRings_iff v _).mp (h v).1
  have h₂ (v : HeightOneSpectrum (𝓞 K)) : v.valuation K ((d⁻¹ : Kˣ) : K) ≤ 1 := by
    refine (algebraMap_mem_kpNumberFieldIntegralRings_iff v _).mp ?_
    have := (h v).2
    simpa using this
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (d : K) h₁
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((d⁻¹ : Kˣ) : K) h₂
  have hxy : x * y = 1 := RingOfIntegers.coe_injective (by
    rw [map_mul, hx, hy, Units.mul_inv, map_one])
  refine ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, Units.ext ?_⟩
  exact hx

/-- A global element that is a `k`-th power in the completion at a finite place is a local `k`-th
power there. -/
theorem isLocalPower_of_map_eq_pow (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (a : Kˣ)
    (z : (F (.inl v))ˣ) (h : z ^ k = Units.map (algebraMap K (F (.inl v))).toMonoidHom a) :
    Global.Arithmetic.LocalGlobalUnitPowers.IsLocalPower k v a := by
  let z' : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ := z
  have h' : (z' : (HeightOneSpectrum.adicAbv K v).Completion) ^ k =
      algebraMap K (F (.inl v)) (a : K) :=
    congrArg (fun u : (F (.inl v))ˣ => (u : F (.inl v))) h
  refine ⟨Units.map (finitePlaceCompletionRingEquiv v).toRingHom.toMonoidHom z', Units.ext ?_⟩
  change (finitePlaceCompletionRingEquiv v (z' : (HeightOneSpectrum.adicAbv K v).Completion)) ^ k =
    algebraMap K (v.adicCompletion K) (a : K)
  rw [← map_pow, h']
  exact finitePlaceCompletionRingEquiv_toCompletion v (a : K)


omit [NumberField K] in
theorem det_diagonalUnits {L : Type*} [Field L] (τ : Fin r → Lˣ) :
    Matrix.GeneralLinearGroup.det (dU τ) = ∏ k, τ k :=
  Langlands.GeneralLinear.Iwasawa.det_diagonalUnits τ

omit [NumberField K] in
theorem diagonalUnits_injective {L : Type*} [Field L] :
    Function.Injective (dU : (Fin r → Lˣ) → GL (Fin r) L) :=
  Langlands.KazhdanPatterson.diagonalUnits_injective

/-- A unit of the ring of integers is an integral unit at every place. -/
theorem map_integerUnitsMap_mem_units (y : (𝓞 K)ˣ) (v : V) :
    Units.map (algebraMap K (F v)).toMonoidHom
        (Global.Arithmetic.LocalGlobalUnitPowers.integerUnitsMap y) ∈
      (O v).toSubmonoid.units := by
  rcases v with v | w
  · refine (Submonoid.mem_units_iff _ _).mpr ⟨?_, ?_⟩
    · exact (algebraMap_mem_kpNumberFieldIntegralRings_iff v _).mpr
        (v.valuation_le_one (y : 𝓞 K))
    · rw [← map_inv]
      exact (algebraMap_mem_kpNumberFieldIntegralRings_iff v _).mpr
        (v.valuation_le_one ((y⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
  · exact (Submonoid.mem_units_iff _ _).mpr ⟨Subring.mem_top _, Subring.mem_top _⟩

end Integrality

variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

set_option hygiene false in
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σ₀" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

local notation "dK" => GroupScheme.GeneralLinear.diagonalMatrixUnits K

omit [NumberField K] [NeZero n] in
theorem coefficient_pow_eq_one (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

/-- The adelic coroot lift at an `n`-th power lies in the box product of `n`-th powers. -/
theorem kpAdelicCorootLift_pow_mem_kpPowerBoxProduct {i j : Fin r} (hij : i ≠ j)
    (a : Ideles K) :
    kpAdelicCorootLift D₀ hij (a ^ n) ∈ kpPowerBoxProduct hc ρ hJ s hs hcoeff := by
  obtain ⟨x, hx, hxv⟩ := exists_kpAdelicCorootLift_family D₀ coefficient_pow_eq_one hij (a ^ n)
  refine ⟨x, fun v => ?_, hx⟩
  rw [hxv v, map_pow]
  exact kpLocalCorootLift_pow_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v hij _

/-- The rational lift of a diagonal matrix lies, at every place, over the local diagonal matrix of
the images of its entries. -/
theorem kpNumberFieldAdelicRationalLift_diagonal_right (t : Fin r → Kˣ) (v : V) :
    (σ₀ (dK t)).right v = dU (fun k => Units.map (algebraMap K (F v)).toMonoidHom (t k)) := by
  rw [kpNumberFieldAdelicRationalLift_right, adelicLinearDiagonal_apply]
  apply Units.ext
  apply Matrix.ext
  intro a b
  by_cases h : a = b
  · subst h
    simp [GeneralLinear.Iwasawa.diagonalUnits, adeleDiagonalAt_apply]
  · simp [GeneralLinear.Iwasawa.diagonalUnits, h]

open Classical in
/-- The `n`-th power of the rational lift of the diagonal matrix of `γ ^ n` lies in the box
product, when the entries of `γ` are integral units at every place and, at the places of `T`
outside `S`, the product of the entries of `γ ^ (n ^ 2)` is a `2n²`-th power of an integral
unit. -/
theorem rationalLift_pow_mem_kpExceptionalBoxProduct (S T : Finset V)
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n) (γ : Fin r → Kˣ)
    (hγ : ∀ v k, Units.map (algebraMap K (F v)).toMonoidHom (γ k) ∈ (O v).toSubmonoid.units)
    (hT : ∀ v ∈ T, v ∉ S → ∏ k, Units.map (algebraMap K (F v)).toMonoidHom (γ k) ^ (n ^ 2) ∈
      (O v).toSubmonoid.units.map (powMonoidHom (2 * n ^ 2))) :
    σ₀ (dK (γ ^ n)) ^ n ∈ kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T := by
  obtain ⟨f, hf⟩ := (D₀).coverMap_surjective (σ₀ (dK (γ ^ n)))
  refine ⟨f ^ n, fun v => ?_, by rw [map_pow, hf]⟩
  let β : Fin r → (F v)ˣ := fun k => Units.map (algebraMap K (F v)).toMonoidHom (γ k)
  have hx : (f v).right = dU (β ^ n) := by
    rw [← (D₀).coverMap_right_apply, hf, kpNumberFieldAdelicRationalLift_diagonal_right]
    congr 1
    funext k
    simp [β, map_pow]
  have hθ : torusPairing (kpNumberFieldPlacePairing hζ v) c (β ^ n) (β ^ n) ^ n.choose 2 = 1 := by
    rw [torusPairing_kpNumberFieldPlacePairing_pow_left hζ c v β (β ^ n), one_pow]
  have hU : β ^ n ∈ kpUnitTupleSubgroup (r := r) v :=
    fun k _ => (O v).toSubmonoid.units.pow_mem (hγ v k) n
  change (f v) ^ n ∈ kpExceptionalBoxFamily hc ρ hJ s hs hcoeff S T v
  by_cases hvS : v ∈ S
  · simp only [kpExceptionalBoxFamily, ite_eq_left hvS]
    exact pow_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff _ hx hθ ⟨β ^ n, hU, rfl⟩
  · by_cases hvT : v ∈ T ∧ v ∈ kpNumberFieldTamePlaces (K := K) n
    · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_left hvT]
      refine pow_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff _ hx hθ
        ⟨(kpUnitTupleSubgroup v).pow_mem hU n, ?_⟩
      have h := hT v hvT.1 hvS
      change ∏ k, ((β ^ n) ^ n) k ∈ (O v).toSubmonoid.units.map (powMonoidHom (2 * n ^ 2))
      simpa only [Pi.pow_apply, ← pow_mul, sq] using h
    · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_right hvT]
      have hm := pow_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff
        (isKPPlacePairingTrivial_range_pow hζ c v) hx hθ ⟨β ^ n, rfl⟩
      obtain ⟨hl, -⟩ := (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v _ _ _).mp hm
      refine mem_liftedLevel_of_left_eq_one hc ρ hJ s hs hcoeff (hS v hvS) hl
        (fun k => hU k (Set.mem_univ k)) ?_
      rw [show ((f v) ^ n).right = (f v).right ^ n from
        map_pow (projection ((D₀).localCocycle v)) (f v) n, hx, ← map_pow]

omit [NumberField K] in
theorem kpCorootTuple_eq_ite {i j : Fin r} (hij : i ≠ j) (a : Kˣ) :
    kpCorootTuple i j a = fun k => if k = i then a else if k = j then a⁻¹ else 1 := by
  funext k
  rw [kpCorootTuple_apply, Pi.mul_apply]
  by_cases hi : k = i
  · subst hi
    simp [Pi.mulSingle_eq_of_ne hij]
  · by_cases hj : k = j
    · subst hj
      simp [hi]
    · simp [hi, hj]

/-- The rational lift of a diagonal matrix whose entries have product one and form a tuple of the
power center lies in the box product of `n`-th powers: the tuple is the `n`-th power of a rational
tuple, hence a product of rational coroots at `n`-th powers. -/
theorem rationalLift_mem_kpPowerBoxProduct (t : Fin r → Kˣ) (ht : ∏ k, t k = 1)
    (hmem : (fun k => IdeleGroup.unitEmbedding (𝓞 K) K (t k)) ∈
      torusScalarPowerSubgroup (U := Ideles K) c n r) :
    σ₀ (dK t) ∈ kpPowerBoxProduct hc ρ hJ s hs hcoeff := by
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · have h1 : dK t = 1 := by
      apply Units.ext
      apply Matrix.ext
      intro a
      exact isEmptyElim a
    rw [h1, map_one]
    exact Subgroup.one_mem _
  obtain ⟨b, hb⟩ := exists_pow_eq_of_unitEmbedding_mem_torusScalarPowerSubgroup (NeZero.ne n) hζ c
    t ht hmem
  rw [← prod_erase_kpCorootTuple j₀ t ht]
  refine Finset.prod_induction _ (fun x => σ₀ (dK x) ∈ kpPowerBoxProduct hc ρ hJ s hs hcoeff)
    (fun x y hx hy => by simpa only [map_mul] using mul_mem hx hy)
    (by simpa only [map_one] using one_mem _) fun k hk => ?_
  have hkj : k ≠ j₀ := Finset.ne_of_mem_erase hk
  have hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ₀ γ) = AdelicGL.rational K r γ :=
    kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  rw [kpCorootTuple_eq_ite hkj, ← kpAdelicCorootLift_rational D₀ coefficient_pow_eq_one σ₀ hσ hkj,
    ← hb, Pi.pow_apply, map_pow]
  exact kpAdelicCorootLift_pow_mem_kpPowerBoxProduct hc ρ hJ s hs hcoeff hkj _

open Classical in
/-- An element of a local factor of the box product lying over a diagonal matrix has integral unit
entries; at the places of `T` outside `S`, the product of its entries is a `2n²`-th power of an
integral unit. -/
theorem units_of_mem_kpExceptionalBoxFamily (S T : Finset V)
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n) {v : V}
    {g : ((D₀).localCocycle v).Extension}
    (hg : g ∈ kpExceptionalBoxFamily hc ρ hJ s hs hcoeff S T v)
    {τ : Fin r → (F v)ˣ} (hτ : g.right = dU τ) :
    (∀ k, τ k ∈ (O v).toSubmonoid.units) ∧
      (v ∈ T → v ∉ S → ∏ k, τ k ∈ (O v).toSubmonoid.units.map (powMonoidHom (2 * n ^ 2))) := by
  by_cases hvS : v ∈ S
  · simp only [kpExceptionalBoxFamily, ite_eq_left hvS] at hg
    obtain ⟨-, τ', ⟨β, hβ, rfl⟩, hτ'⟩ :=
      (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v _ _ g).mp hg
    have he : τ = β ^ n := diagonalUnits_injective (hτ.symm.trans hτ')
    subst he
    exact ⟨fun k => (O v).toSubmonoid.units.pow_mem (hβ k (Set.mem_univ k)) n,
      fun _ h => absurd hvS h⟩
  · by_cases hvT : v ∈ T ∧ v ∈ kpNumberFieldTamePlaces (K := K) n
    · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_left hvT] at hg
      obtain ⟨-, τ', hτ'B, hτ'⟩ :=
        (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v _ _ g).mp hg
      have he : τ = τ' := diagonalUnits_injective (hτ.symm.trans hτ')
      subst he
      exact ⟨fun k => hτ'B.1 k (Set.mem_univ k), fun _ _ => hτ'B.2⟩
    · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_right hvT] at hg
      have hv := hS v hvS
      have hint : dU τ ∈ GeneralLinearGroup.integralSubgroup (Fin r) (O v) := by
        rw [← hτ]
        simpa [adelicTameLinearLevel, hv] using (((D₀).mem_liftedLevel_iff v _).mp hg).2
      exact ⟨units_of_diagonalUnits_mem_integralSubgroup hint,
        fun hT _ => absurd ⟨hT, hv⟩ hvT⟩

open Classical in
/-- An element `inl a` of the coefficients that factors as `w * σ(diag t) * x`, with `w` in the box
product, `t` a rational diagonal tuple in the power center and `x` in the box product of `n`-th
powers with local determinants one, is trivial, provided every global unit that is a local
`2n²`-th power at the places of `T'` is an `n²`-th power. -/
theorem eq_one_of_inl_eq_mul_rationalLift (S T : Finset V)
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (T' : Finset (HeightOneSpectrum (𝓞 K))) (hTT' : ∀ w ∈ T', (.inl w : V) ∈ T)
    (hT'S : ∀ w ∈ T', (.inl w : V) ∉ S)
    (hT' : ∀ u : (𝓞 K)ˣ, (∀ w ∈ T', Global.Arithmetic.LocalGlobalUnitPowers.IsLocalPower
        (2 * n ^ 2) w (Global.Arithmetic.LocalGlobalUnitPowers.integerUnitsMap u)) →
      ∃ y : (𝓞 K)ˣ, y ^ (n ^ 2) = u)
    {a : rootsOfUnity n K} {w x : (D₀).cocycle.Extension} (t : Fin r → Kˣ)
    (hw : w ∈ kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T)
    (ht : (fun k => IdeleGroup.unitEmbedding (𝓞 K) K (t k)) ∈
      torusScalarPowerSubgroup (U := Ideles K) c n r)
    (hx : x ∈ kpPowerBoxProduct hc ρ hJ s hs hcoeff)
    (hxdet : ∀ v, Matrix.GeneralLinearGroup.det (x.right v) = 1)
    (h : inl (D₀).cocycle a = w * σ₀ (dK t) * x) : a = 1 := by
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · have h1 : dK t = 1 := by
      apply Units.ext
      apply Matrix.ext
      intro a
      exact isEmptyElim a
    rw [h1, map_one, mul_one] at h
    exact eq_one_of_inl_eq_mul hc ρ hJ s hs hcoeff S T hS hw hx h
  -- The local components of `x` are diagonal with entries of product one.
  have hxr (v : V) : ∃ U : Fin r → (F v)ˣ, x.right v = dU U ∧ ∏ k, U k = 1 := by
    obtain ⟨g, hg, hgx⟩ := hx
    obtain ⟨-, U, -, hU⟩ :=
      (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v _ _ (g v)).mp (hg v)
    have hxv : x.right v = dU U := by rw [← hgx, (D₀).coverMap_right_apply, hU]
    refine ⟨U, hxv, ?_⟩
    rw [← det_diagonalUnits, ← hxv]
    exact hxdet v
  choose U hU hUprod using hxr
  obtain ⟨f, hf, hfw⟩ := id hw
  -- The local components of `w` are diagonal with integral unit entries.
  obtain ⟨τ, hτdef⟩ : ∃ τ : ∀ v : V, Fin r → (F v)ˣ,
      τ = fun v => ((fun k => Units.map (algebraMap K (F v)).toMonoidHom (t k)) * U v)⁻¹ :=
    ⟨_, rfl⟩
  have hfr (v : V) : (f v).right = dU (τ v) := by
    have hrel : (f v).right * (σ₀ (dK t)).right v * x.right v = 1 := by
      have := congrArg (fun y : (D₀).cocycle.Extension => y.right v) h
      rw [← hfw] at this
      exact this.symm
    rw [kpNumberFieldAdelicRationalLift_diagonal_right, hU, mul_assoc] at hrel
    rw [eq_inv_of_mul_eq_one_left hrel, ← map_mul, ← map_inv, hτdef]
  have hτ (v : V) :=
    units_of_mem_kpExceptionalBoxFamily hc ρ hJ s hs hcoeff S T hS (hf v) (hfr v)
  -- The determinant `d` of `t` is a global unit that is a local `2n²`-th power on `T`.
  obtain ⟨d, hd_def⟩ : ∃ d : Kˣ, d = ∏ k, t k := ⟨_, rfl⟩
  have hdτ (v : V) : Units.map (algebraMap K (F v)).toMonoidHom d = (∏ k, τ v k)⁻¹ := by
    simp only [hτdef, hd_def, map_prod, Pi.inv_apply, Pi.mul_apply, Finset.prod_inv_distrib,
      Finset.prod_mul_distrib, hUprod, mul_one, inv_inv]
  have hd (v : V) : Units.map (algebraMap K (F v)).toMonoidHom d ∈ (O v).toSubmonoid.units := by
    rw [hdτ]
    exact inv_mem (prod_mem fun k _ => (hτ v).1 k)
  have hdT (v : V) (hvT : v ∈ T) (hvS : v ∉ S) :
      Units.map (algebraMap K (F v)).toMonoidHom d ∈
        (O v).toSubmonoid.units.map (powMonoidHom (2 * n ^ 2)) := by
    rw [hdτ]
    exact inv_mem ((hτ v).2 hvT hvS)
  obtain ⟨u, hu⟩ := exists_integerUnitsMap_eq_of_forall_mem_units d fun v => hd (.inl v)
  obtain ⟨y, hy⟩ := hT' u fun w hw => by
    obtain ⟨z, -, hz⟩ := hdT (.inl w) (hTT' w hw) (hT'S w hw)
    exact isLocalPower_of_map_eq_pow w _ _ z (by rw [hu]; exact hz)
  -- Hence `d = Y ^ (n ^ 2)` for a global unit `Y`.
  obtain ⟨Y, hYdef⟩ : ∃ Y : Kˣ, Y = Global.Arithmetic.LocalGlobalUnitPowers.integerUnitsMap y :=
    ⟨_, rfl⟩
  have hY : Y ^ (n ^ 2) = d := by rw [hYdef, ← map_pow, hy, hu]
  obtain ⟨γ, hγdef⟩ : ∃ γ : Fin r → Kˣ, γ = Pi.mulSingle j₀ Y := ⟨_, rfl⟩
  have hγprod (e : ℕ) : ∏ k, γ k ^ e = Y ^ e := by
    rw [Finset.prod_pow, hγdef, Finset.prod_pi_mulSingle', ite_eq_left (Finset.mem_univ _)]
  have hG : σ₀ (dK (γ ^ n)) ^ n ∈ kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T := by
    refine rationalLift_pow_mem_kpExceptionalBoxProduct hc ρ hJ s hs hcoeff hTor S T hS γ
      (fun v k => ?_) (fun v hvT hvS => ?_)
    · by_cases hk : k = j₀
      · subst hk
        rw [hγdef, Pi.mulSingle_eq_same, hYdef]
        exact map_integerUnitsMap_mem_units y v
      · rw [hγdef, Pi.mulSingle_eq_of_ne hk, map_one]
        exact one_mem _
    · have hγd : ∏ k, Units.map (algebraMap K (F v)).toMonoidHom (γ k) ^ (n ^ 2) =
          Units.map (algebraMap K (F v)).toMonoidHom d := by
        simp only [← map_pow, ← map_prod, hγprod, hY]
      rw [hγd]
      exact hdT v hvT hvS
  -- The quotient `t' = t / γ ^ (n ^ 2)` has determinant one and lies in the power center.
  obtain ⟨t', ht'def⟩ : ∃ t' : Fin r → Kˣ, t' = t / (γ ^ n) ^ n := ⟨_, rfl⟩
  have ht'prod : ∏ k, t' k = 1 := by
    have h2 : ∏ k, ((γ ^ n) ^ n) k = d := by
      simp only [Pi.pow_apply, ← pow_mul, hγprod, ← sq, hY]
    rw [ht'def]
    simp only [Pi.div_apply, Finset.prod_div_distrib, h2, ← hd_def, div_self']
  have ht'mem : (fun k => IdeleGroup.unitEmbedding (𝓞 K) K (t' k)) ∈
      torusScalarPowerSubgroup (U := Ideles K) c n r := by
    have heq : (fun k => IdeleGroup.unitEmbedding (𝓞 K) K (t' k)) =
        (fun k => IdeleGroup.unitEmbedding (𝓞 K) K (t k)) /
          fun k => IdeleGroup.unitEmbedding (𝓞 K) K ((γ ^ n) k) ^ n := by
      funext k
      rw [ht'def, Pi.div_apply, Pi.div_apply, Pi.pow_apply ((γ ^ n)) n k, map_div, map_pow]
    rw [heq]
    exact div_mem ht (pi_mem_scalarPiSubgroup fun k => ⟨_, rfl⟩)
  have hq' := rationalLift_mem_kpPowerBoxProduct hc ρ hJ s hs hcoeff hTor t' ht'prod ht'mem
  -- Conclude with the box products.
  have hσ : σ₀ (dK t) = σ₀ (dK (γ ^ n)) ^ n * σ₀ (dK t') := by
    have htt' : t = (γ ^ n) ^ n * t' := by rw [ht'def, mul_div_cancel]
    rw [htt', map_mul, map_mul, map_pow, map_pow]
  rw [hσ] at h
  have h' : inl (D₀).cocycle a = (w * σ₀ (dK (γ ^ n)) ^ n) * (σ₀ (dK t') * x) := by
    rw [h]
    simp only [mul_assoc]
  exact eq_one_of_inl_eq_mul hc ρ hJ s hs hcoeff S T hS (mul_mem hw hG) (mul_mem hq' hx) h'

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
