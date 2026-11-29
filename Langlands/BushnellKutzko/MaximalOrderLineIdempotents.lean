import Langlands.BushnellKutzko.MaximalCentralizerCartan
import Langlands.BushnellKutzko.MatrixUnitBlocks
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.MinimalSimpleStratumPolynomialProof
import Langlands.BushnellKutzko.CorestrictionIntegers
import Langlands.BushnellKutzko.CentralizerResidueComparison

/-! # Line idempotents of a maximal centralizer order

For a basis `w` of a vector space `V` over a field `E`, the projections `ε i` onto the lines
`E w_i` form a complete family of orthogonal idempotents of `End_E(V)`. For a pure stratum
`[𝔄, n, r, β]` whose chain period is `e(F[β]|F)`, so that `𝔅 = 𝔄 ∩ End_{F[β]}(V)` is a maximal
order, applying this to the basis extending an `𝔬_{F[β]}`-basis of the zeroth lattice gives
idempotents `ε i ∈ 𝔅`. Together with a uniformizer `ϖ` of `F[β]`, every element of `B^×` is
`k₁ d k₂` with `k₁, k₂ ∈ U(𝔅)` and `d = ∑ i, ε i ϖ ^ a i`, `a` antitone.
-/

open ValuativeRel

namespace Langlands.BushnellKutzko

open IdempotentBlocks

section LineProjections

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] {n : ℕ}
  (w : Module.Basis (Fin n) E V)

/-- The projection onto the line `E w_i` along the other basis vectors. -/
noncomputable def lineProjection (i : Fin n) : Module.End E V :=
  (w.coord i).smulRight (w i)

theorem lineProjection_apply (i : Fin n) (v : V) : lineProjection w i v = w.repr v i • w i :=
  rfl

theorem lineProjection_basis (i j : Fin n) :
    lineProjection w i (w j) = if j = i then w i else 0 := by
  rw [lineProjection_apply, w.repr_self_apply]
  split_ifs <;> simp

/-- The matrix unit `v ↦ w_j^*(v) w_i` of the basis `w`. -/
noncomputable def basisMatrixUnit (i j : Fin n) : Module.End E V :=
  (w.coord j).smulRight (w i)

theorem basisMatrixUnit_apply (i j : Fin n) (v : V) :
    basisMatrixUnit w i j v = w.repr v j • w i :=
  rfl

theorem basisMatrixUnit_basis (i j k : Fin n) :
    basisMatrixUnit w i j (w k) = if k = j then w i else 0 := by
  rw [basisMatrixUnit_apply, w.repr_self_apply]
  split_ifs <;> simp

theorem basisMatrixUnit_self (i : Fin n) : basisMatrixUnit w i i = lineProjection w i :=
  rfl

/-- The matrix units of a basis form a system of matrix units with diagonal the line
projections. -/
theorem isMatrixUnits_basisMatrixUnit :
    IsMatrixUnits (lineProjection w) (basisMatrixUnit w) where
  mul_eq i j k l := by
    refine LinearMap.ext fun v => ?_
    change basisMatrixUnit w i j (basisMatrixUnit w k l v) = _
    rw [basisMatrixUnit_apply w k l v, map_smul, basisMatrixUnit_basis]
    by_cases h : j = k
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, smul_zero]
      rfl
  diag_eq _ := rfl

theorem completeOrthogonalIdempotents_lineProjection :
    CompleteOrthogonalIdempotents (lineProjection w) where
  idem i := by
    refine LinearMap.ext fun v => ?_
    change lineProjection w i (lineProjection w i v) = lineProjection w i v
    rw [lineProjection_apply w i v, map_smul, lineProjection_basis, ite_eq_left rfl]
  ortho i j hij := by
    refine LinearMap.ext fun v => ?_
    change lineProjection w i (lineProjection w j v) = 0
    rw [lineProjection_apply w j v, map_smul, lineProjection_basis, ite_eq_right (Ne.symm hij),
      smul_zero]
  complete := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    exact w.sum_repr v

end LineProjections

section LineIdempotents

variable (F : Type*) {E V : Type*} [Field F] [Field E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Module E V] [IsScalarTower F E V] {n : ℕ} (w : Module.Basis (Fin n) E V)

/-- Restriction of scalars `End_E(V) → End_F(V)` as a ring homomorphism. -/
def endRestrictScalars : Module.End E V →+* Module.End F V where
  toFun x := x.restrictScalars F
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The line projections of an `E`-basis, viewed as `F`-linear endomorphisms. -/
noncomputable def lineIdempotent (i : Fin n) : Module.End F V :=
  (lineProjection w i).restrictScalars F

theorem lineIdempotent_apply (i : Fin n) (v : V) :
    lineIdempotent F w i v = w.repr v i • w i :=
  rfl

theorem completeOrthogonalIdempotents_lineIdempotent :
    CompleteOrthogonalIdempotents (lineIdempotent F w) :=
  (completeOrthogonalIdempotents_lineProjection w).map (endRestrictScalars F)

/-- The matrix units of an `E`-basis, viewed as `F`-linear endomorphisms. -/
noncomputable def lineMatrixUnit (i j : Fin n) : Module.End F V :=
  (basisMatrixUnit w i j).restrictScalars F

theorem isMatrixUnits_lineMatrixUnit :
    IsMatrixUnits (lineIdempotent F w) (lineMatrixUnit F w) :=
  (isMatrixUnits_basisMatrixUnit w).map (endRestrictScalars F)

/-- `E`-linear endomorphisms commute with the action of `E`. -/
theorem commute_subfieldEmbedding_restrictScalars (c : E) (x : Module.End E V) :
    Commute (subfieldEmbedding F E V c) (x.restrictScalars F) := by
  change _ * _ = _ * _
  refine LinearMap.ext fun v => ?_
  exact (x.map_smul c v).symm

/-- The line idempotents commute with the action of `E`. -/
theorem commute_subfieldEmbedding_lineIdempotent (c : E) (i : Fin n) :
    Commute (subfieldEmbedding F E V c) (lineIdempotent F w i) :=
  commute_subfieldEmbedding_restrictScalars F c _

/-- The matrix units commute with the action of `E`. -/
theorem commute_subfieldEmbedding_lineMatrixUnit (c : E) (i j : Fin n) :
    Commute (subfieldEmbedding F E V c) (lineMatrixUnit F w i j) :=
  commute_subfieldEmbedding_restrictScalars F c _

/-- An `E`-linear endomorphism compressed to the line `E w_k` is multiplication by its `k`-th
diagonal coordinate: `ε_k x ε_k = c ε_k` with `c = w_k^*(x w_k)`. -/
theorem lineIdempotent_mul_mul_lineIdempotent {x : Module.End F V}
    (hx : ∀ (c : E) (v : V), x (c • v) = c • x v) (k : Fin n) :
    lineIdempotent F w k * x * lineIdempotent F w k =
      subfieldEmbedding F E V (w.repr (x (w k)) k) * lineIdempotent F w k := by
  refine LinearMap.ext fun v => ?_
  change lineIdempotent F w k (x (lineIdempotent F w k v)) =
    subfieldEmbedding F E V _ (lineIdempotent F w k v)
  rw [lineIdempotent_apply F w k v, hx, lineIdempotent_apply, subfieldEmbedding_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, smul_smul, mul_comm]

/-- An endomorphism commuting with `β` is linear over the algebra `F[β]` generated by `β`. -/
theorem elementAlgebra_map_smul_of_commute {β x : Module.End F V} (h : Commute β x)
    (c : elementAlgebra β) (v : V) : x (c • v) = c • x v := by
  have hle : elementAlgebra β ≤ Subalgebra.centralizer F {x} := by
    apply Algebra.adjoin_le
    rintro _ rfl
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact h.symm
  have hc := hle c.2
  rw [Subalgebra.mem_centralizer_iff] at hc
  exact LinearMap.congr_fun (hc x rfl) v

end LineIdempotents

namespace LatticeChain

section Coordinates

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module O V] [Module K V]
  [IsScalarTower O K V] (C : LatticeChain O K V) {n : ℕ}
  (a : Module.Basis (Fin n) O (C.lattice 0))

/-- The coordinates of a vector of the zeroth lattice in the extended basis are integral. -/
theorem exists_extendedBasis_repr_eq {v : V} (hv : v ∈ C.lattice 0) (i : Fin n) :
    ∃ c : O, (C.extendedBasis a).repr v i = algebraMap O K c := by
  let g := ((C.extendedBasis a).coord i).restrictScalars O ∘ₗ (C.lattice 0).subtype
  let f := (Algebra.linearMap O K) ∘ₗ a.coord i
  have h : g = f := by
    apply a.ext
    intro j
    change (C.extendedBasis a).repr (a j : V) i = algebraMap O K (a.repr (a j) i)
    rw [← C.extendedBasis_apply]
    simp only [Module.Basis.repr_self_apply]
    split_ifs <;> simp
  exact ⟨a.repr ⟨v, hv⟩ i, LinearMap.congr_fun h ⟨v, hv⟩⟩

/-- For a chain of period one, the matrix units of the basis extending an integral basis of the
zeroth lattice lie in the order of the chain. -/
theorem basisMatrixUnit_mem_order (hC : C.period = 1) (i j : Fin n) :
    basisMatrixUnit (C.extendedBasis a) i j ∈ C.order := by
  rw [C.mem_order_iff_preserves_latticeZero hC]
  intro v hv
  obtain ⟨c, hc⟩ := C.exists_extendedBasis_repr_eq a hv j
  change (C.extendedBasis a).repr v j • C.extendedBasis a i ∈ C.lattice 0
  rw [hc, algebraMap_smul, C.extendedBasis_apply]
  exact (C.lattice 0).smul_mem c (a i).2

/-- For a chain of period one, the line projections of the basis extending an integral basis of
the zeroth lattice lie in the order of the chain. -/
theorem lineProjection_mem_order (hC : C.period = 1) (i : Fin n) :
    lineProjection (C.extendedBasis a) i ∈ C.order :=
  C.basisMatrixUnit_mem_order a hC i i

end Coordinates

section Corners

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module F V]
  (𝓛 : LatticeChain 𝒪[F] F V)
  {E : Type*} [Field E] [Algebra F E] [Module E V] [IsScalarTower F E V]
  (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  [IsDiscreteValuationRing (subfieldIntegers F E)] [IsFractionRing (subfieldIntegers F E) E]
  {n : ℕ} (a : Module.Basis (Fin n) (subfieldIntegers F E) ((𝓛.subfieldChain E hE).lattice 0))

theorem extendedBasis_mem_lattice_zero (k : Fin n) :
    (𝓛.subfieldChain E hE).extendedBasis a k ∈ 𝓛.lattice 0 := by
  rw [LatticeChain.extendedBasis_apply]
  exact (a k).2

/-- For the extended basis `w` of an `𝔬_E`-basis of the zeroth lattice, an `E`-linear element
`x` of `𝔄` compressed to the line `E w_k` is `c ε_k` with `c ∈ 𝔬_E`. -/
theorem exists_lineCorner_eq {x : Module.End F V} (hx0 : x ∈ 𝓛.endFiltration 0)
    (hxE : ∀ (c : E) (v : V), x (c • v) = c • x v) (k : Fin n) :
    ∃ c : subfieldIntegers F E,
      lineIdempotent F ((𝓛.subfieldChain E hE).extendedBasis a) k * x *
          lineIdempotent F ((𝓛.subfieldChain E hE).extendedBasis a) k =
        subfieldEmbedding F E V (c : E) *
          lineIdempotent F ((𝓛.subfieldChain E hE).extendedBasis a) k := by
  have hx : x ((𝓛.subfieldChain E hE).extendedBasis a k) ∈ (𝓛.subfieldChain E hE).lattice 0 := by
    have h := hx0 0 _ (𝓛.extendedBasis_mem_lattice_zero hE a k)
    rwa [add_zero] at h
  obtain ⟨c, hc⟩ := (𝓛.subfieldChain E hE).exists_extendedBasis_repr_eq a hx k
  refine ⟨c, ?_⟩
  rw [lineIdempotent_mul_mul_lineIdempotent _ _ hxE, hc]
  rfl

/-- For the extended basis `w` of an `𝔬_E`-basis of the zeroth lattice and a uniformizer `ϖ` of
`E`, no line idempotent `ε_k` lies in `ϖ 𝔄`. -/
theorem lineIdempotent_ne_mul {ϖ : subfieldIntegers F E} (hϖ : Irreducible ϖ)
    {y : Module.End F V} (hy : y ∈ 𝓛.endFiltration 0) (k : Fin n) :
    lineIdempotent F ((𝓛.subfieldChain E hE).extendedBasis a) k ≠
      subfieldEmbedding F E V (ϖ : E) * y := by
  intro h
  have hy' : y ((𝓛.subfieldChain E hE).extendedBasis a k) ∈ (𝓛.subfieldChain E hE).lattice 0 := by
    have h := hy 0 _ (𝓛.extendedBasis_mem_lattice_zero hE a k)
    rwa [add_zero] at h
  obtain ⟨c, hc⟩ := (𝓛.subfieldChain E hE).exists_extendedBasis_repr_eq a hy' k
  generalize (𝓛.subfieldChain E hE).extendedBasis a = w at h hc
  have hl : w.repr (lineIdempotent F w k (w k)) k = 1 := by
    rw [lineIdempotent_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, one_smul,
      Module.Basis.repr_self_apply, ite_eq_left rfl]
  have hr : w.repr ((subfieldEmbedding F E V (ϖ : E) * y) (w k)) k =
      (ϖ : E) * algebraMap (subfieldIntegers F E) E c := by
    rw [Module.End.mul_apply, subfieldEmbedding_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      hc]
  rw [h, hr] at hl
  have h1 : ϖ * c = 1 := Subtype.ext hl
  exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ h1)

end Corners

end LatticeChain

section ResidueUnits

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]

/-- **Units of `𝔬_E` modulo `𝔭_E`.** For a finite extension `E/F` there is an exponent `e > 0`
prime to the residue characteristic `p` of `F` with `c ^ e ∈ 1 + ϖ 𝔬_E` for every unit `c` of
`𝔬_E`: one may take `e = q_E - 1`, where `q_E` is the order of the (finite) residue field of
`E`, a power of `p`. -/
theorem subfieldIntegers_exists_pow_eq_one_add_mul {ϖ : subfieldIntegers F E}
    (hϖ : Irreducible ϖ) :
    ∃ e : ℕ, 0 < e ∧ e.Coprime (ringChar (IsLocalRing.ResidueField 𝒪[F])) ∧
      ∀ c : (subfieldIntegers F E)ˣ, ∃ b : subfieldIntegers F E,
        (c : subfieldIntegers F E) ^ e = 1 + ϖ * b := by
  classical
  have := subfieldIntegers_isLocalHom F E
  have : Finite (IsLocalRing.ResidueField (subfieldIntegers F E)) :=
    IsLocalRing.ResidueField.finite_of_finite (R := 𝒪[F]) inferInstance
  let := Fintype.ofFinite (IsLocalRing.ResidueField (subfieldIntegers F E))
  obtain ⟨p, hp⟩ : ∃ p, p = ringChar (IsLocalRing.ResidueField 𝒪[F]) := ⟨_, rfl⟩
  rw [← hp]
  have : CharP (IsLocalRing.ResidueField 𝒪[F]) p := hp ▸ ringChar.charP _
  have hpr : p.Prime := CharP.char_is_prime (IsLocalRing.ResidueField 𝒪[F]) p
  have : CharP (IsLocalRing.ResidueField (subfieldIntegers F E)) p :=
    charP_of_injective_algebraMap
      (algebraMap (IsLocalRing.ResidueField 𝒪[F])
        (IsLocalRing.ResidueField (subfieldIntegers F E))).injective p
  have hcard := Fintype.one_lt_card (α := IsLocalRing.ResidueField (subfieldIntegers F E))
  refine ⟨Fintype.card (IsLocalRing.ResidueField (subfieldIntegers F E)) - 1, by omega, ?_, ?_⟩
  · rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
    intro hdvd
    have h0 := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField (subfieldIntegers F E)) p _).2
      hdvd
    rw [Nat.cast_sub hcard.le, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub,
      neg_eq_zero] at h0
    exact one_ne_zero h0
  · intro c
    have hres : IsLocalRing.residue (subfieldIntegers F E)
        ((c : subfieldIntegers F E) ^
          (Fintype.card (IsLocalRing.ResidueField (subfieldIntegers F E)) - 1) - 1) = 0 := by
      rw [map_sub, map_pow, map_one, FiniteField.pow_card_sub_one_eq_one _
        (c.isUnit.map (IsLocalRing.residue (subfieldIntegers F E))).ne_zero, sub_self]
    rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hres
    obtain ⟨b, hb⟩ := hres
    exact ⟨b, by rw [mul_comm ϖ b, hb, add_sub_cancel]⟩

omit [FiniteDimensional F E] in
/-- **Residue fields with at least three elements, or `𝔽₂`.** Either some `c ∈ 𝔬_E` has `c` and
`1 - c` both units (the residue field of `E` has an element other than `0` and `1`), or the
residue characteristic of `F` is `2` and every element of `𝔬_E` lies in `ϖ 𝔬_E` or in
`1 + ϖ 𝔬_E` (the residue field of `E` is `𝔽₂`). -/
theorem subfieldIntegers_residue_cases {ϖ : subfieldIntegers F E} (hϖ : Irreducible ϖ) :
    (∃ c : subfieldIntegers F E, IsUnit c ∧ IsUnit (1 - c)) ∨
      (ringChar (IsLocalRing.ResidueField 𝒪[F]) = 2 ∧
        ∀ c : subfieldIntegers F E, (∃ b, c = ϖ * b) ∨ ∃ b, c = 1 + ϖ * b) := by
  classical
  have := subfieldIntegers_isLocalHom F E
  by_cases hres : ∃ r : IsLocalRing.ResidueField (subfieldIntegers F E), r ≠ 0 ∧ r ≠ 1
  · left
    obtain ⟨r, hr0, hr1⟩ := hres
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    refine ⟨c, (IsLocalRing.residue_ne_zero_iff_isUnit c).1 hr0,
      (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_⟩
    rw [map_sub, map_one]
    exact sub_ne_zero.2 (Ne.symm hr1)
  · right
    push Not at hres
    refine ⟨?_, fun c => ?_⟩
    · have h2 : (2 : IsLocalRing.ResidueField (subfieldIntegers F E)) = 0 := by
        by_contra h
        have h1 := hres 2 h
        have h10 : (1 : IsLocalRing.ResidueField (subfieldIntegers F E)) = 0 := by
          linear_combination h1
        exact one_ne_zero h10
      have h2F : (2 : IsLocalRing.ResidueField 𝒪[F]) = 0 := by
        apply (algebraMap (IsLocalRing.ResidueField 𝒪[F])
          (IsLocalRing.ResidueField (subfieldIntegers F E))).injective
        rw [map_ofNat, map_zero, h2]
      have : CharP (IsLocalRing.ResidueField 𝒪[F]) (ringChar (IsLocalRing.ResidueField 𝒪[F])) :=
        ringChar.charP _
      have hpr := CharP.char_is_prime (IsLocalRing.ResidueField 𝒪[F])
        (ringChar (IsLocalRing.ResidueField 𝒪[F]))
      have hdvd : ringChar (IsLocalRing.ResidueField 𝒪[F]) ∣ 2 := by
        rw [← CharP.cast_eq_zero_iff (IsLocalRing.ResidueField 𝒪[F])]
        exact_mod_cast h2F
      exact (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 hdvd
    · by_cases h0 : IsLocalRing.residue (subfieldIntegers F E) c = 0
      · left
        rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at h0
        obtain ⟨b, hb⟩ := h0
        exact ⟨b, by rw [← hb, mul_comm]⟩
      · right
        have h1 : IsLocalRing.residue (subfieldIntegers F E) (c - 1) = 0 := by
          rw [map_sub, hres _ h0, map_one, sub_self]
        rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at h1
        obtain ⟨b, hb⟩ := h1
        exact ⟨b, by rw [mul_comm, hb, add_sub_cancel]⟩

end ResidueUnits

section Stratum

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- A line decomposition for a stratum with maximal centralizer order: a complete family of
orthogonal idempotents `ε i ∈ 𝔅 = 𝔄 ∩ End_{F[β]}(V)` and a unit `t ∈ 𝔅` that commutes with `β`
and stabilizes the lattice chain (`t ∈ relativeOrderNormalizer S.chain S.b`) and commutes with
every `ε i`, such that every `y ∈ B^×` is `k₁ d k₂` with `k₁, k₂ ∈ U(𝔅)` and
`d = ∑ i, ε i t ^ a i` for an antitone exponent tuple `a`, together with a system of matrix
units `e i j ∈ 𝔅` with diagonal `ε` commuting with `t`, such that each corner `ε k 𝔅 ε k`
behaves like `𝔬_{F[β]} ε k` with uniformizer `t`: for `x ∈ 𝔅`, the element `ε k x ε k` lies in
`t 𝔅` or has an inverse `y ∈ 𝔅` in the corner ring (`ε k x ε k y = ε k = y ε k x ε k`), and
`ε k ∉ t 𝔅`. Moreover `t` commutes with every element of `A` commuting with `β`, lies in the
radical `𝔓_𝔅 = 𝔅 ∩ 𝔓`, and there is an exponent `e > 0` prime to the residue characteristic
`p` of `F` such that `(ε k x ε k) ^ e ∈ ε k + t 𝔅` for all `k` and all `x, y ∈ 𝔅` with
`ε k x ε k y = ε k` (for the decomposition below, `e = q_{F[β]} - 1`). Finally, either there
are units `c, c'` with `c, c⁻¹, c', c'⁻¹ ∈ 𝔅`, commuting with every `ε i`, with `c + c' = 1`
(for the decomposition below: when `q_{F[β]} ≥ 3`, `c` lifts a residue class other than
`0, 1`), or `p = 2` and every
`ε k x ε k`, `x ∈ 𝔅`, lies in `t 𝔅` or in `ε k + t 𝔅` (when `q_{F[β]} = 2`). For the
decomposition constructed below, the `ε i` are the projections onto the lines of an
`F[β]`-basis of `V`, the `e i j` are the matrix units of that basis and `t` is a uniformizer of
`F[β]`. -/
structure IsLineDecomposition (S : Stratum 𝒪[F] F V) {R : ℕ} {ε : Fin R → A}
    (hε : CompleteOrthogonalIdempotents ε) (t : G) : Prop where
  mem_centralizerLattice : ∀ i, ε i ∈ centralizerLattice S.chain S.b 0
  commute : ∀ i, Commute (t : A) (ε i)
  mem_relativeOrderNormalizer : t ∈ relativeOrderNormalizer S.chain S.b
  val_mem_centralizerLattice : (t : A) ∈ centralizerLattice S.chain S.b 0
  cartan : ∀ y ∈ centralizerUnitGroup S.b, ∃ a : Fin R → ℤ, Antitone a ∧
    ∃ k₁ ∈ relativeUnitFiltration S.chain S.b 0, ∃ k₂ ∈ relativeUnitFiltration S.chain S.b 0,
      y = k₁ * diagonalUnit hε commute a * k₂
  matrixUnits : ∃ e : Fin R → Fin R → A, IsMatrixUnits ε e ∧
    (∀ i j, e i j ∈ centralizerLattice S.chain S.b 0) ∧ ∀ i j, Commute (t : A) (e i j)
  local_corner : ∀ k, ∀ x ∈ centralizerLattice S.chain S.b 0,
    (∃ y ∈ centralizerLattice S.chain S.b 0, ε k * x * ε k = (t : A) * y) ∨
      ∃ y ∈ centralizerLattice S.chain S.b 0, ε k * x * ε k * y = ε k ∧ y * (ε k * x * ε k) = ε k
  idem_ne_mul : ∀ k, ∀ y ∈ centralizerLattice S.chain S.b 0, ε k ≠ (t : A) * y
  commute_centralizer : ∀ x : A, Commute S.b x → Commute (t : A) x
  val_mem_centralizerLattice_one : (t : A) ∈ centralizerLattice S.chain S.b 1
  corner_pow : ∃ e : ℕ, 0 < e ∧ e.Coprime (ringChar (IsLocalRing.ResidueField 𝒪[F])) ∧
    ∀ k, ∀ x ∈ centralizerLattice S.chain S.b 0, ∀ y ∈ centralizerLattice S.chain S.b 0,
      ε k * x * ε k * y = ε k →
        ∃ z ∈ centralizerLattice S.chain S.b 0, (ε k * x * ε k) ^ e = ε k + (t : A) * z
  residue_cases :
    (∃ c c' : G, (c : A) ∈ centralizerLattice S.chain S.b 0 ∧
      ((c⁻¹ : G) : A) ∈ centralizerLattice S.chain S.b 0 ∧
      (c' : A) ∈ centralizerLattice S.chain S.b 0 ∧
      ((c'⁻¹ : G) : A) ∈ centralizerLattice S.chain S.b 0 ∧
      (∀ l, Commute (c : A) (ε l)) ∧ (∀ l, Commute (c' : A) (ε l)) ∧ (c : A) + c' = 1) ∨
    (ringChar (IsLocalRing.ResidueField 𝒪[F]) = 2 ∧
      ∀ k, ∀ x ∈ centralizerLattice S.chain S.b 0,
        (∃ y ∈ centralizerLattice S.chain S.b 0, ε k * x * ε k = (t : A) * y) ∨
          ∃ y ∈ centralizerLattice S.chain S.b 0, ε k * x * ε k = ε k + (t : A) * y)

set_option linter.style.haveILetI false in
set_option synthInstance.maxHeartbeats 40000 in
set_option maxHeartbeats 1000000 in
/-- **Line decompositions exist for a maximal centralizer order.** If the chain period of a
pure stratum equals `e(F[β]|F)`, then the projections onto the lines of the `F[β]`-basis
extending an `𝔬_{F[β]}`-basis of the zeroth lattice, together with a uniformizer of `F[β]`,
form a line decomposition. -/
theorem Stratum.exists_isLineDecomposition (S : Stratum 𝒪[F] F V) (hS : S.IsPure)
    (hper : S.chain.period = elementRamificationIndex F S.b) :
    ∃ (R : ℕ) (ε : Fin R → A) (hε : CompleteOrthogonalIdempotents ε) (t : G),
      IsLineDecomposition S hε t := by
  letI := hS.1.fst.toField
  haveI : FiniteDimensional F (elementAlgebra S.b) :=
    S.chain.finiteDimensional_subfield (elementAlgebra S.b)
  haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
  haveI := subfieldIntegers_isFractionRing F (elementAlgebra S.b)
  let E := elementAlgebra S.b
  have hper' : S.chain.period = subfieldRamificationIndex F E := by
    rw [hper, elementRamificationIndex, dite_eq_left_of_eq_true (eq_true hS.1.fst)]
  let C := S.chain.subfieldChain E hS.1.snd
  have hC1 : C.period = 1 := S.chain.subfieldChain_period_eq_one E hS.1.snd hper'
  obtain ⟨R, ⟨a⟩⟩ := C.exists_basis_latticeZero
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  let w := C.extendedBasis a
  let ε := lineIdempotent F w
  have hε : CompleteOrthogonalIdempotents ε := completeOrthogonalIdempotents_lineIdempotent F w
  let u : Eˣ := subfieldIntegerUnit E hϖ.ne_zero
  let t : G := subfieldUnits F E V u
  have hβ : subfieldEmbedding F E V ⟨S.b, Algebra.self_mem_adjoin_singleton F S.b⟩ = S.b := rfl
  have hcomm (c : E) (i : Fin R) : Commute (subfieldEmbedding F E V c) (ε i) :=
    commute_subfieldEmbedding_lineIdempotent F w c i
  have ht : ∀ i, Commute (t : A) (ε i) := fun i => hcomm (u : E) i
  have hεβ (i : Fin R) : Commute S.b (ε i) := hβ ▸ hcomm _ i
  -- membership of `ε i` in `𝔅`
  have hεorder (i : Fin R) : ε i ∈ S.chain.endFiltration 0 := by
    have hx := C.mem_order.1 (C.lineProjection_mem_order a hC1 i)
    intro j v hv
    rw [add_zero]
    exact hx j v hv
  have hεB (i : Fin R) : ε i ∈ centralizerLattice S.chain S.b 0 := by
    refine ⟨hεorder i, ?_⟩
    change S.b * ε i - ε i * S.b = 0
    rw [(hεβ i).eq, sub_self]
  -- the matrix units
  have hemorder (i j : Fin R) : lineMatrixUnit F w i j ∈ S.chain.endFiltration 0 := by
    have hx := C.mem_order.1 (C.basisMatrixUnit_mem_order a hC1 i j)
    intro l v hv
    rw [add_zero]
    exact hx l v hv
  have hemB (i j : Fin R) : lineMatrixUnit F w i j ∈ centralizerLattice S.chain S.b 0 := by
    refine ⟨hemorder i j, ?_⟩
    · change S.b * lineMatrixUnit F w i j - lineMatrixUnit F w i j * S.b = 0
      rw [(hβ ▸ commute_subfieldEmbedding_lineMatrixUnit F w _ i j :
        Commute S.b (lineMatrixUnit F w i j)).eq, sub_self]
  -- the uniformizer
  have htβ : Commute S.b (t : A) := hβ ▸ (Commute.all _ _).map (subfieldEmbedding F E V)
  have htorder : (t : A) ∈ S.chain.endFiltration 0 := by
    intro j v hv
    rw [add_zero]
    change (u : E) • v ∈ S.chain.lattice j
    have h := (C.lattice j).smul_mem ϖ ((S.chain.mem_subfieldChain_lattice E hS.1.snd j v).2 hv)
    exact h
  -- the corners `ε k 𝔅 ε k = 𝔬_E ε k`
  have hembO (c : subfieldIntegers F E) :
      subfieldEmbedding F E V (c : E) ∈ S.chain.endFiltration 0 := by
    intro j v hv
    rw [add_zero]
    change (c : E) • v ∈ S.chain.lattice j
    have h := (C.lattice j).smul_mem c ((S.chain.mem_subfieldChain_lattice E hS.1.snd j v).2 hv)
    exact h
  have hOB (c : subfieldIntegers F E) (i : Fin R) :
      subfieldEmbedding F E V (c : E) * ε i ∈ centralizerLattice S.chain S.b 0 := by
    refine ⟨?_, ?_⟩
    · have h := S.chain.mul_mem_endFiltration (hembO c) (hεorder i)
      rwa [add_zero] at h
    · have hc : Commute S.b (subfieldEmbedding F E V (c : E)) :=
        hβ ▸ (Commute.all _ _).map (subfieldEmbedding F E V)
      change S.b * (subfieldEmbedding F E V (c : E) * ε i) -
        subfieldEmbedding F E V (c : E) * ε i * S.b = 0
      rw [sub_eq_zero, (hc.mul_right (hεβ i)).eq]
  have hcorner (k : Fin R) {x : A} (hx : x ∈ centralizerLattice S.chain S.b 0) :
      ∃ c : subfieldIntegers F E, ε k * x * ε k = subfieldEmbedding F E V (c : E) * ε k :=
    S.chain.exists_lineCorner_eq hS.1.snd a hx.1
      (elementAlgebra_map_smul_of_commute F (sub_eq_zero.1 hx.2)) k
  have hembB (c : subfieldIntegers F E) :
      subfieldEmbedding F E V (c : E) ∈ centralizerLattice S.chain S.b 0 := by
    refine ⟨hembO c, ?_⟩
    have hc : Commute S.b (subfieldEmbedding F E V (c : E)) :=
      hβ ▸ (Commute.all _ _).map (subfieldEmbedding F E V)
    change S.b * subfieldEmbedding F E V (c : E) - subfieldEmbedding F E V (c : E) * S.b = 0
    rw [hc.eq, sub_self]
  refine ⟨R, ε, hε, t, ⟨hεB, ht, ⟨htβ, hS.1.snd u⟩, ⟨htorder, ?_⟩, ?_,
    ⟨lineMatrixUnit F w, isMatrixUnits_lineMatrixUnit F w, hemB,
      fun i j => commute_subfieldEmbedding_lineMatrixUnit F w (u : E) i j⟩, ?_, ?_, ?_, ?_, ?_,
      ?_⟩⟩
  · change S.b * (t : A) - (t : A) * S.b = 0
    rw [htβ.eq, sub_self]
  · intro y hy
    obtain ⟨lam, hlam, k₁, hk₁, k₂, hk₂, d, hd, hyd⟩ :=
      S.exists_centralizer_cartan hS hper a hϖ y hy
    refine ⟨lam, hlam, k₁, hk₁, k₂, hk₂, ?_⟩
    rw [hyd]
    congr 2
    refine Units.ext (LinearMap.ext fun v => ?_)
    change (d : Module.End E V) v = (∑ i, ε i * ((t ^ lam i : G) : A)) v
    have hpow (i : Fin R) (x : V) : ((t ^ lam i : G) : A) x = (ϖ : E) ^ lam i • x := by
      rw [← map_zpow]
      change ((u ^ lam i : Eˣ) : E) • x = _
      rw [Units.val_zpow_eq_zpow_val]
      rfl
    conv_lhs => rw [← w.sum_repr v]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hd i, Module.End.mul_apply, hpow, lineIdempotent_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul, smul_smul, mul_comm]
  · -- the corners `ε k 𝔅 ε k = 𝔬_E ε k`
    intro k x hx
    have hxβ : Commute S.b x := sub_eq_zero.1 hx.2
    obtain ⟨c, hc⟩ := S.chain.exists_lineCorner_eq hS.1.snd a hx.1
      (elementAlgebra_map_smul_of_commute F hxβ) k
    have hc' : ε k * x * ε k = subfieldEmbedding F E V (c : E) * ε k := hc
    rw [hc']
    by_cases hcu : IsUnit c
    · right
      obtain ⟨c', rfl⟩ := hcu
      have h1 : ((c' : subfieldIntegers F E) : E) *
          (((c'⁻¹ : (subfieldIntegers F E)ˣ) : subfieldIntegers F E) : E) = 1 :=
        congrArg Subtype.val c'.mul_inv
      have h2 : (((c'⁻¹ : (subfieldIntegers F E)ˣ) : subfieldIntegers F E) : E) *
          ((c' : subfieldIntegers F E) : E) = 1 :=
        congrArg Subtype.val c'.inv_mul
      refine ⟨subfieldEmbedding F E V
        (((c'⁻¹ : (subfieldIntegers F E)ˣ) : subfieldIntegers F E) : E) * ε k, hOB _ k, ?_, ?_⟩
      · rw [(hcomm _ k).symm.mul_mul_mul_comm, ← map_mul, h1, map_one, one_mul,
          (hε.idem k).eq]
      · rw [(hcomm _ k).symm.mul_mul_mul_comm, ← map_mul, h2, map_one, one_mul,
          (hε.idem k).eq]
    · left
      have hmem : c ∈ IsLocalRing.maximalIdeal (subfieldIntegers F E) :=
        (IsLocalRing.mem_maximalIdeal c).2 hcu
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmem
      obtain ⟨c', rfl⟩ := hmem
      refine ⟨subfieldEmbedding F E V (c' : E) * ε k, hOB c' k, ?_⟩
      change _ = subfieldEmbedding F E V (ϖ : E) * _
      rw [← mul_assoc, ← map_mul, mul_comm (ϖ : E)]
      rfl
  · intro k y hy
    exact S.chain.lineIdempotent_ne_mul hS.1.snd a hϖ hy.1 k
  · -- `t` commutes with `B`
    intro x hx
    refine LinearMap.ext fun v => ?_
    change (u : E) • x v = x ((u : E) • v)
    rw [elementAlgebra_map_smul_of_commute F hx]
  · -- `t ∈ 𝔓_𝔅`
    refine ⟨?_, ?_⟩
    · have hmax : ϖ ∈ subfieldMaximalIdeal F E := by
        rw [subfieldMaximalIdeal_eq]
        exact (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
      exact GradedCentralizer.embedding_mem_endFiltration_one S.chain hS.1.snd hϖ hmax
    · change S.b * (t : A) - (t : A) * S.b = 0
      rw [htβ.eq, sub_self]
  · -- units of the corner rings modulo `t`
    obtain ⟨e, he0, hep, hpow⟩ := subfieldIntegers_exists_pow_eq_one_add_mul F E hϖ
    refine ⟨e, he0, hep, fun k x hx y hy hxy => ?_⟩
    obtain ⟨c, hc⟩ := hcorner k hx
    obtain ⟨c', hc'⟩ := hcorner k hy
    have hidem : ε k * ε k = ε k := (hε.idem k).eq
    -- `c c' = 1`
    have h1 : subfieldEmbedding F E V ((c : E) * (c' : E)) * ε k = ε k := by
      calc subfieldEmbedding F E V ((c : E) * (c' : E)) * ε k
          = (subfieldEmbedding F E V (c : E) * ε k) * (subfieldEmbedding F E V (c' : E) * ε k) := by
            rw [map_mul, (hcomm _ k).symm.mul_mul_mul_comm, hidem]
        _ = (ε k * x * ε k * y) * ε k := by
            rw [← hc, ← hc']
            simp only [mul_assoc]
            rw [← mul_assoc (ε k) (ε k) (y * ε k), hidem]
        _ = ε k := by rw [hxy, hidem]
    have hwk : ε k (w k) = w k := by
      rw [lineIdempotent_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, one_smul]
    have h2 : ((c : E) * (c' : E)) • w k = w k := by
      have h := LinearMap.congr_fun h1 (w k)
      rwa [Module.End.mul_apply, hwk, subfieldEmbedding_apply] at h
    have h3 : c * c' = 1 := by
      apply Subtype.ext
      have h4 : ((c : E) * (c' : E) - 1) • w k = 0 := by rw [sub_smul, one_smul, h2, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right (w.ne_zero k))
    obtain ⟨b, hb⟩ := hpow ⟨c, c', h3, by rw [mul_comm, h3]⟩
    refine ⟨subfieldEmbedding F E V (b : E) * ε k, hOB b k, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    have hb' : ((c : E)) ^ (m + 1) = 1 + (ϖ : E) * (b : E) := congrArg Subtype.val hb
    rw [hc, (hcomm _ k).mul_pow, (hε.idem k).pow_succ_eq, ← map_pow, hb', map_add, map_one,
      add_mul, one_mul, map_mul, mul_assoc]
    rfl
  · -- the residue field of `𝔬_E`: an element other than `0, 1`, or `𝔽₂`
    rcases subfieldIntegers_residue_cases F E hϖ with ⟨c, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩ | ⟨h2, hcases⟩
    · left
      let φ : subfieldIntegers F E →+* A :=
        (subfieldEmbedding F E V).toRingHom.comp (subfieldIntegers F E).val.toRingHom
      have hφ (x : subfieldIntegers F E) : φ x = subfieldEmbedding F E V (x : E) := rfl
      refine ⟨Units.map φ.toMonoidHom u₀, Units.map φ.toMonoidHom u₁, ?_, ?_, ?_, ?_,
        fun l => ?_, fun l => ?_, ?_⟩
      · exact hembB _
      · exact hembB _
      · exact hembB _
      · exact hembB _
      · exact hcomm _ l
      · exact hcomm _ l
      · change φ u₀ + φ u₁ = 1
        rw [← φ.map_add, hu₀, hu₁, add_sub_cancel, φ.map_one]
    · right
      refine ⟨h2, fun k x hx => ?_⟩
      obtain ⟨c, hc⟩ := hcorner k hx
      rw [hc]
      rcases hcases c with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · left
        refine ⟨subfieldEmbedding F E V (b : E) * ε k, hOB b k, ?_⟩
        change _ = subfieldEmbedding F E V (ϖ : E) * _
        rw [← mul_assoc, ← map_mul]
        rfl
      · right
        refine ⟨subfieldEmbedding F E V (b : E) * ε k, hOB b k, ?_⟩
        change _ = ε k + subfieldEmbedding F E V (ϖ : E) * _
        have hcoe : ((1 + ϖ * b : subfieldIntegers F E) : E) = 1 + (ϖ : E) * (b : E) := rfl
        rw [hcoe, map_add, map_one, map_mul, add_mul, one_mul, mul_assoc]

end Stratum

end Langlands.BushnellKutzko
