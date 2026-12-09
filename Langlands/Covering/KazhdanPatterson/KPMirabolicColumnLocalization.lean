import Langlands.AllFieldBZ.Representation.Derivative.MinusVanishing
import Langlands.Representation.Jacquet.LocalizationExactnessProof

/-! # Character localization on the mirabolic column

The coordinate characters of the last column jointly detect vectors in any smooth
representation of that column. The finite-box argument for mirabolic minus functors
applies to the column action itself, including actions on quotients of representations
of a cover. Compact character averaging also cuts off the other column characters.
-/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicColumn

open GeneralLinear.Mirabolic HarmonicAnalysis Topology
open Jacquet.Localization Compact
open Langlands.AllFieldBZ (LocalFieldPackage)
open Langlands.Derivative.Mirabolic (sum_out_eq_zero)
open Langlands.AllFieldBZ.Derivative.Mirabolic (latticeBox radicalBox radicalBox_mono
  isOpen_latticeBox isCompact_latticeBox isCompact_radicalBox coordinateCharacter coordinateCharacter_apply
  coordinateCharacter_eq_one coordinateCharacter_eq_of_sub_mem isOpen_ker_coordinateCharacter
  exists_mem_latticeBox exists_latticeBox_subset finite_latticeBox_quotient
  character_dotProduct_eq_one mem_latticeBox_of_forall_character_eq_one)
open scoped Matrix

universe u v w

section Averaging

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Y : Type w} [AddCommGroup Y] [Module ℂ Y]
  (τ : Representation ℂ A V) (hτ : IsSmooth τ) (χ : A →* ℂˣ)
  (hχ : IsOpen (χ.ker : Set A))

/-- The full twisted relation submodule for an action of the column group. -/
abbrev fullRelations (τ : Representation ℂ A V) (χ : A →* ℂˣ) : Submodule ℂ V :=
  relations τ ⊤ (χ.comp (⊤ : Subgroup A).subtype)

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem sub_mem_fullRelations (a : A) (x : V) :
    τ a x - (χ a : ℂ) • x ∈ fullRelations τ χ :=
  sub_mem_relations τ ⊤ _ ⟨a, Subgroup.mem_top a⟩ x

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem fullRelations_le_ker (q : V →ₗ[ℂ] Y)
    (hq : ∀ a x, q (τ a x) = (χ a : ℂ) • q x) : fullRelations τ χ ≤ LinearMap.ker q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, x⟩, rfl⟩
  change (τ a x - (χ a : ℂ) • x) ∈ LinearMap.ker q
  rw [LinearMap.mem_ker, map_sub, map_smul]
  exact sub_eq_zero.mpr (hq a x)

omit [IsTopologicalGroup A] in
include hτ hχ in
private theorem smooth_inverse_twist : IsSmooth (twist χ⁻¹ τ) := by
  apply (isSmooth_twist_iff χ⁻¹ τ ?_).mpr hτ
  convert hχ using 1
  ext a
  simp

/-- Averaging the inverse twist projects onto the chosen character on a compact open subgroup. -/
def columnAverage (K : OpenSubgroup A) (hK : IsCompact (K : Set A)) : V →ₗ[ℂ] V :=
  averageMap (twist χ⁻¹ τ) (smooth_inverse_twist τ hτ χ hχ) K hK

omit [TopologicalSpace A] [IsTopologicalGroup A] in
private theorem inverse_twist_apply (a : A) (x : V) :
    twist χ⁻¹ τ a x = (χ a : ℂ)⁻¹ • τ a x := by
  simp [twist, Units.val_inv_eq_inv_val]

theorem map_columnAverage (K : OpenSubgroup A) (hK : IsCompact (K : Set A))
    (q : V →ₗ[ℂ] Y) (x : V) (hq : ∀ a ∈ K, q (τ a x) = (χ a : ℂ) • q x) :
    q (columnAverage τ hτ χ hχ K hK x) = q x := by
  let π := (twist χ⁻¹ τ).comp K.toSubgroup.subtype
  let := finite_orbit_of_smooth (twist χ⁻¹ τ) (smooth_inverse_twist τ hτ χ hχ) K hK x
  change q (orbitMean π x) = q x
  classical
  let := Fintype.ofFinite (orbit π x)
  have he (y : orbit π x) : q y.val = q x := by
    obtain ⟨a, ha⟩ := y.property
    rw [← ha]
    change q (twist χ⁻¹ τ a x) = q x
    rw [inverse_twist_apply, map_smul, hq a a.property, smul_smul,
      inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  have hcard : (Fintype.card (orbit π x) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [orbitMean_eq_smul_sum, map_smul, map_sum]
  simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

theorem map_columnAverage_eq_zero (K : OpenSubgroup A) (hK : IsCompact (K : Set A))
    {η : A →* ℂˣ} (q : V →ₗ[ℂ] Y) (x : V)
    (hq : ∀ a y, q (τ a y) = (η a : ℂ) • q y) {a : A} (ha : a ∈ K) (hne : η a ≠ χ a) :
    q (columnAverage τ hτ χ hχ K hK x) = 0 := by
  let y := columnAverage τ hτ χ hχ K hK x
  have hy : twist χ⁻¹ τ a y = y :=
    (averageMap_mem_fixedVectors (twist χ⁻¹ τ) (smooth_inverse_twist τ hτ χ hχ) K hK x)
      ⟨a, ha⟩
  rw [inverse_twist_apply] at hy
  have hy' := congrArg q hy
  rw [map_smul, hq, smul_smul] at hy'
  have hcoef : (χ a : ℂ)⁻¹ * (η a : ℂ) - 1 ≠ 0 := by
    intro h
    apply hne
    apply Units.ext
    have he := congrArg (fun z : ℂ => (χ a : ℂ) * z) (sub_eq_zero.mp h)
    rwa [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul, mul_one] at he
  apply (smul_eq_zero.mp (show ((χ a : ℂ)⁻¹ * (η a : ℂ) - 1) • q y = 0 by
    rw [sub_smul, one_smul, hy', sub_self])).resolve_left hcoef

private theorem columnAverage_congr (K : OpenSubgroup A) (hK : IsCompact (K : Set A))
    {η : A →* ℂˣ} (hη : IsOpen (η.ker : Set A))
    (h : ∀ a ∈ K, χ a = η a) (x : V) :
    columnAverage τ hτ χ hχ K hK x = columnAverage τ hτ η hη K hK x := by
  have he : (twist χ⁻¹ τ).comp K.toSubgroup.subtype =
      (twist η⁻¹ τ).comp K.toSubgroup.subtype := by
    ext a y
    change twist χ⁻¹ τ a y = twist η⁻¹ τ a y
    rw [inverse_twist_apply, inverse_twist_apply, h a a.property]
  change orbitMean _ x = orbitMean _ x
  rw [he]

private theorem eventually_columnAverage_eq_zero (K : ℕ → OpenSubgroup A)
    (hK : ∀ j, IsCompact (K j : Set A)) (hmono : Monotone K)
    (hcover : ∀ a : A, ∃ j, a ∈ K j) {x : V} (hx : x ∈ fullRelations τ χ) :
    ∃ j, ∀ k ≥ j, columnAverage τ hτ χ hχ (K k) (hK k) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a, y⟩, rfl⟩ := hz
    obtain ⟨j, hj⟩ := hcover a
    refine ⟨j, fun k hkj => ?_⟩
    let b : K k := ⟨a, hmono hkj hj⟩
    let π := (twist χ⁻¹ τ).comp (K k).toSubgroup.subtype
    have htr : τ a y = (χ a : ℂ) • π b y := by
      change τ a y = (χ a : ℂ) • twist χ⁻¹ τ a y
      rw [inverse_twist_apply, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
    change columnAverage τ hτ χ hχ (K k) (hK k) (τ a y - (χ a : ℂ) • y) = 0
    rw [map_sub, htr, map_smul, map_smul]
    change (χ a : ℂ) • orbitMean π (π b y) - (χ a : ℂ) • orbitMean π y = 0
    rw [orbitMean_apply, sub_self]
  | zero => exact ⟨0, fun _ _ => map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨j, hj⟩ := hy
    obtain ⟨l, hl⟩ := hz
    refine ⟨max j l, fun k hk => ?_⟩
    rw [map_add, hj k (le_max_left _ _ |>.trans hk), hl k (le_max_right _ _ |>.trans hk), add_zero]
  | smul c y _ hy =>
    obtain ⟨j, hj⟩ := hy
    exact ⟨j, fun k hk => by rw [map_smul, hj k hk, smul_zero]⟩

end Averaging

section Detection

variable {P : LocalFieldPackage.{u}} (T : P.TopologicalData)
  (ψ : @UnitaryAdditiveCharacter P.Carrier _ T.topology)
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A vector fixed by the radical box of level `l`, whose twisted averages over the
radical box of level `M` vanish for every coordinate character of the dual box of level
`n(ψ) - l`, is zero. -/
private theorem eq_zero_of_forall_average_eq_zero (m : ℕ)
    (ρ : Representation ℂ (radical (m + 1) P.Carrier) V) (x : V) (l M : ℤ) :
    letI := T.topology
    haveI := T.generalLinearTopologicalGroup (m + 1 + 1)
    ∀ hρ : IsSmooth ρ,
      (∀ u : radical (m + 1) P.Carrier,
        radicalCoordinates u ∈ latticeBox T (m + 1) l → ρ u x = x) →
      (∀ a ∈ latticeBox T (m + 1) (T.additiveConductor ψ - l),
        columnAverage ρ hρ (coordinateCharacter T ψ m a) (isOpen_ker_coordinateCharacter T ψ m a) (radicalBox T m M)
          (isCompact_radicalBox T m M) x = 0) →
      x = 0 := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.generalLinearTopologicalGroup (m + 1 + 1)
  intro hρ hx havg
  let N := radical (m + 1) P.Carrier
  let H := radicalBox T m M
  have : CompactSpace H := isCompact_iff_compactSpace.mp (isCompact_radicalBox T m M)
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup (H : Subgroup N))
  let K : Subgroup H := (radicalBox T m l).toSubgroup.comap (H : Subgroup N).subtype
  have hKopen : IsOpen (K : Set H) :=
    (radicalBox T m l).isOpen.preimage continuous_subtype_val
  have : Finite (H ⧸ K) := Subgroup.quotient_finite_of_isOpen K hKopen
  let := Fintype.ofFinite (H ⧸ K)
  let B := latticeBox T (m + 1) (T.additiveConductor ψ - l)
  let L := (latticeBox T (m + 1) (T.additiveConductor ψ - M)).addSubgroupOf B
  have : Finite (B ⧸ L) := finite_latticeBox_quotient T (m + 1) _ _
  let := Fintype.ofFinite (B ⧸ L)
  -- Each average as a normalized sum over `H ⧸ K`.
  have hsum : ∀ a ∈ B, columnAverage ρ hρ (coordinateCharacter T ψ m a) (isOpen_ker_coordinateCharacter T ψ m a) H
      (isCompact_radicalBox T m M) x =
      (Fintype.card (H ⧸ K) : ℂ)⁻¹ • ∑ c : H ⧸ K,
        ψ.complex (-(a ⬝ᵥ radicalCoordinates ((Quotient.out c : H) : N))) •
          ρ ((Quotient.out c : H) : N) x := by
    intro a ha
    let χ := coordinateCharacter T ψ m a
    let π := (twist χ⁻¹ ρ).comp H.toSubgroup.subtype
    let := finite_orbit_of_smooth (twist χ⁻¹ ρ)
      (smooth_inverse_twist ρ hρ χ (isOpen_ker_coordinateCharacter T ψ m a)) H
      (isCompact_radicalBox T m M) x
    change orbitMean π x = _
    rw [orbitMean_eq_quotient_sum π x K]
    · refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
      change twist χ⁻¹ ρ ((Quotient.out c : H) : N) x = _
      rw [inverse_twist_apply, coordinateCharacter_apply, AddChar.map_neg_eq_inv]
    · intro k hk
      change twist χ⁻¹ ρ (k : N) x = x
      rw [inverse_twist_apply, coordinateCharacter_eq_one T ψ m ha (k : N) hk,
        Units.val_one, inv_one, one_smul]
      exact hx _ hk
  -- The character sum over the dual box detects the coset of `K`.
  have hchar : ∀ c : H ⧸ K,
      (∑ b : B ⧸ L, ψ.complex (-(((Quotient.out b : B) : Fin (m + 1) → P.Carrier) ⬝ᵥ
          radicalCoordinates ((Quotient.out c : H) : N)))) •
        ρ ((Quotient.out c : H) : N) x =
      if c = QuotientGroup.mk 1 then (Fintype.card (B ⧸ L) : ℂ) • x else 0 := by
    intro c
    have hyM : radicalCoordinates ((Quotient.out c : H) : N) ∈ latticeBox T (m + 1) M :=
      (Quotient.out c).property
    split_ifs with hc
    · have hk : Quotient.out c ∈ K := by
        have h' : (QuotientGroup.mk (Quotient.out c) : H ⧸ K) = QuotientGroup.mk 1 := by
          rw [QuotientGroup.out_eq', hc]
        have h'' := QuotientGroup.eq.mp h'
        rw [mul_one] at h''
        exact K.inv_mem_iff.mp h''
      rw [show ρ ((Quotient.out c : H) : N) x = x from hx _ hk]
      congr 1
      have hone : ∀ b : B ⧸ L, ψ.complex (-(((Quotient.out b : B) : Fin (m + 1) → P.Carrier) ⬝ᵥ
          radicalCoordinates ((Quotient.out c : H) : N))) = 1 := by
        intro b
        rw [AddChar.map_neg_eq_inv, UnitaryAdditiveCharacter.complex_apply,
          character_dotProduct_eq_one T ψ (Quotient.out b).property
            (show radicalCoordinates ((Quotient.out c : H) : N) ∈ latticeBox T (m + 1) l from hk),
          Circle.coe_one, inv_one]
      rw [Finset.sum_congr rfl fun b _ => hone b, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    · have hk : Quotient.out c ∉ K := by
        intro hk
        apply hc
        rw [← QuotientGroup.out_eq' c]
        refine QuotientGroup.eq.mpr ?_
        rw [mul_one]
        exact K.inv_mem hk
      set y := radicalCoordinates ((Quotient.out c : H) : N)
      obtain ⟨b₀, hb₀, hψb₀⟩ : ∃ b₀ ∈ B, ψ (b₀ ⬝ᵥ y) ≠ 1 := by
        by_contra hcon
        push Not at hcon
        have hy := mem_latticeBox_of_forall_character_eq_one T ψ hcon
        rw [sub_sub_cancel] at hy
        exact hk hy
      let f : B →+ P.Carrier :=
        { toFun := fun b => -((b : Fin (m + 1) → P.Carrier) ⬝ᵥ y)
          map_zero' := by simp
          map_add' := fun b b' => by
            simp only [AddSubgroup.coe_add, add_dotProduct, neg_add] }
      let φ : AddChar B ℂ := ψ.complex.compAddMonoidHom f
      have hφL : ∀ b ∈ L, φ b = 1 := by
        intro b hb
        change ψ.complex (-((b : Fin (m + 1) → P.Carrier) ⬝ᵥ y)) = 1
        rw [AddChar.map_neg_eq_inv, UnitaryAdditiveCharacter.complex_apply,
          character_dotProduct_eq_one T ψ (AddSubgroup.mem_addSubgroupOf.mp hb) hyM,
          Circle.coe_one, inv_one]
      have hφ₀ : φ ⟨b₀, hb₀⟩ ≠ 1 := by
        change ψ.complex (-(b₀ ⬝ᵥ y)) ≠ 1
        rw [AddChar.map_neg_eq_inv, UnitaryAdditiveCharacter.complex_apply, inv_ne_one]
        intro h
        exact hψb₀ (Circle.ext (h.trans Circle.coe_one.symm))
      have h0 := sum_out_eq_zero L φ hφL hφ₀
      change (∑ b : B ⧸ L, φ (Quotient.out b)) • _ = 0
      rw [h0, zero_smul]
  -- Summing the vanishing averages over the dual box.
  have h0 : ∑ b : B ⧸ L, columnAverage ρ hρ (coordinateCharacter T ψ m (Quotient.out b : B))
      (isOpen_ker_coordinateCharacter T ψ m (Quotient.out b : B)) H
      (isCompact_radicalBox T m M) x = 0 :=
    Finset.sum_eq_zero fun b _ => havg _ (Quotient.out b).property
  rw [Finset.sum_congr rfl fun b _ => hsum _ (Quotient.out b).property, ← Finset.smul_sum,
    Finset.sum_comm] at h0
  simp_rw [← Finset.sum_smul] at h0
  rw [Finset.sum_congr rfl fun c _ => hchar c] at h0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul] at h0
  refine (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (inv_ne_zero ?_) ?_)
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- If each coordinate character eventually kills `x` under the radical-box averages,
then a single level kills `x` for all characters of a given dual box. -/
private theorem exists_forall_average_eq_zero (m : ℕ)
    (ρ : Representation ℂ (radical (m + 1) P.Carrier) V) (x : V) (A : ℤ) :
    letI := T.topology
    haveI := T.generalLinearTopologicalGroup (m + 1 + 1)
    ∀ hρ : IsSmooth ρ,
      (∀ a : Fin (m + 1) → P.Carrier, ∃ M : ℤ,
        columnAverage ρ hρ (coordinateCharacter T ψ m a) (isOpen_ker_coordinateCharacter T ψ m a) (radicalBox T m M)
          (isCompact_radicalBox T m M) x = 0) →
      ∃ M : ℤ, ∀ a ∈ latticeBox T (m + 1) A,
        columnAverage ρ hρ (coordinateCharacter T ψ m a) (isOpen_ker_coordinateCharacter T ψ m a) (radicalBox T m M)
          (isCompact_radicalBox T m M) x = 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.generalLinearTopologicalGroup (m + 1 + 1)
  intro hρ h
  choose M hM using h
  let U : (Fin (m + 1) → P.Carrier) → Set (Fin (m + 1) → P.Carrier) := fun a =>
    {a' | a' - a ∈ latticeBox T (m + 1) (T.additiveConductor ψ - M a)}
  have hUopen : ∀ a, IsOpen (U a) := fun a =>
    (isOpen_latticeBox T (m + 1) _).preimage (continuous_id.sub continuous_const)
  have hcover : (latticeBox T (m + 1) A : Set (Fin (m + 1) → P.Carrier)) ⊆ ⋃ a, U a :=
    fun a _ => Set.mem_iUnion.mpr ⟨a, by
      show a - a ∈ latticeBox T (m + 1) (T.additiveConductor ψ - M a)
      rw [sub_self]
      exact zero_mem _⟩
  obtain ⟨t, ht⟩ := (isCompact_latticeBox T (m + 1) A).elim_finite_subcover U hUopen hcover
  obtain ⟨M₀, hM₀⟩ := (t.image M).bddAbove
  refine ⟨M₀, fun a' ha' => ?_⟩
  obtain ⟨a, hat, ha'a⟩ := Set.mem_iUnion₂.mp (ht ha')
  have hle : M a ≤ M₀ := hM₀ (Finset.mem_coe.mpr (Finset.mem_image_of_mem M hat))
  let χ := coordinateCharacter T ψ m a'
  have hχ := isOpen_ker_coordinateCharacter T ψ m a'
  have hz : columnAverage ρ hρ χ hχ (radicalBox T m (M a))
      (isCompact_radicalBox T m (M a)) x = 0 := by
    rw [columnAverage_congr ρ hρ χ hχ _ _ (isOpen_ker_coordinateCharacter T ψ m a)
      (fun n hn => coordinateCharacter_eq_of_sub_mem T ψ m ha'a n hn) x]
    exact hM a
  apply (Compact.averageMap_eq_zero_iff _ _ _ _ _).mpr
  have hz' := (Compact.averageMap_eq_zero_iff _ _ _ _ _).mp hz
  exact (Submodule.span_le.mpr (by
      rintro _ ⟨⟨u, z⟩, rfl⟩
      exact Representation.Coinvariants.sub_mem_ker
        (ρ := (twist χ⁻¹ ρ).comp (radicalBox T m M₀).toSubgroup.subtype)
          ⟨u.val, radicalBox_mono T m hle u.property⟩ z)) hz'

/-- The trivial and nontrivial coordinate characters jointly detect the vectors of a smooth
last-column representation. The argument uses the dual lattice boxes of finite Fourier inversion. -/
theorem eq_zero_of_forall_mem_fullRelations (m : ℕ)
    (τ : Representation ℂ (radical (m + 1) P.Carrier) V) (x : V) :
    letI := T.topology
    ∀ (_ : IsSmooth τ),
      (∀ a, x ∈ fullRelations τ (coordinateCharacter T ψ m a)) → x = 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.generalLinearTopologicalGroup (m + 1 + 1)
  intro hτ hx
  obtain ⟨K, hK⟩ := hτ x
  have hopen : {d : Fin (m + 1) → P.Carrier | radicalElement d ∈ K} ∈ 𝓝 0 := by
    apply (K.isOpen.preimage continuous_radicalElement).mem_nhds
    change radicalElement (0 : Fin (m + 1) → P.Carrier) ∈ K
    rw [radicalElement_zero]
    exact K.one_mem
  obtain ⟨l, hl⟩ := exists_latticeBox_subset T hopen
  have hfix (a : radical (m + 1) P.Carrier) (ha : radicalCoordinates a ∈ latticeBox T (m + 1) l) :
      τ a x = x := hK ⟨a, radicalElement_coordinates a ▸ hl ha⟩
  have hcover (a : radical (m + 1) P.Carrier) : ∃ k : ℕ, a ∈ radicalBox T m k := by
    obtain ⟨M, hM⟩ := exists_mem_latticeBox T (radicalCoordinates a)
    exact ⟨M.toNat, radicalBox_mono T m (Int.self_le_toNat M) hM⟩
  have hev a : ∃ M : ℤ, columnAverage τ hτ (coordinateCharacter T ψ m a)
      (isOpen_ker_coordinateCharacter T ψ m a) (radicalBox T m M)
        (isCompact_radicalBox T m M) x = 0 := by
    obtain ⟨j, hj⟩ := eventually_columnAverage_eq_zero τ hτ (coordinateCharacter T ψ m a)
      (isOpen_ker_coordinateCharacter T ψ m a) (fun k : ℕ => radicalBox T m k)
      (fun k => isCompact_radicalBox T m k) (fun _ _ h => radicalBox_mono T m (by exact_mod_cast h))
      hcover (hx a)
    exact ⟨j, hj j le_rfl⟩
  obtain ⟨M, hM⟩ := exists_forall_average_eq_zero T ψ m τ x (T.additiveConductor ψ - l) hτ hev
  exact eq_zero_of_forall_average_eq_zero T ψ m τ x l M hτ hfix hM

end Detection
end Langlands.KazhdanPatterson.MirabolicColumn
