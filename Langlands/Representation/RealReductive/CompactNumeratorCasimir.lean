import Langlands.Representation.RealReductive.CompactNumeratorTrace

/-! # The shifted norm of the compact Weyl numerator -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
open FormalCharacter AddMonoidAlgebra Langlands.Algebra.HarishChandra Langlands.Archimedean
open Langlands.Algebra.LieCasimir
attribute [local instance 100] LieRing.ofAssociativeRing

open private complexCartanForm_neg_I_one from
  Langlands.Representation.RealReductive.CompactCartanCasimirValue
open private complexTraceForm_cartanCoroot from
  Langlands.Representation.RealReductive.CompactCartanKCasimirValue

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

local notation "W" => (𝔱 →ₗ[ℝ] ℂ)
local notation "K" => R.kAlgebra
local notation "H" => R.complexCartanInK ht
local notation "e" => R.complexCartanInKEquiv ht
local notation "B" => R.kAlgebraTraceForm
local notation "hB" => R.kAlgebraTraceForm_nondegenerate
local notation "P" => R.compactCartanWeightPairing 𝔱 ht
local notation "r" => rho (R.compactPositiveRoots Δ)
local notation "s" => R.compactPositiveRootsFinset ht hd

private theorem casimir_scalar [FiniteDimensional ℂ V] (hi : IsIrreducibleLieRepresentation d) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ d (Langlands.Algebra.LieCasimir.casimir B hB) = c • 1 := by
  let := hi.1
  let f := UniversalEnvelopingAlgebra.lift ℂ d
  let C := f (Langlands.Algebra.LieCasimir.casimir B hB)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue C
  have htop : C.eigenspace c = ⊤ := by
    apply (hi.2 (C.eigenspace c) ?_).resolve_left hc
    intro X x hx
    have h := congrArg f (Subalgebra.mem_center_iff.mp R.kAlgebraTraceCasimir.property
      (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [map_mul, map_mul] at h
    dsimp only [f] at h
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at h
    change d X * C = C * d X at h
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← Module.End.mul_apply, ← h, Module.End.mul_apply, hx, map_smul]
  refine ⟨c, LinearMap.ext fun x => Module.End.mem_eigenspace_iff.mp ?_⟩
  rw [htop]
  exact Submodule.mem_top

private def traceDualWeight (μ : W) : H :=
  e (-Complex.I • R.complexCartanOne (R.corootVector 𝔱 μ))

private theorem traceDualWeight_eval (μ β : W) (hβ : ∀ Z, (β Z).re = 0) :
    R.complexCartanForm β (-Complex.I • R.complexCartanOne (R.corootVector 𝔱 μ)) =
      (P β μ : ℂ) := by
  rw [complexCartanForm_neg_I_one R β _ (hβ _), R.compactCartanWeightPairing_eq_rootPairing]
  rfl

private theorem traceDualWeight_pair {μ : W} (hμ : ∀ Z, (μ Z).re = 0) (Y : H) :
    B (R.traceDualWeight ht μ : K) (Y : K) = R.complexCartanForm μ ((e).symm Y) := by
  obtain ⟨Z, rfl⟩ := (e).surjective Y
  let Yμ := -Complex.I • R.complexCartanOne (R.corootVector 𝔱 μ)
  change R.complexTraceForm ((e Yμ : K) : R.complexLieAlgebra) ((e Z : K) : R.complexLieAlgebra) =
    R.complexCartanForm μ ((e).symm (e Z))
  rw [R.coe_complexCartanInKEquiv, R.coe_complexCartanInKEquiv, (e).symm_apply_apply]
  exact complexTraceForm_cartanCoroot R ht hμ Z

private theorem traceDualWeight_action {μ : W} (hμ : ∀ Z, (μ Z).re = 0) {x : V}
    (hx : x ∈ R.compactCartanKWeightSpace ht d μ) (Y : H) :
    d (Y : K) x = B (R.traceDualWeight ht μ : K) (Y : K) • x := by
  obtain ⟨Z, rfl⟩ := (e).surjective Y
  rw [R.traceDualWeight_pair ht hμ]
  change d (e Z : K) x = R.complexCartanForm μ ((e).symm (e Z)) • x
  rw [(e).symm_apply_apply]
  let act := LinearMap.applyₗ (R := ℂ) x ∘ₗ d.toLinearMap ∘ₗ (H).incl.toLinearMap ∘ₗ (e).toLinearMap
  have he := R.complexCartan_ext (f := act)
    (g := (LinearMap.toSpanSingleton ℂ V x).comp (R.complexCartanForm μ)) (fun T => by
      change d (e (R.complexCartanOne T) : K) x = R.complexCartanForm μ (R.complexCartanOne T) • x
      rw [R.complexCartanForm_one]
      exact (R.mem_compactCartanKWeightSpace ht).mp hx T)
  exact LinearMap.congr_fun he Z

variable {I : Type*} [Fintype I] (b : Module.Basis I ℂ V) (wt : I → 𝔱 →ₗ[ℝ] ℂ)
  (hb : ∀ i, b i ∈ R.compactCartanKWeightSpace ht d (wt i))
  (him : ∀ i X, (wt i X).re = 0)
  {X : R.complexCartanInK ht} (S : SortedWeightBasis (R.complexCartanInK ht) X)
  (α : Fin S.n → 𝔱 →ₗ[ℝ] ℂ)
  (hw : ∀ i Y, S.w i (R.complexCartanInKEquiv ht Y) = R.complexCartanForm (α i) Y)
  (hr : ∀ i, ((S.b i : R.kAlgebra) : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 (α i))

local notation "D" => R.kAlgebraTraceForm.dualBasis hB S.b
local notation "T" => weightTrace b wt
local notation "J" => (fun i => T (d (S.b i) * d (D i)))
local notation "Z₀" => (Finset.univ.filter fun i => realWeight S.w X i = 0)

include hb him
private theorem trace_cartan_part :
    ∑ i ∈ Z₀, J i = diag (fun μ => P μ μ) (charSum wt) := by
  have hab : IsLieAbelian H :=
    (lie_abelian_iff_equiv_lie_abelian e).mp (R.isLieAbelian_complexCartan ht.1)
  simp only [← map_sum]
  apply weightTrace_diag
  intro j
  rw [cartan_sum_apply S B hB R.kAlgebraTraceForm_invariant
    ⟨fun U V => R.complexTraceForm_comm U V⟩ d (b j) (R.traceDualWeight ht (wt j))
    (R.traceDualWeight_action ht (him j) (hb j)) hab, R.traceDualWeight_pair ht (him j),
    traceDualWeight, (e).symm_apply_apply, R.traceDualWeight_eval ht _ _ (him j)]

include hw hr in
private theorem trace_root_part (i : Fin S.n) :
    (1 - single (-α i) 1) * J i = diff P (α i) (charSum wt) := by
  have hi : ∀ Z, (α i Z).re = 0 := by
    by_cases hz : α i = 0
    · simp [hz]
    exact (compactCartanRootNegation R 𝔱 ht _ ⟨hz, (Submodule.ne_bot_iff _).mpr
      ⟨_, hr i, fun h => S.b.ne_zero i (Subtype.ext h)⟩⟩).1
  have hcyc := weightTrace_cycle b wt (α i) (d (S.b i)) (d (D i)) (fun j k h => by
    apply R.compactNumerator_coord ht b wt hb _ h
    simpa only [one_smul, pow_one] using R.pow_mem_compactCartanKWeightSpace ht d (hr i) (hb j) 1)
  rw [sub_mul, one_mul, ← hcyc, ← map_sub]
  change T ⁅d (S.b i), d (D i)⁆ = _
  rw [← LieHom.map_lie]
  apply weightTrace_diag
  intro j
  rw [root_commutator_apply S B hB R.kAlgebraTraceForm_invariant
    ⟨fun U V => R.complexTraceForm_comm U V⟩ d (b j) (R.traceDualWeight ht (wt j))
    (R.traceDualWeight_action ht (him j) (hb j)), traceDualWeight, hw, R.traceDualWeight_eval ht _ _ hi]

variable [FiniteDimensional ℂ V] [ConnectedSpace G]

include hw hr in
private theorem trace_numerator (hi : IsIrreducibleLieRepresentation d)
    (hp : ∀ i, 0 < realWeight S.w X i ↔ α i ∈ R.compactPositiveRoots Δ)
    (hc : ∀ β ∈ R.compactPositiveRoots Δ, ∃ i, α i = β) :
    ∃ c : ℂ, lap P r (denom s * charSum wt) = c • (denom s * charSum wt) := by
  have ho (i) : ∃ j, α j = -α i := by
    obtain ⟨j, hj⟩ := exists_opposite_index S B hB R.kAlgebraTraceForm_invariant i
    refine ⟨j, LinearMap.ext fun Y => ?_⟩
    rw [LinearMap.neg_apply, ← R.complexCartanForm_one (α j) Y,
      ← R.complexCartanForm_one (α i) Y, ← hw, ← hw, hj, Pi.neg_apply]
  have he (i j) (h : α i = α j) : S.w i = S.w j := by
    funext Y
    obtain ⟨Z, rfl⟩ := (e).surjective Y
    change S.w i (e Z) = S.w j (e Z)
    rw [hw, hw, h]
  have hinj (i j) (hn : realWeight S.w X i ≠ 0) (h : α i = α j) : i = j :=
    S.line i j (fun hz => hn ((S.realWeight_eq_zero_iff i).mpr hz)) (he i j h)
  have hneg (i j) (h : α j = -α i) : realWeight S.w X j = -realWeight S.w X i := by
    obtain ⟨k, hk⟩ := exists_opposite_index S B hB R.kAlgebraTraceForm_invariant i
    have hki : α k = -α i := by
      ext Y
      rw [LinearMap.neg_apply, ← R.complexCartanForm_one (α k) Y,
        ← R.complexCartanForm_one (α i) Y, ← hw, ← hw, hk, Pi.neg_apply]
    simp [realWeight, he j k (h.trans hki.symm), hk]
  obtain ⟨U, hu, hsum⟩ := pair_root_terms S P (charSum wt) s α ho hinj hneg
    (fun i => (hp i).trans (R.mem_compactPositiveRootsFinset ht hd).symm)
    (fun a ha => hc a ((R.mem_compactPositiveRootsFinset ht hd).mp ha)) J
    (fun i _ => R.trace_root_part ht b wt hb him S α hw hr i)
  obtain ⟨c, hsc⟩ := R.casimir_scalar hi
  refine ⟨c, lap_mul_charSum P wt ⟨R.compactCartanWeightPairing_comm 𝔱 ht⟩
    (R.sum_compactPositiveRootsFinset_eq_two_rho ht hd) (R.lap_compactDenom ht hd) U hu c ?_⟩
  rw [← R.trace_cartan_part ht b wt hb him S, hsum]
  have ht' := congrArg T hsc
  rw [Langlands.Algebra.LieCasimir.casimir_eq_sum B hB S.b] at ht'
  simpa only [map_sum, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, map_smul,
    weightTrace_one] using ht'

omit him in
/-- The nonzero coefficients of the compact numerator have a common shifted squared norm. -/
theorem compactNumerator_norm_eq (hi : IsIrreducibleLieRepresentation d)
    (hiw : ∀ i Y, (wt i Y).re = 0) {ν μ : W}
    (hν : (denom s * charSum wt).coeff ν ≠ 0) (hμ : (denom s * charSum wt).coeff μ ≠ 0) :
    P (ν + r) (ν + r) = P (μ + r) (μ + r) := by
  have ⟨X₀, hreg, hΔ⟩ := hd
  obtain ⟨S', β, hw', hr', hp, hc⟩ := R.exists_sortedWeightBasis_kAlgebra ht X₀ hreg hΔ
  obtain ⟨c, he⟩ := R.trace_numerator ht hd b wt hb hiw S' β hw' hr' hi hp hc
  have hv (γ : W) (hγ : (denom s * charSum wt).coeff γ ≠ 0) :
      ((P (γ + r) (γ + r) - P r r : ℝ) : ℂ) = c := by
    apply mul_right_cancel₀ hγ
    simpa only [lap, coeff_diag, coeff_smul, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (fun f : AddMonoidAlgebra ℂ W => f.coeff γ) he
  exact sub_left_inj.mp (Complex.ofReal_injective ((hv ν hν).trans (hv μ hμ).symm))

end Langlands.RealReductive.RealReductiveGroup
