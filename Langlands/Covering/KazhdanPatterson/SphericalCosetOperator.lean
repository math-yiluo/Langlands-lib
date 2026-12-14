import Langlands.Covering.KazhdanPatterson.SphericalConvolution
import Langlands.Representation.Hecke.NormalQuotientBalance
import Langlands.Representation.OrbitSpan
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Spherical operators at fixed central character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function

variable {G C : Type*} [Group G] [Group C] (K : Subgroup G) {ζ : C →* G} {χ : C →* ℂˣ}
  (hz : ∀ c g, Commute (ζ c) g)
  [TopologicalSpace G] [IsTopologicalGroup G] (hK : IsCompact (K : Set G))
  (hKo : IsOpen (K : Set G))

local notation "Q" => G ⧸ (K ⊔ ζ.range)
local notation "S" => sphericalHeckeSubmodule K ζ χ

include hz hK hKo in
/-- The pairing with centrally equivariant Hecke functions separates the
left invariant right spherical functions, without a support condition on the latter. -/
theorem eq_zero_of_sphericalHeckeAction_one {f : G → ℂ} (hf : IsRightSpherical K ζ χ f)
    (hl : ∀ k ∈ K, ∀ g, f (k * g) = f g)
    (h : ∀ φ : S, sphericalHeckeAction K ζ φ f 1 = 0) : f = 0 := by
  classical
  funext a
  change f a = 0
  by_contra ha
  let φ : G → ℂ := fun g => if g ∈ sphericalCell K ζ a then (f g)⁻¹ else 0
  have hφ : IsSphericalHeckeFunction K ζ χ φ := by
    refine ⟨?_, ?_, {a}, ?_⟩
    · intro p hp q hq g
      simp only [φ, sphericalCell_mul_mem_iff K hp hq, hf.1 _ q hq, hl p hp]
    · intro c g
      simp only [φ, sphericalCell_central_mem_iff K hz c, hf.2, mul_inv, Units.val_inv_eq_inv_val]
      split <;> simp
    · intro g hg
      refine ⟨a, Finset.mem_singleton_self _, ?_⟩
      by_contra he
      exact hg (ite_eq_right he)
  let A := (finite_support_on_quotient K hK hKo hφ).toFinset
  have hm (x : Q) : x ∈ A ↔ φ x.out ≠ 0 := Set.Finite.mem_toFinset _
  have hn : A.Nonempty := by
    let x : Q := QuotientGroup.mk a
    refine ⟨x, (hm x).mpr ?_⟩
    have he := sphericalSummand_eq_of_mk_eq K hz hφ hf 1
      (show (QuotientGroup.mk x.out : Q) = QuotientGroup.mk a from Quotient.out_eq x)
    intro he0
    rw [he0, zero_mul, one_mul, show φ a = (f a)⁻¹ from ite_eq_left (mem_sphericalCell_self K a),
      inv_mul_cancel₀ ha] at he
    exact zero_ne_one he
  have hv := h ⟨φ, hφ⟩
  change (∑ᶠ x : Q, φ x.out * f (1 * x.out)) = 0 at hv
  have hs : support (fun x : Q => φ x.out * f (1 * x.out)) ⊆ A := by
    intro x hx
    exact (hm x).mpr fun he => hx (by simp [he])
  have he : ∀ x ∈ A, φ x.out * f (1 * x.out) = 1 := by
    intro x hx
    have hne := (hm x).mp hx
    rw [one_mul]
    unfold φ at hne ⊢
    split
    · exact inv_mul_cancel₀ (by simpa [*] using hne)
    · simp [*] at hne
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_congr rfl he, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hv
  exact (Nat.cast_ne_zero.mpr hn.card_pos.ne') hv

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (hχ : ∀ c v, ρ (ζ c) v = (χ c : ℂ) • v)

local notation "M" => fixedVectors ρ K

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hχ in
private theorem coeff_right (v : M) (L : Module.Dual ℂ V) :
    IsRightSpherical K ζ χ (fun g => L (ρ g v)) := by
  constructor
  · intro g k hk
    dsimp only
    rw [map_mul, Module.End.mul_apply, show ρ k v = v from v.property ⟨k, hk⟩]
  · intro c g
    dsimp only
    rw [map_mul, Module.End.mul_apply, hχ, map_smul, smul_eq_mul]

private def cosetSum (φ : S) : Module.End ℂ V :=
  ∑ x ∈ (finite_support_on_quotient K hK hKo (χ := χ) φ.property).toFinset,
    φ.val x.out • ρ x.out

private theorem coeff_cosetSum (φ : S) (v : V) (L : Module.Dual ℂ V) (g : G) :
    L (ρ g (cosetSum K hK hKo ρ φ v)) =
      sphericalHeckeAction K ζ φ (fun x => L (ρ x v)) g := by
  classical
  unfold sphericalHeckeAction cosetSum
  rw [finsum_eq_sum_of_support_subset _ (s := (finite_support_on_quotient K hK hKo
    (χ := χ) φ.property).toFinset) ?_]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      smul_eq_mul, map_mul, Module.End.mul_apply]
  · intro x hx
    exact (Set.Finite.mem_toFinset _).mpr fun he => hx (by simp [he])

include hz hχ in
private theorem cosetSum_fixed (φ : S) (v : M) : cosetSum K hK hKo ρ φ v ∈ M := by
  intro k
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  have he := (sphericalHeckeAction_isRightSpherical K hz φ.property
    (coeff_right K ρ hχ v L)).1 1 k k.property
  rw [← coeff_cosetSum K hK hKo, ← coeff_cosetSum K hK hKo, one_mul, map_one, Module.End.one_apply] at he
  rw [map_sub, sub_eq_zero]
  exact he

/-- The operator of a spherical function with central character, integrated
by the finite sum over cosets modulo the level and the centre. -/
def sphericalCosetOperator (φ : S) : Module.End ℂ M :=
  ((cosetSum K hK hKo ρ φ).comp (M).subtype).codRestrict M (cosetSum_fixed K hz hK hKo ρ hχ φ)

local notation "Y" => sphericalCosetOperator K hz hK hKo ρ hχ

theorem sphericalCosetOperator_coeff (φ : S) (v : M) (L : Module.Dual ℂ V) (g : G) :
    L (ρ g (Y φ v)) = sphericalHeckeAction K ζ φ (fun x => L (ρ x v)) g :=
  coeff_cosetSum K hK hKo ρ φ v L g

/-- The coset operators respect the fixed-central-character convolution. -/
theorem sphericalCosetOperator_convolution (φ ψ : S) :
    Y ⟨sphericalConvolution K ζ φ ψ,
      sphericalConvolution_mem K hz hK hKo φ.property ψ.property⟩ = Y φ * Y ψ := by
  ext1 v
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, sub_eq_zero, Module.End.mul_apply]
  have he := sphericalHeckeAction_convolution K hz hK hKo φ.property ψ.property
    (coeff_right K ρ hχ v L) 1
  rw [← show (fun x => L (ρ x (Y ψ v))) = sphericalHeckeAction K ζ ψ (fun x => L (ρ x v))
    from funext (sphericalCosetOperator_coeff K hz hK hKo ρ hχ ψ v L),
    ← sphericalCosetOperator_coeff K hz hK hKo ρ hχ φ] at he
  have ht := sphericalCosetOperator_coeff K hz hK hKo ρ hχ
    ⟨_, sphericalConvolution_mem K hz hK hKo φ.property ψ.property⟩ v L 1
  simpa only [map_one, Module.End.one_apply] using ht.trans he

/-- The centrally equivariant coset operators generate the entire fixed space
from every nonzero fixed vector, given an invariant retraction onto that space. -/
theorem span_sphericalCosetOperator_eq_top (hi : ρ.IsIrreducible)
    (P : V →ₗ[ℂ] M) (hp : ∀ v : M, P v = v) (hiP : ∀ k ∈ K, ∀ v, P (ρ k v) = P v)
    {v : M} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun φ : S => Y φ v) = ⊤ := by
  by_contra hn
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let F := L.comp P
  have he : (fun g => F (ρ g v)) = 0 := by
    apply eq_zero_of_sphericalHeckeAction_one K hz hK hKo (coeff_right K ρ hχ v F)
    · intro k hk g
      simp only [map_mul, Module.End.mul_apply, F, LinearMap.comp_apply, hiP k hk]
    · intro φ
      rw [← sphericalCosetOperator_coeff K hz hK hKo ρ hχ φ v F, map_one, Module.End.one_apply]
      change L (P (Y φ v)) = 0
      rw [hp]
      exact hker (Submodule.subset_span (Set.mem_range_self φ))
  have htop : ⊤ ≤ LinearMap.ker F := by
    rw [← span_range_orbit_eq_top hi (show (v : V) ≠ 0 from fun e => hv (Subtype.ext e))]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact congrFun he g
  apply hL
  ext1 w
  have hz' : L (P w) = 0 := htop (Submodule.mem_top (x := (w : V)))
  rwa [hp] at hz'

include hz hχ hK hKo in
/-- Commutativity for a single central character suffices to force a fixed
line in an irreducible representation with nonzero finite-dimensional fixed space. -/
theorem finrank_fixedVectors_of_sphericalConvolution_comm (hi : ρ.IsIrreducible)
    (P : V →ₗ[ℂ] M) (hp : ∀ v : M, P v = v) (hiP : ∀ k ∈ K, ∀ v, P (ρ k v) = P v)
    (hc : ∀ φ : S, ∀ ψ : S, sphericalConvolution K ζ φ ψ = sphericalConvolution K ζ ψ φ)
    (hfin : Module.Finite ℂ M) (hne : M ≠ ⊥) : Module.finrank ℂ M = 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let w : M := ⟨x, hx⟩
  have hw : w ≠ 0 := fun e => hx0 (congrArg Subtype.val e)
  have : Nontrivial M := ⟨w, 0, hw⟩
  have ht := fun (v : M) (hv : v ≠ 0) => span_sphericalCosetOperator_eq_top K hz hK hKo ρ hχ
    hi P hp hiP hv
  have hs (φ : S) : ∃ c : ℂ, ∀ v : M, Y φ v = c • v := by
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (Y φ)
    obtain ⟨u, hu⟩ := hc'.exists_hasEigenvector
    have he : ⊤ ≤ LinearMap.ker (Y φ - c • LinearMap.id) := by
      rw [← ht u (Module.End.hasEigenvector_iff.mp hu).2]
      apply Submodule.span_le.mpr
      rintro _ ⟨ψ, rfl⟩
      have hcomm : Y φ * Y ψ = Y ψ * Y φ := by
        rw [← sphericalCosetOperator_convolution, ← sphericalCosetOperator_convolution]
        exact congrArg Y (Subtype.ext (hc φ ψ))
      change Y φ (Y ψ u) - c • Y ψ u = 0
      rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, hu.apply_eq_smul, map_smul,
        sub_self]
    exact ⟨c, fun v => sub_eq_zero.mp (he (Submodule.mem_top (x := v)))⟩
  rw [finrank_eq_one_iff_of_nonzero' w hw]
  have he : ⊤ ≤ Submodule.span ℂ ({w} : Set M) := by
    rw [← ht w hw]
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    obtain ⟨c, h⟩ := hs φ
    dsimp only
    rw [h]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton w))
  exact fun v => Submodule.mem_span_singleton.mp (he (Submodule.mem_top (x := v)))

open MeasureTheory

omit [IsTopologicalGroup G] in
include hz hχ in
/-- For an admissible representation, averaging over a compact open subgroup
supplies the retraction used in the fixed-line criterion. -/
theorem finrank_fixedVectors_of_sphericalConvolution_comm_of_admissible
    [T2Space G] [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (hi : ρ.IsIrreducible) (ha : IsAdmissible ρ)
    (hc : ∀ φ ∈ sphericalHeckeSubmodule U.toSubgroup ζ χ,
      ∀ ψ ∈ sphericalHeckeSubmodule U.toSubgroup ζ χ,
        sphericalConvolution U.toSubgroup ζ φ ψ = sphericalConvolution U.toSubgroup ζ ψ φ)
    (hne : fixedVectors ρ U.toSubgroup ≠ ⊥) : Module.finrank ℂ (fixedVectors ρ U.toSubgroup) = 1 := by
  refine finrank_fixedVectors_of_sphericalConvolution_comm U.toSubgroup hz hU U.isOpen ρ hχ hi
    (Hecke.fixedProjection μ ρ ha.1 U hU) (Hecke.fixedProjection_fixed μ ρ ha.1 U hU) ?_
    (fun φ ψ => hc _ φ.property _ ψ.property) (ha.2 U) hne
  intro k hk v
  exact Subtype.ext (Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μ ρ ha.1 U hU hk v)

end Langlands.KazhdanPatterson
