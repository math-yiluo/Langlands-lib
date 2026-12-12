import Langlands.Covering.KazhdanPatterson.SphericalCosetFunctions
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Spherical convolution with a central character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function

variable {G C : Type*} [Group G] [Group C] (K : Subgroup G) {ζ : C →* G} {χ : C →* ℂˣ}
  (hz : ∀ c g, Commute (ζ c) g)

local notation "Q" => G ⧸ (K ⊔ ζ.range)

/-- Right invariance under the integral subgroup and left equivariance by the center
character. These transformations pair with those of the Hecke functions. -/
def IsRightSpherical (ζ : C →* G) (χ : C →* ℂˣ) (f : G → ℂ) : Prop :=
  (∀ g k, k ∈ K → f (g * k) = f g) ∧ ∀ c g, f (ζ c * g) = (χ c : ℂ) * f g

include hz in
private theorem mem_sup_range_iff {p : G} :
    p ∈ K ⊔ ζ.range ↔ ∃ k ∈ K, ∃ c, p = k * ζ c := by
  let : ζ.range.Normal := Subgroup.normal_of_le_center (by
    rintro _ ⟨c, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun g => (hz c g).symm.eq)
  constructor
  · intro hp
    obtain ⟨k, hk, _, ⟨c, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hp
    exact ⟨k, hk, c, rfl⟩
  · rintro ⟨k, hk, c, rfl⟩
    exact Subgroup.mul_mem_sup hk ⟨c, rfl⟩

include hz in
private theorem exists_mul_of_mk_eq {x y : G}
    (h : (QuotientGroup.mk y : Q) = QuotientGroup.mk x) :
    ∃ k ∈ K, ∃ c, x = y * k * ζ c := by
  obtain ⟨k, hk, c, hc⟩ := (mem_sup_range_iff K hz).mp (QuotientGroup.eq.mp h)
  exact ⟨k, hk, c, by rw [mul_assoc, ← hc, mul_inv_cancel_left]⟩

private theorem mk_mul_out (g : G) (x : Q) :
    (QuotientGroup.mk (g * x.out) : Q) = g • x := by
  change g • (QuotientGroup.mk x.out : Q) = g • x
  rw [QuotientGroup.out_eq']

variable {K} in
theorem IsSphericalHeckeFunction.right_mul {φ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K ζ χ φ) (g : G) {k : G} (hk : k ∈ K) :
    φ (g * k) = φ g := by
  simpa only [one_mul] using hφ.1 1 (one_mem K) k hk g

variable {K} in
theorem IsSphericalHeckeFunction.left_mul {φ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K ζ χ φ) (g : G) {k : G} (hk : k ∈ K) :
    φ (k * g) = φ g := by
  simpa only [mul_one] using hφ.1 k hk 1 (one_mem K) g

include hz in
theorem IsSphericalHeckeFunction.inv_isRightSpherical {φ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K ζ χ φ) : IsRightSpherical K ζ χ (fun g => φ g⁻¹) := by
  refine ⟨fun g k hk => ?_, fun c g => ?_⟩
  · change φ ((g * k)⁻¹) = φ g⁻¹
    rw [mul_inv_rev, hφ.left_mul _ (inv_mem hk)]
  · change φ ((ζ c * g)⁻¹) = (χ c : ℂ) * φ g⁻¹
    rw [mul_inv_rev, ← map_inv, ← (hz c⁻¹ g⁻¹).eq, hφ.2.1, map_inv, inv_inv]

include hz in
/-- The summand for acting on a right spherical function depends only on the quotient
coordinate. -/
theorem sphericalSummand_eq_of_mk_eq {φ f : G → ℂ}
    (hφ : IsSphericalHeckeFunction K ζ χ φ) (hf : IsRightSpherical K ζ χ f) (g : G)
    {x y : G} (h : (QuotientGroup.mk x : Q) = QuotientGroup.mk y) :
    φ x * f (g * x) = φ y * f (g * y) := by
  obtain ⟨k, hk, c, rfl⟩ := exists_mul_of_mk_eq K hz h
  have hcomm : g * (x * k * ζ c) = ζ c * ((g * x) * k) := by
    rw [← (hz c (x * k)).eq, ← mul_assoc, ← (hz c g).eq]
    group
  rw [hcomm, ← (hz c (x * k)).eq, hφ.2.1, hφ.right_mul _ hk, hf.2, hf.1 _ _ hk,
    mul_mul_mul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- The finite coset sum acting on vectors of the reciprocal central character. -/
def sphericalHeckeAction (ζ : C →* G) (φ f : G → ℂ) (g : G) : ℂ :=
  ∑ᶠ x : G ⧸ (K ⊔ ζ.range), φ x.out * f (g * x.out)

include hz in
theorem sphericalHeckeAction_isRightSpherical {φ f : G → ℂ}
    (hφ : IsSphericalHeckeFunction K ζ χ φ) (hf : IsRightSpherical K ζ χ f) :
    IsRightSpherical K ζ χ (sphericalHeckeAction K ζ φ f) := by
  refine ⟨fun g k hk => ?_, fun c g => ?_⟩
  · unfold sphericalHeckeAction
    conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm k : Q ≃ Q)]
    apply finsum_congr
    intro x
    change φ x.out * f (g * k * x.out) = φ (k • x).out * f (g * (k • x).out)
    have h : (QuotientGroup.mk (k * x.out) : Q) = QuotientGroup.mk (k • x).out :=
      (mk_mul_out K k x).trans (QuotientGroup.out_eq' _).symm
    rw [← sphericalSummand_eq_of_mk_eq K hz hφ hf g h, hφ.left_mul _ hk, mul_assoc]
  · unfold sphericalHeckeAction
    rw [mul_finsum]
    apply finsum_congr
    intro x
    rw [mul_assoc, hf.2, mul_left_comm]

theorem sphericalConvolution_eq_action_inv (φ ψ : G → ℂ) (g : G) :
    sphericalConvolution K ζ φ ψ g = sphericalHeckeAction K ζ φ (fun x => ψ x⁻¹) g⁻¹ := by
  unfold sphericalConvolution sphericalHeckeAction
  apply finsum_congr
  intro x
  change φ x.out * ψ (x.out⁻¹ * g) = φ x.out * ψ ((g⁻¹ * x.out)⁻¹)
  rw [mul_inv_rev, inv_inv]

section Finite

variable [TopologicalSpace G] [IsTopologicalGroup G] (hK : IsCompact (K : Set G))
  (hKo : IsOpen (K : Set G))

include hK hKo in
/-- The image in the coset quotient of each spherical cell is finite. -/
theorem finite_support_on_quotient {φ : G → ℂ} (hφ : IsSphericalHeckeFunction K ζ χ φ) :
    (support (fun x : Q => φ x.out)).Finite := by
  classical
  let : DiscreteTopology Q :=
    QuotientGroup.discreteTopology (Subgroup.isOpen_mono le_sup_left hKo)
  obtain ⟨S, hS⟩ := hφ.2.2
  let U (s : G) : Set Q := (fun k : G => QuotientGroup.mk (k * s)) '' (K : Set G)
  have hU (s : G) : (U s).Finite :=
    (hK.image (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))).finite_of_discrete
  refine (S.finite_toSet.biUnion fun s _ => hU s).subset ?_
  intro x hx
  obtain ⟨s, hs, p, hp, q, hq, c, he⟩ := hS x.out hx
  refine Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, p, hp, ?_⟩⟩
  change (QuotientGroup.mk (p * s) : Q) = x
  rw [← QuotientGroup.out_eq' x, he, mul_assoc (p * s)]
  symm
  apply QuotientGroup.mk_mul_of_mem
  exact (K ⊔ ζ.range).mul_mem
    ((le_sup_right : ζ.range ≤ K ⊔ ζ.range) ⟨c, rfl⟩)
    ((le_sup_left : K ≤ K ⊔ ζ.range) hq)

include hK hKo hz in
/-- Convolution preserves the spherical Hecke space of a compact open subgroup. -/
theorem sphericalConvolution_mem {φ ψ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K ζ χ φ) (hψ : IsSphericalHeckeFunction K ζ χ ψ) :
    IsSphericalHeckeFunction K ζ χ (sphericalConvolution K ζ φ ψ) := by
  classical
  let F := sphericalConvolution K ζ φ ψ
  let f := sphericalHeckeAction K ζ φ (fun x => ψ x⁻¹)
  have hf : IsRightSpherical K ζ χ f :=
    sphericalHeckeAction_isRightSpherical K hz hφ (hψ.inv_isRightSpherical K hz)
  have hF (g : G) : F g = f g⁻¹ := sphericalConvolution_eq_action_inv K φ ψ g
  refine ⟨fun p hp q hq g => ?_, fun c g => ?_, ?_⟩
  · have hleft (x : G) : F (p * x) = F x := by
      rw [hF, hF, mul_inv_rev, hf.1 _ _ (inv_mem hp)]
    have hright (x : G) : F (x * q) = F x := by
      unfold F sphericalConvolution
      exact finsum_congr fun y => by rw [← mul_assoc, hψ.right_mul _ hq]
    change F (p * g * q) = F g
    rw [hright, hleft]
  · change F (ζ c * g) = ((χ c)⁻¹ : ℂˣ) * F g
    rw [hF, hF, mul_inv_rev, ← map_inv, (hz c⁻¹ g⁻¹).symm.eq, hf.2, map_inv]
  · let A := (finite_support_on_quotient K hK hKo hφ).toFinset
    let B := (finite_support_on_quotient K hK hKo hψ).toFinset
    refine ⟨(A ×ˢ B).image fun p => p.1.out * p.2.out, fun g hg => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : Q, φ x.out * ψ (x.out⁻¹ * g) ≠ 0 := by
      by_contra! h
      exact hg (finsum_eq_zero_of_forall_eq_zero h)
    let y : Q := QuotientGroup.mk (x.out⁻¹ * g)
    obtain ⟨k, hk, c, he⟩ := exists_mul_of_mk_eq K hz (QuotientGroup.out_eq' y)
    have hy : ψ y.out ≠ 0 := by
      intro hy
      apply right_ne_zero_of_mul hx
      rw [he, ← (hz c (y.out * k)).eq, hψ.2.1, hψ.right_mul _ hk, hy, mul_zero]
    have hxA : x ∈ A := (Set.Finite.mem_toFinset _).mpr (left_ne_zero_of_mul hx)
    have hyB : y ∈ B := (Set.Finite.mem_toFinset _).mpr hy
    refine ⟨x.out * y.out, Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hyB⟩, rfl⟩,
      1, one_mem K, k, hk, c, ?_⟩
    rw [one_mul, mul_assoc (x.out * y.out), (hz c k).eq]
    calc g = x.out * (x.out⁻¹ * g) := (mul_inv_cancel_left _ _).symm
      _ = _ := by rw [he]; group

include hK hKo hz in
/-- The action of a convolution is the composition of the two finite coset actions. -/
theorem sphericalHeckeAction_convolution {φ ψ f : G → ℂ}
    (hφ : IsSphericalHeckeFunction K ζ χ φ) (hψ : IsSphericalHeckeFunction K ζ χ ψ)
    (hf : IsRightSpherical K ζ χ f) (g : G) :
    sphericalHeckeAction K ζ (sphericalConvolution K ζ φ ψ) f g =
      sphericalHeckeAction K ζ φ (sphericalHeckeAction K ζ ψ f) g := by
  classical
  let A := (finite_support_on_quotient K hK hKo hφ).toFinset
  let F (z x : Q) := φ x.out * ψ (x.out⁻¹ * z.out) * f (g * z.out)
  have hA : support (fun x : Q => φ x.out) ⊆ A := by
    dsimp only [A]
    rw [Set.Finite.coe_toFinset]
  have he (x y : Q) :
      F (x.out • y) x = φ x.out * (ψ y.out * f ((g * x.out) * y.out)) := by
    have h : (QuotientGroup.mk (x.out⁻¹ * (x.out • y).out) : Q) = QuotientGroup.mk y.out := by
      rw [mk_mul_out, inv_smul_smul, QuotientGroup.out_eq']
    have hh := sphericalSummand_eq_of_mk_eq K hz hψ hf (g * x.out) h
    have hg : g * x.out * (x.out⁻¹ * (x.out • y).out) = g * (x.out • y).out := by group
    rw [hg] at hh
    dsimp only [F]
    rw [mul_assoc, hh]
  have hF (x : Q) : HasFiniteSupport (fun z => F z x) := by
    refine ((finite_support_on_quotient K hK hKo hψ).image (fun y => x.out • y)).subset ?_
    intro z hz'
    refine ⟨x.out⁻¹ • z, ?_, smul_inv_smul _ _⟩
    have hh := he x (x.out⁻¹ • z)
    rw [smul_inv_smul] at hh
    change F z x ≠ 0 at hz'
    rw [hh] at hz'
    exact left_ne_zero_of_mul (right_ne_zero_of_mul hz')
  calc
    sphericalHeckeAction K ζ (sphericalConvolution K ζ φ ψ) f g =
        ∑ᶠ z : Q, ∑ x ∈ A, F z x := by
      unfold sphericalHeckeAction
      apply finsum_congr
      intro z
      rw [sphericalConvolution, finsum_mul, finsum_eq_sum_of_support_subset _ ?_]
      exact fun x hx => hA (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    _ = ∑ x ∈ A, ∑ᶠ z : Q, F z x := finsum_sum_comm A F fun x _ => hF x
    _ = ∑ x ∈ A, φ x.out * sphericalHeckeAction K ζ ψ f (g * x.out) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← finsum_comp_equiv (MulAction.toPerm x.out : Q ≃ Q), sphericalHeckeAction, mul_finsum]
      exact finsum_congr (he x)
    _ = _ := (finsum_eq_sum_of_support_subset _
      (fun x hx => hA (left_ne_zero_of_mul hx))).symm

end Finite

end Langlands.KazhdanPatterson
