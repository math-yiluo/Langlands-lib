import Langlands.Correspondence.Laumon.MaximalProPQuotient
import Langlands.Cohomology.Continuous.CentralExtensionLifting
import Langlands.GroupTheory.ProfiniteConvergentLift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.QuotientGroup

/-!
# A lifting criterion for free pro-`p` groups

A pro-`p` group `P` is a free pro-`p` group as soon as every homomorphism with open kernel from
`P` to a finite group `A` lifts, with open kernel, through every central extension of `A` by
`ℤ/p` whose total group is a finite `p`-group (Katz 1986, (2.3.5), criterion (3), p. 96, after
Shatz, Theorem 15). The free generators form a family converging to `1` that is dual to a basis
of the `𝔽_p`-vector space of locally constant additive characters of `P`. With the lifting
theorem for vanishing continuous `H²`, this shows that the maximal pro-`p` quotient of a
profinite group `G` with `H²(G, 𝔽_p) = 0` is free pro-`p` (Katz 1986, (2.3.8.1), p. 96).
-/

noncomputable section

namespace Langlands.Henniart.Laumon

open Topology Filter

universe u

section Characters

variable (p : ℕ) (P : Type*) [Group P] [TopologicalSpace P]

/-- The `𝔽_p`-vector space of locally constant additive characters `P → ZMod p`. -/
def locConstChars : Submodule (ZMod p) (P → ZMod p) where
  carrier := {f | (∀ g h, f (g * h) = f g + f h) ∧ IsLocallyConstant f}
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, c₁⟩ ⟨h₂, c₂⟩
    refine ⟨fun g h => ?_, c₁.add c₂⟩
    simp only [Pi.add_apply, h₁, h₂]
    abel
  zero_mem' := ⟨fun _ _ => by simp, IsLocallyConstant.const 0⟩
  smul_mem' := by
    rintro a f ⟨hf, cf⟩
    exact ⟨fun g h => by simp only [Pi.smul_apply, hf, smul_add], cf.comp (a • ·)⟩

variable {p P}

theorem map_one_of_mem_locConstChars {f : P → ZMod p} (hf : f ∈ locConstChars p P) :
    f 1 = 0 := by
  simpa using hf.1 1 1

theorem map_pow_of_mem_locConstChars {f : P → ZMod p} (hf : f ∈ locConstChars p P) (g : P)
    (n : ℕ) : f (g ^ n) = n • f g := by
  induction n with
  | zero => simpa using map_one_of_mem_locConstChars hf
  | succ n ih => rw [pow_succ, hf.1, ih, succ_nsmul]

/-- A character `χ : P →* Multiplicative (ZMod p)` with open kernel gives an element of
`locConstChars p P`. -/
theorem toAdd_mem_locConstChars [IsTopologicalGroup P] (χ : P →* Multiplicative (ZMod p))
    (hχ : IsOpen (χ.ker : Set P)) :
    (fun g => Multiplicative.toAdd (χ g)) ∈ locConstChars p P :=
  ⟨fun g h => by simp, (Langlands.ProP.isLocallyConstant_of_isOpen_ker χ hχ).comp _⟩

end Characters

section Dual

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [TopologicalSpace P] {I : Type*}
  [DecidableEq I] (b : Module.Basis I (ZMod p) (locConstChars p P))

/-- Evaluation at a family `x` dual to the basis `b` computes the coordinates in `b`. -/
theorem apply_eq_repr_of_dual {x : I → P}
    (hxb : ∀ i j, (b i : P → ZMod p) (x j) = if i = j then 1 else 0)
    (v : locConstChars p P) (j : I) : (v : P → ZMod p) (x j) = b.repr v j := by
  have : (LinearMap.proj (x j) ∘ₗ (locConstChars p P).subtype) = b.coord j :=
    b.ext fun i => by
      simp [hxb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact LinearMap.congr_fun this v

/-- The homomorphism `P → ∏_I 𝔽_p` given by the basis `b` of the locally constant
characters. -/
def basisCharMap : P →* (I → Multiplicative (ZMod p)) where
  toFun g i := Multiplicative.ofAdd ((b i : P → ZMod p) g)
  map_one' := funext fun i => by
    simp [map_one_of_mem_locConstChars (b i).2]
  map_mul' g h := funext fun i => by
    simp [(b i).2.1 g h, ofAdd_add]

omit [DecidableEq I] in
theorem continuous_basisCharMap : Continuous (basisCharMap b) :=
  continuous_pi fun i => ((b i).2.2.comp Multiplicative.ofAdd).continuous

variable [IsTopologicalGroup P] [CompactSpace P]

omit [IsTopologicalGroup P] in
/-- The homomorphism `basisCharMap b` is surjective: finitely many basis characters are
jointly surjective onto `𝔽_p^J` by linear independence, and compactness passes to all of `I`. -/
theorem basisCharMap_surjective : Function.Surjective (basisCharMap b) := by
  classical
  intro t
  have hfin : ∀ J : Finset I, ∃ g : P, ∀ j ∈ J, basisCharMap b g j = t j := by
    intro J
    let W : Submodule (ZMod p) (J → ZMod p) :=
      { carrier := {w | ∃ g : P, (fun j : J => (b j : P → ZMod p) g) = w}
        add_mem' := by
          rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
          exact ⟨g * h, funext fun j => (b j).2.1 g h⟩
        zero_mem' := ⟨1, funext fun j => map_one_of_mem_locConstChars (b j).2⟩
        smul_mem' := by
          rintro a _ ⟨g, rfl⟩
          have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
          refine ⟨g ^ a.val, funext fun j => ?_⟩
          simp only [Pi.smul_apply, map_pow_of_mem_locConstChars (b j).2, nsmul_eq_mul,
            ZMod.natCast_zmod_val, smul_eq_mul] }
    have hW : W = ⊤ := by
      by_contra hne
      obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top (Ne.lt_top hne)
      let a : J → ZMod p := fun j => f fun j' => if j = j' then 1 else 0
      have hsum : ∑ j : J, a j • b j = 0 := by
        apply Subtype.ext
        funext g
        have hg : (fun j : J => (b j : P → ZMod p) g) ∈ W := ⟨g, rfl⟩
        have h0 := hWf hg
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at h0
        rw [Submodule.coe_sum, Finset.sum_apply]
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
          Pi.zero_apply]
        rw [← h0]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [a, smul_eq_mul, mul_comm]
      have hli := Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp (fun j : J => (j : I)) Subtype.val_injective) a hsum
      apply hf0
      refine LinearMap.ext fun w => ?_
      rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun j _ => by
        change w j • a j = 0
        rw [hli j, smul_zero]
    have hw : (fun j : J => Multiplicative.toAdd (t j)) ∈ W := hW ▸ Submodule.mem_top
    obtain ⟨g, hg⟩ := hw
    refine ⟨g, fun j hj => ?_⟩
    have := congrFun hg ⟨j, hj⟩
    change Multiplicative.ofAdd ((b j : P → ZMod p) g) = t j
    rw [this]
    rfl
  let C : Finset I → Set P := fun J => {g | ∀ j ∈ J, basisCharMap b g j = t j}
  have hCcl : ∀ J, IsClosed (C J) := by
    intro J
    have : C J = ⋂ j ∈ J, (fun g => basisCharMap b g j) ⁻¹' {t j} := by
      ext g
      simp [C]
    rw [this]
    exact isClosed_biInter fun j _ =>
      (isClosed_discrete _).preimage ((continuous_apply j).comp (continuous_basisCharMap b))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun J₁ J₂ => ⟨J₁ ∪ J₂, fun g hg j hj => hg j (Finset.mem_union_left _ hj),
      fun g hg j hj => hg j (Finset.mem_union_right _ hj)⟩)
    (fun J => hfin J) (fun J => (hCcl J).isCompact) hCcl
  exact ⟨g, funext fun j => (Set.mem_iInter.mp hg {j}) j (Finset.mem_singleton_self j)⟩

variable [ZeroDimensionalSpace P]

/-- There is a family `x : I → P` converging to `1` and dual to the basis `b`. -/
theorem exists_dual_family :
    ∃ x : I → P, (∀ i j, (b i : P → ZMod p) (x j) = if i = j then 1 else 0) ∧
      Tendsto x cofinite (𝓝 1) := by
  classical
  let z : I → I → Multiplicative (ZMod p) := fun j i =>
    if i = j then Multiplicative.ofAdd 1 else 1
  have hz : Tendsto z cofinite (𝓝 1) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cofinite_ne i] with j hj
    simp [z, Ne.symm hj]
  obtain ⟨x, hx, hxt⟩ := Langlands.ProP.exists_lift_tendsto_one (basisCharMap b)
    (continuous_basisCharMap b) (basisCharMap_surjective b) z hz
  refine ⟨x, fun i j => ?_, hxt⟩
  have := congrFun (hx j) i
  change Multiplicative.ofAdd ((b i : P → ZMod p) (x j)) = z j i at this
  by_cases hij : i = j
  · simp only [z, hij, ↓reduceIte] at this ⊢
    exact Multiplicative.ofAdd.injective this
  · simp only [z, hij, ↓reduceIte] at this ⊢
    exact Multiplicative.ofAdd.injective this

end Dual

section Criterion

variable {p : ℕ} [Fact p.Prime]

/-- `P` has **central lifts**: every homomorphism with open kernel from `P` to a group `A` lifts,
with open kernel, through every central extension `1 → ℤ/p → E → A → 1` with `E` a finite
`p`-group. -/
def HasCentralLifts (p : ℕ) (P : Type u) [Group P] [TopologicalSpace P] : Prop :=
  ∀ (E A : Type u) [Group E] [Group A] [Finite E], IsPGroup p E → ∀ β : E →* A,
    Function.Surjective β → ∀ ι : Multiplicative (ZMod p) →* E, Function.Injective ι →
      ι.range = β.ker → (∀ z e, ι z * e = e * ι z) → ∀ ψ : P →* A, IsOpen (ψ.ker : Set P) →
        ∃ ψ' : P →* E, IsOpen (ψ'.ker : Set P) ∧ ∀ g, β (ψ' g) = ψ g

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {I : Type*}
  [DecidableEq I] (b : Module.Basis I (ZMod p) (locConstChars p P))

/-- **Existence of homomorphisms.** If `P` has central lifts and `x` is a family converging to
`1` dual to the basis `b`, every finitely supported family in a finite `p`-group is the image of
`x` under a homomorphism with open kernel. -/
theorem exists_hom_of_hasCentralLifts (hL : HasCentralLifts p P) {x : I → P}
    (hxb : ∀ i j, (b i : P → ZMod p) (x j) = if i = j then 1 else 0)
    (hx : ∀ U : OpenNormalSubgroup P, {i | x i ∉ U.toSubgroup}.Finite)
    (H : Type u) [Group H] [Finite H] (hH : IsPGroup p H) (h : I → H)
    (hh : {i | h i ≠ 1}.Finite) :
    ∃ φ : P →* H, IsOpen (φ.ker : Set P) ∧ ∀ i, φ (x i) = h i := by
  classical
  suffices key : ∀ n : ℕ, ∀ (H : Type u) [Group H] [Finite H], Nat.card H = n → IsPGroup p H →
      ∀ h : I → H, {i | h i ≠ 1}.Finite →
        ∃ φ : P →* H, IsOpen (φ.ker : Set P) ∧ ∀ i, φ (x i) = h i from
    key _ H rfl hH h hh
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ hn hH h hh
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine ⟨1, ?_, fun i => Subsingleton.elim _ _⟩
    rw [MonoidHom.ker_one]
    exact isOpen_univ
  -- a central element of order `p`
  have hZc := hH.center_nontrivial
  obtain ⟨z, hz⟩ : ∃ z : Subgroup.center H, orderOf z = p := by
    apply exists_prime_orderOf_dvd_card' p
    obtain ⟨k, hk0, hk⟩ := (hH.to_subgroup (Subgroup.center H)).nontrivial_iff_card.mp hZc
    rw [hk]
    exact dvd_pow_self p hk0.ne'
  let Z : Subgroup H := Subgroup.zpowers (z : H)
  have hZcen : Z ≤ Subgroup.center H := (Subgroup.zpowers_le).mpr z.2
  have : Z.Normal := Subgroup.normal_of_le_center hZcen
  have hZcard : Nat.card Z = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
  let e : Multiplicative (ZMod p) ≃* Z :=
    mulEquivOfPrimeCardEq Langlands.ProP.nat_card_multiplicative_zmod hZcard
  let ι : Multiplicative (ZMod p) →* H := Z.subtype.comp e.toMonoidHom
  have hιinj : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hιrange : ι.range = (QuotientGroup.mk' Z).ker := by
    rw [QuotientGroup.ker_mk']
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, by simp [ι]⟩
  have hcent : ∀ a y, ι a * y = y * ι a := fun a y =>
    ((Subgroup.mem_center_iff.mp (hZcen (e a).2)) y).symm
  -- the induction hypothesis for `H ⧸ Z`
  have hlt : Nat.card (H ⧸ Z) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup Z, hZcard]
    exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
  obtain ⟨φ', hφ'o, hφ'x⟩ := ih _ hlt (H ⧸ Z) rfl (hH.to_quotient Z)
    (fun i => (h i : H ⧸ Z)) (hh.subset fun i hi h1 => hi (by simp [h1]))
  obtain ⟨ψ, hψo, hψ⟩ := hL H (H ⧸ Z) hH (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)
    ι hιinj hιrange hcent φ' hφ'o
  -- corrections by a locally constant character
  have hmem : ∀ i, ∃ a, ι a = (ψ (x i))⁻¹ * h i := by
    intro i
    rw [← MonoidHom.mem_range, hιrange, MonoidHom.mem_ker, map_mul, map_inv, hψ, hφ'x]
    exact inv_mul_cancel _
  choose c' hc' using hmem
  let c : I → ZMod p := fun i => Multiplicative.toAdd (c' i)
  let K : OpenNormalSubgroup P :=
    { toSubgroup := ψ.ker, isOpen' := hψo, isNormal' := inferInstance }
  have hcfin : (Function.support c).Finite := by
    refine (hh.union (hx K)).subset fun i hi => ?_
    by_contra hni
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hni
    obtain ⟨h1, hk⟩ := hni
    apply hi
    have hk' : ψ (x i) = 1 := hk
    have : ι (c' i) = ι 1 := by rw [hc', h1, hk', inv_one, one_mul, map_one]
    simp [c, hιinj this]
  let l : I →₀ ZMod p := Finsupp.ofSupportFinite c hcfin
  let lam : locConstChars p P := b.repr.symm l
  have hlamx : ∀ j, (lam : P → ZMod p) (x j) = c j := by
    intro j
    rw [apply_eq_repr_of_dual b hxb]
    simp [lam, l, Finsupp.ofSupportFinite_coe]
  let φ : P →* H :=
    { toFun := fun g => ψ g * ι (Multiplicative.ofAdd ((lam : P → ZMod p) g))
      map_one' := by simp [map_one_of_mem_locConstChars lam.2]
      map_mul' := fun g g' => by
        simp only [lam.2.1 g g', ofAdd_add, map_mul]
        rw [mul_assoc (ψ g), mul_assoc (ψ g)]
        congr 1
        rw [← mul_assoc, ← mul_assoc, hcent _ (ψ g')] }
  refine ⟨φ, ?_, fun i => ?_⟩
  · have hloc : IsLocallyConstant φ :=
      (Langlands.ProP.isLocallyConstant_of_isOpen_ker ψ hψo).comp₂ lam.2.2
        (fun a t => a * ι (Multiplicative.ofAdd t))
    rw [MonoidHom.coe_ker]
    exact hloc.isOpen_fiber 1
  · change ψ (x i) * ι (Multiplicative.ofAdd ((lam : P → ZMod p) (x i))) = h i
    rw [hlamx]
    change ψ (x i) * ι (c' i) = h i
    rw [hc', mul_inv_cancel_left]

variable [CompactSpace P] [ZeroDimensionalSpace P]

/-- **Uniqueness of homomorphisms.** In a group whose open normal quotients are `p`-groups, two
homomorphisms with open kernel that agree on a family dual to a basis of the locally constant
characters are equal. -/
theorem hom_eq_of_dual (hG : ∀ U : OpenNormalSubgroup P, IsPGroup p (P ⧸ U.toSubgroup))
    {x : I → P} (hxb : ∀ i j, (b i : P → ZMod p) (x j) = if i = j then 1 else 0)
    {H : Type*} [Group H] (φ₁ φ₂ : P →* H) (h₁ : IsOpen (φ₁.ker : Set P))
    (h₂ : IsOpen (φ₂.ker : Set P)) (heq : ∀ i, φ₁ (x i) = φ₂ (x i)) : φ₁ = φ₂ := by
  let S : Subgroup P := MonoidHom.eqLocus φ₁ φ₂
  suffices hS : S = ⊤ by
    ext g
    have : g ∈ S := hS ▸ Subgroup.mem_top g
    exact this
  have hSo : IsOpen (S : Set P) := by
    refine Subgroup.isOpen_mono (H₁ := φ₁.ker ⊓ φ₂.ker) (fun g hg => ?_) (h₁.inter h₂)
    have hg₁ : φ₁ g = 1 := hg.1
    have hg₂ : φ₂ g = 1 := hg.2
    change φ₁ g = φ₂ g
    rw [hg₁, hg₂]
  by_contra hne
  obtain ⟨χ, hχ1, hχo, hSχ⟩ :=
    Langlands.ProP.exists_ne_one_le_ker hG (Subgroup.isClosed_of_isOpen _ hSo) hne
  let v : locConstChars p P := ⟨_, toAdd_mem_locConstChars χ hχo⟩
  have hv : b.repr v = 0 := by
    ext j
    rw [← apply_eq_repr_of_dual b hxb]
    have : χ (x j) = 1 := hSχ (heq j)
    simp [v, this]
  have hv0 : v = 0 := b.repr.map_eq_zero_iff.mp hv
  apply hχ1
  ext g
  have := congrFun (congrArg Subtype.val hv0) g
  simpa [v] using this

/-- **The lifting criterion for free pro-`p` groups** (Katz 1986, (2.3.5), criterion (3),
p. 96). A pro-`p` group with central lifts is a free pro-`p` group. -/
theorem isFreeProPGroup_of_hasCentralLifts {P : Type u} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (hP : IsProPGroup p P) (hL : HasCentralLifts p P) :
    IsFreeProPGroup p P := by
  classical
  obtain ⟨hc, ht2, htd, hG⟩ := hP
  let b := Module.Basis.ofVectorSpace (ZMod p) (locConstChars p P)
  obtain ⟨x, hxb, hx⟩ := exists_dual_family b
  have hxU : ∀ U : OpenNormalSubgroup P, {i | x i ∉ U.toSubgroup}.Finite := by
    intro U
    have := hx (U.isOpen.mem_nhds U.toSubgroup.one_mem)
    rwa [Filter.mem_map, Filter.mem_cofinite] at this
  refine ⟨⟨hc, ht2, htd, hG⟩, _, x, hxU, fun H _ _ hH h hh => ?_⟩
  obtain ⟨φ, hφo, hφx⟩ := exists_hom_of_hasCentralLifts b hL hxb hxU H hH h hh
  exact ⟨φ, ⟨hφo, hφx⟩, fun φ' hφ' =>
    hom_eq_of_dual b hG hxb φ' φ hφ'.1 hφo fun i => (hφ'.2 i).trans (hφx i).symm⟩

end Criterion

section MaximalProP

variable {p : ℕ} [Fact p.Prime]

/-- **The maximal pro-`p` quotient is free when `H²` vanishes** (Katz 1986, (2.3.8.1),
p. 96). For a compact group `G` with vanishing continuous `H²(G, 𝔽_p)` (trivial coefficients),
the maximal pro-`p` quotient `G(p)` is a free pro-`p` group. -/
theorem isFreeProPGroup_maximalProPQuotient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [Subsingleton (continuousCohomology 2 (TopRep.of
      (ContRepresentation.trivial (ZMod p) G (ULift.{u} (ZMod p)))))] :
    IsFreeProPGroup p (maximalProPQuotient p G) := by
  refine isFreeProPGroup_of_hasCentralLifts isProPGroup_maximalProPQuotient ?_
  intro E A _ _ _ hE β hβ ι hι hιβ hcent ψ hψ
  let e : Multiplicative (ULift.{u} (ZMod p)) ≃* Multiplicative (ZMod p) :=
    AddEquiv.toMultiplicative AddEquiv.ulift
  have hrange : (ι.comp e.toMonoidHom).range = β.ker := by
    rw [← hιβ]
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, by simp⟩
  obtain ⟨ψ₀, hψ₀o, hψ₀⟩ := Langlands.Continuous.exists_lift_of_subsingleton_two
    (k := ZMod p) (G := G) (M := ULift.{u} (ZMod p)) β hβ (ι.comp e.toMonoidHom)
    (hι.comp e.injective) hrange (fun z y => hcent _ y)
    (ψ.comp (QuotientGroup.mk' (maximalProPKernel p G)))
    (hψ.preimage QuotientGroup.continuous_mk)
  have hle : maximalProPKernel p G ≤ ψ₀.ker := maximalProPKernel_le_ker hE ψ₀ hψ₀o
  let ψ' : maximalProPQuotient p G →* E := QuotientGroup.lift _ ψ₀ hle
  refine ⟨ψ', ?_, fun q => ?_⟩
  · rw [← (QuotientGroup.isQuotientMap_mk (maximalProPKernel p G)).isOpen_preimage]
    convert hψ₀o using 1
    ext g
    simp [ψ', MonoidHom.mem_ker]
  · induction q using QuotientGroup.induction_on with
    | H g => exact hψ₀ g

end MaximalProP

end Langlands.Henniart.Laumon
