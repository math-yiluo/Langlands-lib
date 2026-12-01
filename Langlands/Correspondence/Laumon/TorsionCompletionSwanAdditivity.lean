import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.EndWildInertiaPGroup
import Langlands.LocalFactor.Ramification.Herbrand.LocalWildRestriction
import WeilConjectures.AlgebraicGeometry.Sites.GaloisModule
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Stalk
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import WeilConjectures.ConstructibleSheaf.KernelCokernel

/-!
# Additivity of the torsion Swan conductor

`torsionCompletionSwan Λ F D` (in `EulerPoincare`) is the Swan conductor of an étale sheaf `F` of
modules over a finite field `Λ` at a place of the function field of a curve, computed through a
completion datum `D`: the integral over `v ∈ (0, ∞)` of `log_{|Λ|} (|M| / |M^{G^v}|)`, where `M`
is the local Galois module of `F` at the place and `G^v` the upper ramification groups of the
completed field `κ((t))`. This module proves that it is additive on short exact sequences of
sheaves with finite middle term when the characteristic of `Λ` differs from the residue
characteristic (Raynaud 1965, §1, Proposition 1 (a), p. 131).

For `v > 0` the group `G^v` lies in the wild inertia group, a pro-`p`-group with `p` the residue
characteristic, so it acts on a finite discrete module through a finite `p`-group, and averaging
over that `p`-group shows that taking `G^v`-invariants is exact on modules killed by a prime
`ℓ ≠ p` (`natCard_invariants_eq_mul`). Hence the integrands add up for each `v > 0`
(`swanIntegrand_add`), and since they are integrable (`integrableOn_swanIntegrand`) the integrals
add up (`integral_swanIntegrand_add`). The local Galois module is the stalk at a geometric point,
an exact functor of the sheaf (`shortExact_map_torsionBoundaryFiber`), which gives
`torsionCompletionSwan_add` and, on an integral scheme over a field `k` with
`ringChar Λ ≠ ringChar k`, `torsionCompletionSwan_add_of_ringChar_ne`.
-/

noncomputable section

universe u v

open CategoryTheory Limits

namespace Langlands.Henniart.Laumon

section Algebra

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- In a short exact sequence `0 → A → B → C → 0` of abelian groups, `|B| = |A| · |C|`. -/
theorem natCard_eq_mul_of_exact (f : A →+ B) (g : B →+ C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : ∀ b, g b = 0 → ∃ a, f a = b) (hgf : ∀ a, g (f a) = 0) :
    Nat.card B = Nat.card A * Nat.card C := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv]
  congr 1
  have hker : g.ker = f.range := by
    ext b
    exact ⟨fun hb ↦ hfg b hb, fun ⟨a, ha⟩ ↦ ha ▸ hgf a⟩
  rw [hker]
  exact (Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv).symm

variable {Γ : Type*} [Group Γ]

/-- The permutations of `V` given by a multiplicative family `ρ` of endomorphisms. -/
def permOfMul {V : Type*} [AddCommGroup V] (ρ : Γ → V →+ V) (hone : ∀ x, ρ 1 x = x)
    (hmul : ∀ a b x, ρ (a * b) x = ρ a (ρ b x)) : Γ →* Equiv.Perm V where
  toFun γ :=
    { toFun := ρ γ
      invFun := ρ γ⁻¹
      left_inv := fun x ↦ by rw [← hmul, inv_mul_cancel, hone]
      right_inv := fun x ↦ by rw [← hmul, mul_inv_cancel, hone] }
  map_one' := Equiv.ext hone
  map_mul' a b := Equiv.ext (hmul a b)

/-- **Invariants of a group acting through a `p`-group are exact on `ℓ`-torsion.** Let `Γ` act
additively on abelian groups `V₁, V₂, V₃`, with an equivariant short exact sequence
`0 → V₁ → V₂ → V₃ → 0`, `V₂` finite and `V₃` killed by a prime `ℓ`. If every element of a
subgroup `H` has a `p`-power power acting trivially on `V₂`, for a prime `p ≠ ℓ`, then
`|V₂^H| = |V₁^H| · |V₃^H|`. The image of `H` in the automorphisms of `V₂` is a finite
`p`-group, and averaging over it lifts `H`-invariants of `V₃` to `H`-invariants of `V₂`. -/
theorem natCard_invariants_eq_mul (H : Subgroup Γ) {V₁ V₂ V₃ : Type*} [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup V₃] [Finite V₂]
    (ρ₁ : Γ → V₁ →+ V₁) (ρ₂ : Γ → V₂ →+ V₂) (ρ₃ : Γ → V₃ →+ V₃)
    (hone : ∀ x, ρ₂ 1 x = x) (hmul : ∀ a b x, ρ₂ (a * b) x = ρ₂ a (ρ₂ b x))
    (f : V₁ →+ V₂) (g : V₂ →+ V₃) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : ∀ b, g b = 0 → ∃ a, f a = b) (hgf : ∀ a, g (f a) = 0)
    (hfc : ∀ γ x, f (ρ₁ γ x) = ρ₂ γ (f x)) (hgc : ∀ γ x, g (ρ₂ γ x) = ρ₃ γ (g x))
    (p ℓ : ℕ) (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) (htors : ∀ x : V₃, ℓ • x = 0)
    (hpow : ∀ γ ∈ H, ∃ n : ℕ, ∀ x : V₂, ρ₂ (γ ^ p ^ n) x = x) :
    Nat.card {x : V₂ // ∀ γ ∈ H, ρ₂ γ x = x} =
      Nat.card {x : V₁ // ∀ γ ∈ H, ρ₁ γ x = x} * Nat.card {x : V₃ // ∀ γ ∈ H, ρ₃ γ x = x} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let I₁ : AddSubgroup V₁ :=
    { carrier := {x | ∀ γ ∈ H, ρ₁ γ x = x}
      add_mem' := fun ha hb γ hγ ↦ by rw [map_add, ha γ hγ, hb γ hγ]
      zero_mem' := fun γ _ ↦ map_zero _
      neg_mem' := fun ha γ hγ ↦ by rw [map_neg, ha γ hγ] }
  let I₂ : AddSubgroup V₂ :=
    { carrier := {x | ∀ γ ∈ H, ρ₂ γ x = x}
      add_mem' := fun ha hb γ hγ ↦ by rw [map_add, ha γ hγ, hb γ hγ]
      zero_mem' := fun γ _ ↦ map_zero _
      neg_mem' := fun ha γ hγ ↦ by rw [map_neg, ha γ hγ] }
  let I₃ : AddSubgroup V₃ :=
    { carrier := {x | ∀ γ ∈ H, ρ₃ γ x = x}
      add_mem' := fun ha hb γ hγ ↦ by rw [map_add, ha γ hγ, hb γ hγ]
      zero_mem' := fun γ _ ↦ map_zero _
      neg_mem' := fun ha γ hγ ↦ by rw [map_neg, ha γ hγ] }
  -- the image `T` of `H` in the permutations of `V₂` is a finite `p`-group
  let ψ := permOfMul ρ₂ hone hmul
  let T := H.map ψ
  let : Fintype T := Fintype.ofFinite T
  have hT : IsPGroup p T := by
    rintro ⟨τ, hτ⟩
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hτ
    obtain ⟨n, hn⟩ := hpow γ hγ
    refine ⟨n, Subtype.ext ?_⟩
    change ψ γ ^ p ^ n = 1
    rw [← map_pow]
    exact Equiv.ext hn
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hT
  have hcop : Nat.Coprime (p ^ k) ℓ :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hℓ).mpr hpℓ)
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hℓ.one_lt
  have hsmul : ∀ (n : ℕ) (x : V₃), n • x = (n % ℓ) • x := fun n x ↦ by
    conv_lhs => rw [← Nat.mod_add_div n ℓ]
    rw [add_nsmul, mul_comm, mul_nsmul, htors, add_zero]
  -- averaging lifts invariants of `V₃`
  have hlift : ∀ z ∈ I₃, ∃ y ∈ I₂, g y = z := by
    intro z hz
    obtain ⟨y, rfl⟩ := hg z
    let s : V₂ := ∑ τ : T, (τ : Equiv.Perm V₂) y
    refine ⟨a • s, ?_, ?_⟩
    · intro γ hγ
      rw [map_nsmul]
      congr 1
      change ρ₂ γ (∑ τ : T, (τ : Equiv.Perm V₂) y) = _
      rw [map_sum]
      let t : T := ⟨ψ γ, Subgroup.mem_map_of_mem ψ hγ⟩
      refine (Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun τ ↦ ?_)
      rfl
    · have hτ : ∀ τ : T, g ((τ : Equiv.Perm V₂) y) = g y := by
        rintro ⟨τ, hτ⟩
        obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hτ
        change g (ρ₂ γ y) = g y
        rw [hgc, hz γ hγ]
      rw [map_nsmul, map_sum, Finset.sum_congr rfl fun τ _ ↦ hτ τ, Finset.sum_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, hk, smul_smul, mul_comm, hsmul, ha,
        one_smul]
  -- the restricted sequence of invariants is exact
  let f' : I₁ →+ I₂ :=
    { toFun := fun x ↦ ⟨f x.1, fun γ hγ ↦ by rw [← hfc, x.2 γ hγ]⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1) }
  let g' : I₂ →+ I₃ :=
    { toFun := fun x ↦ ⟨g x.1, fun γ hγ ↦ by rw [← hgc, x.2 γ hγ]⟩
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun x y ↦ Subtype.ext (map_add g x.1 y.1) }
  have key := natCard_eq_mul_of_exact f' g'
    (fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h)))
    (fun z ↦ by
      obtain ⟨y, hy, hyz⟩ := hlift z.1 z.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩)
    (fun y hy ↦ by
      obtain ⟨x, hx⟩ := hfg y.1 (congrArg Subtype.val hy)
      refine ⟨⟨x, fun γ hγ ↦ hf ?_⟩, Subtype.ext hx⟩
      rw [hfc, hx, y.2 γ hγ])
    (fun x ↦ Subtype.ext (hgf x.1))
  exact key

end Algebra

section Galois

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] {G : Type*} [Group G]
  [TopologicalSpace G]

/-- A finite discrete module `M` of a topological group `G`, on which `Gal(Ω/K)` acts through a
continuous homomorphism `φ`, is fixed by `Gal(Ω/L)` for some finite Galois subextension `L`:
the elements of `Gal(Ω/K)` acting trivially on `M` form an open subgroup. -/
theorem exists_fixingSubgroup_forall_ρ_eq (M : Action AddCommGrpCat.{v} G) [Finite M.V]
    (hM : Action.IsDiscreteModule M) (φ : Gal(Ω/K) →* G) (hφ : Continuous φ) :
    ∃ L : FiniteGaloisIntermediateField K Ω, ∀ σ ∈ L.fixingSubgroup, ∀ m : M.V,
      (M.ρ (φ σ)).asHom.hom m = m := by
  let A : Set Gal(Ω/K) := ⋂ m : M.V, φ ⁻¹' (M.stabilizer m : Set G)
  have hA : A ∈ nhds (1 : Gal(Ω/K)) := by
    refine (isOpen_iInter_of_finite fun m ↦ (hM m).preimage hφ).mem_nhds ?_
    simp only [Set.mem_iInter, Set.mem_preimage, map_one, SetLike.mem_coe]
    exact fun m ↦ (M.stabilizer m).one_mem
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois A).mp hA
  exact ⟨L, fun σ hσ m ↦ Action.mem_stabilizer.mp (Set.mem_iInter.mp (hL hσ) m)⟩

end Galois

section LocalField

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Langlands.LocalGalois Langlands.LocalGalois.SepClosed Langlands.Ramification.Local

variable (κ : Type u) [Field κ] [Finite κ]

local instance : NontriviallyNormedField (LaurentSeries κ) := localNormedField (LaurentSeries κ)
local instance : IsUltrametricDist (LaurentSeries κ) := localNormedField_ultrametric _
local instance : CompleteSpace (LaurentSeries κ) := localNormedField_complete _
local instance : Finite (IsLocalRing.ResidueField (baseIntegers (LaurentSeries κ))) :=
  localResidue_finite _

local notation "X" => LaurentSeries κ
local notation "Ωx" => SeparableClosure (LaurentSeries κ)

variable {κ} in
/-- Every element of the wild inertia group of `κ((t))` has a `p`-power power, `p` the
characteristic of `κ`, in the subgroup fixing any finite Galois extension: its restriction lies
in the first lower ramification group, a `p`-group. -/
theorem exists_pow_mem_fixingSubgroup_of_mem_localWildInertia {σ : Gal(Ωx/X)}
    (hσ : σ ∈ localWildInertia X Ωx) (L : FiniteGaloisIntermediateField X Ωx) :
    ∃ n : ℕ, σ ^ (ringChar κ) ^ n ∈ L.fixingSubgroup := by
  have hW : localWildInertia X Ωx = ⨅ L : FiniteGaloisIntermediateField X Ωx,
      (lowerRamificationGroup (localTopologicalData X L) X 1).comap
        (absoluteFiniteRestriction X Ωx L).toMonoidHom :=
    absoluteUpperWildInertia X Ωx
  have hσL : (absoluteFiniteRestriction X Ωx L).toMonoidHom σ ∈
      lowerRamificationGroup (localTopologicalData X L) X 1 := by
    rw [hW] at hσ
    exact Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp hσ L)
  obtain ⟨n, hn⟩ := isPGroup_lowerRamificationGroup_one_level κ L ⟨_, hσL⟩
  refine ⟨n, ?_⟩
  have h1 : (absoluteFiniteRestriction X Ωx L).toMonoidHom (σ ^ (ringChar κ) ^ n) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val hn
  have h2 : σ ^ (ringChar κ) ^ n ∈ (AlgEquiv.restrictNormalHom L.toIntermediateField).ker := h1
  rwa [IntermediateField.restrictNormalHom_ker] at h2

/-- For each finite Galois extension `L` of `κ((t))`, some upper ramification group `G^u` with
`u > 0` fixes `L`. -/
theorem exists_pos_forall_mem_fixingSubgroup (L : FiniteGaloisIntermediateField X Ωx) :
    ∃ u : ℝ, 0 < u ∧ ∀ σ ∈ localAbsoluteUpperRamificationGroup X Ωx u, σ ∈ L.fixingSubgroup := by
  obtain ⟨u, hu, h⟩ := exists_pos_forall_absoluteFiniteRestriction_eq_one X Ωx L
  refine ⟨u, hu, fun σ hσ ↦ ?_⟩
  have h2 : σ ∈ (AlgEquiv.restrictNormalHom L.toIntermediateField).ker := h σ hσ
  rwa [IntermediateField.restrictNormalHom_ker] at h2

section Integrand

variable {κ} {G : Type*} [Group G] [TopologicalSpace G] (M : Action AddCommGrpCat.{v} G)

/-- The integrand `v ↦ log_b (|M| / |M^{G^v}|)` of the Swan conductor of a finite module `M`, on
which the upper ramification group `G^v` of `κ((t))` acts through `φ`. -/
def swanIntegrand (φ : Gal(Ωx/X) →* G) (b v : ℝ) : ℝ :=
  Real.logb b ((Nat.card M.V : ℝ) /
    Nat.card {m : M.V // ∀ g ∈ localAbsoluteUpperRamificationGroup X Ωx v,
      (M.ρ (φ g)).asHom.hom m = m})

omit [TopologicalSpace G] in
/-- The `G^v`-invariants of a finite module are a nonempty set: they contain `0`. -/
theorem natCard_invariants_pos (φ : Gal(Ωx/X) →* G) [Finite M.V] (v : ℝ) :
    0 < Nat.card {m : M.V // ∀ g ∈ localAbsoluteUpperRamificationGroup X Ωx v,
      (M.ρ (φ g)).asHom.hom m = m} :=
  Nat.card_pos_iff.2 ⟨⟨⟨0, fun _ _ ↦ map_zero _⟩⟩, inferInstance⟩

omit [TopologicalSpace G] in
/-- A finite module has at least as many elements as its `G^v`-invariants. -/
theorem natCard_invariants_le (φ : Gal(Ωx/X) →* G) [Finite M.V] (v : ℝ) :
    Nat.card {m : M.V // ∀ g ∈ localAbsoluteUpperRamificationGroup X Ωx v,
      (M.ρ (φ g)).asHom.hom m = m} ≤ Nat.card M.V :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

omit [TopologicalSpace G] in
/-- The number of `G^v`-invariants of a finite module increases with `v`, since the upper
ramification groups decrease. -/
theorem natCard_invariants_mono (φ : Gal(Ωx/X) →* G) [Finite M.V] {v w : ℝ} (h : v ≤ w) :
    Nat.card {m : M.V // ∀ g ∈ localAbsoluteUpperRamificationGroup X Ωx v,
      (M.ρ (φ g)).asHom.hom m = m} ≤
    Nat.card {m : M.V // ∀ g ∈ localAbsoluteUpperRamificationGroup X Ωx w,
      (M.ρ (φ g)).asHom.hom m = m} :=
  Nat.card_le_card_of_injective
    (fun m ↦ ⟨m.1, fun g hg ↦ m.2 g (localAbsoluteUpperRamificationGroup_antitone X Ωx h hg)⟩)
    (fun a b hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab))

omit [TopologicalSpace G] in
/-- The Swan integrand is antitone, since the upper ramification groups decrease. -/
theorem swanIntegrand_antitone (φ : Gal(Ωx/X) →* G) [Finite M.V] {b : ℝ} (hb : 1 < b) :
    Antitone (swanIntegrand M φ b) := by
  intro v w h
  have hM : (0 : ℝ) < Nat.card M.V := by
    exact_mod_cast Nat.card_pos_iff.2 ⟨⟨0⟩, inferInstance⟩
  refine Real.logb_le_logb_of_le hb (div_pos hM (by exact_mod_cast natCard_invariants_pos M φ w)) ?_
  exact div_le_div_of_nonneg_left hM.le (by exact_mod_cast natCard_invariants_pos M φ v)
    (by exact_mod_cast natCard_invariants_mono M φ h)

/-- The Swan integrand of a finite discrete module vanishes from some index on: some upper
ramification group acts trivially. -/
theorem exists_swanIntegrand_eq_zero (φ : Gal(Ωx/X) →* G) [Finite M.V] (hM : Action.IsDiscreteModule M)
    (hφ : Continuous φ) (b : ℝ) : ∃ u₀ : ℝ, ∀ v, u₀ ≤ v → swanIntegrand M φ b v = 0 := by
  obtain ⟨L, hL⟩ := exists_fixingSubgroup_forall_ρ_eq M hM φ hφ
  obtain ⟨u₀, -, hu₀⟩ := exists_pos_forall_mem_fixingSubgroup κ L
  refine ⟨u₀, fun v hv ↦ ?_⟩
  have hcard : Nat.card {m : M.V // ∀ g ∈ localAbsoluteUpperRamificationGroup X Ωx v,
      (M.ρ (φ g)).asHom.hom m = m} = Nat.card M.V :=
    Nat.card_congr ⟨Subtype.val, fun m ↦ ⟨m, fun g hg ↦ hL g
      (hu₀ g (localAbsoluteUpperRamificationGroup_antitone X Ωx hv hg)) m⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hM : (Nat.card M.V : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos_iff.2 ⟨⟨0⟩, inferInstance⟩).ne'
  rw [swanIntegrand, hcard, div_self hM, Real.logb_one]

/-- The Swan integrand of a finite discrete module is integrable on `(0, ∞)`. -/
theorem integrableOn_swanIntegrand (φ : Gal(Ωx/X) →* G) [Finite M.V] (hM : Action.IsDiscreteModule M)
    (hφ : Continuous φ) {b : ℝ} (hb : 1 < b) :
    MeasureTheory.IntegrableOn (swanIntegrand M φ b) (Set.Ioi 0) := by
  obtain ⟨u₀, hu₀⟩ := exists_swanIntegrand_eq_zero M φ hM hφ b
  have h₁ : MeasureTheory.IntegrableOn (swanIntegrand M φ b) (Set.Icc 0 u₀) :=
    ((swanIntegrand_antitone M φ hb).antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : MeasureTheory.IntegrableOn (swanIntegrand M φ b) (Set.Ioi u₀) :=
    MeasureTheory.integrableOn_zero.congr_fun (fun v hv ↦ (hu₀ v (le_of_lt hv)).symm)
      measurableSet_Ioi
  refine (h₁.union h₂).mono_set fun v (hv : 0 < v) ↦ ?_
  rcases le_or_gt v u₀ with h | h
  · exact Or.inl ⟨hv.le, h⟩
  · exact Or.inr h

end Integrand

section Additivity

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- An action embedding equivariantly into a discrete module is discrete. -/
theorem isDiscreteModule_of_injective {M N : Action AddCommGrpCat.{v} G} (f : M ⟶ N)
    (hf : Function.Injective f.hom.hom) (hN : Action.IsDiscreteModule N) :
    Action.IsDiscreteModule M := fun x ↦ by
  convert hN (f.hom.hom x) using 2
  ext g
  simp only [Action.mem_stabilizer, ← Action.hom_comm_apply]
  exact hf.eq_iff.symm

/-- An equivariant quotient of a discrete module is discrete. -/
theorem isDiscreteModule_of_surjective [SeparatelyContinuousMul G] {M N : Action AddCommGrpCat.{v} G}
    (f : M ⟶ N) (hf : Function.Surjective f.hom.hom) (hM : Action.IsDiscreteModule M) :
    Action.IsDiscreteModule N := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y
  refine Subgroup.isOpen_mono (fun g (hg : _ = _) ↦ ?_) (hM x)
  simp [← Action.hom_comm_apply, hg]

variable {κ}

/-- **Pointwise additivity of the Swan integrand.** For an equivariant short exact sequence
`0 → M₁ → M₂ → M₃ → 0` of finite discrete modules with `M₃` killed by a prime `ℓ` different
from the characteristic of `κ`, and `v > 0`, the integrand of `M₂` at `v` is the sum of those of
`M₁` and `M₃`: the group `G^v` acts on `M₂` through a finite `p`-group, so taking
`G^v`-invariants is exact (`natCard_invariants_eq_mul`). -/
theorem swanIntegrand_add (φ : Gal(Ωx/X) →* G) (hφ : Continuous φ)
    {M₁ M₂ M₃ : Action AddCommGrpCat.{v} G} [Finite M₂.V] (hM₂ : Action.IsDiscreteModule M₂)
    (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃) (hα : Function.Injective α.hom.hom)
    (hβ : Function.Surjective β.hom.hom) (hex : ∀ y, β.hom.hom y = 0 → ∃ x, α.hom.hom x = y)
    (hβα : ∀ x, β.hom.hom (α.hom.hom x) = 0) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓκ : ℓ ≠ ringChar κ)
    (htors : ∀ x : M₃.V, ℓ • x = 0) (b : ℝ) {v : ℝ} (hv : 0 < v) :
    swanIntegrand M₂ φ b v = swanIntegrand M₁ φ b v + swanIntegrand M₃ φ b v := by
  have : Finite M₁.V := Finite.of_injective _ hα
  have : Finite M₃.V := Finite.of_surjective _ hβ
  obtain ⟨L, hL⟩ := exists_fixingSubgroup_forall_ρ_eq M₂ hM₂ φ hφ
  have hp : (ringChar κ).Prime := CharP.char_is_prime κ (ringChar κ)
  have key := natCard_invariants_eq_mul (localAbsoluteUpperRamificationGroup X Ωx v)
    (fun γ ↦ (M₁.ρ (φ γ)).asHom.hom) (fun γ ↦ (M₂.ρ (φ γ)).asHom.hom)
    (fun γ ↦ (M₃.ρ (φ γ)).asHom.hom) (fun x ↦ by simp) (fun a b x ↦ by simp)
    α.hom.hom β.hom.hom hα hβ hex hβα (fun γ x ↦ Action.hom_comm_apply α (φ γ) x)
    (fun γ x ↦ Action.hom_comm_apply β (φ γ) x) (ringChar κ) ℓ hp hℓ hℓκ.symm htors
    (fun γ hγ ↦ by
      obtain ⟨n, hn⟩ := exists_pow_mem_fixingSubgroup_of_mem_localWildInertia
        (localAbsoluteUpperRamificationGroup_le_localWildInertia X Ωx hv hγ) L
      exact ⟨n, hL _ hn⟩)
  have h₁ := natCard_invariants_pos M₁ φ v
  have h₃ := natCard_invariants_pos M₃ φ v
  have hc₁ : 0 < Nat.card M₁.V := Nat.card_pos_iff.2 ⟨⟨0⟩, inferInstance⟩
  have hc₃ : 0 < Nat.card M₃.V := Nat.card_pos_iff.2 ⟨⟨0⟩, inferInstance⟩
  unfold swanIntegrand
  rw [key, natCard_eq_mul_of_exact α.hom.hom β.hom.hom hα hβ hex hβα]
  push_cast
  rw [mul_div_mul_comm, Real.logb_mul (div_pos (by exact_mod_cast hc₁)
    (by exact_mod_cast h₁)).ne' (div_pos (by exact_mod_cast hc₃) (by exact_mod_cast h₃)).ne']

/-- **Additivity of the Swan integral** over an equivariant short exact sequence of finite
discrete modules whose quotient is killed by a prime `ℓ` different from the characteristic
of `κ`. -/
theorem integral_swanIntegrand_add [SeparatelyContinuousMul G] (φ : Gal(Ωx/X) →* G)
    (hφ : Continuous φ) {M₁ M₂ M₃ : Action AddCommGrpCat.{v} G} [Finite M₂.V]
    (hM₂ : Action.IsDiscreteModule M₂) (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃)
    (hα : Function.Injective α.hom.hom) (hβ : Function.Surjective β.hom.hom)
    (hex : ∀ y, β.hom.hom y = 0 → ∃ x, α.hom.hom x = y)
    (hβα : ∀ x, β.hom.hom (α.hom.hom x) = 0) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓκ : ℓ ≠ ringChar κ)
    (htors : ∀ x : M₃.V, ℓ • x = 0) {b : ℝ} (hb : 1 < b) :
    ∫ v in Set.Ioi 0, swanIntegrand M₂ φ b v =
      (∫ v in Set.Ioi 0, swanIntegrand M₁ φ b v) + ∫ v in Set.Ioi 0, swanIntegrand M₃ φ b v := by
  have : Finite M₁.V := Finite.of_injective _ hα
  have : Finite M₃.V := Finite.of_surjective _ hβ
  rw [← MeasureTheory.integral_add
    (integrableOn_swanIntegrand M₁ φ (isDiscreteModule_of_injective α hα hM₂) hφ hb)
    (integrableOn_swanIntegrand M₃ φ (isDiscreteModule_of_surjective β hβ hM₂) hφ hb)]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦
    swanIntegrand_add φ hφ hM₂ α β hα hβ hex hβα ℓ hℓ hℓκ htors b hv

end Additivity

end LocalField

section Sheaf

open AlgebraicGeometry

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]
  {W : C.Opens} [Nonempty W]
  (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))

/-- The geometric point `Spec K(C)^sep → Spec K_Q → U` at the place `Q`. -/
def henselianGeometricPoint : Spec (.of (SeparableClosure C.functionField)) ⟶ U :=
  Scheme.specAlgebraMap (placeDecompositionField C W Q) (SeparableClosure C.functionField) ≫
    henselianPoint C U W Q

/-- The underlying abelian group of the local Galois module `torsionBoundaryModule Λ F Q`, as a
functor of the sheaf `F`. -/
def torsionBoundaryFiber :
    Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ) ⥤ AddCommGrpCat.{u + 1} :=
  Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q) ⋙
    sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) ⋙
    (Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).sheafFiber

/-- The underlying abelian group of the local Galois module at `Q` is the stalk at the geometric
point `Spec K(C)^sep → U`, naturally in the sheaf. -/
def torsionBoundaryFiberIso :
    torsionBoundaryFiber Λ U Q ≅
      (Scheme.pointSmallEtale (henselianGeometricPoint U Q)).sheafFiber ⋙
        forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1} :=
  Functor.isoWhiskerLeft _ ((Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).sheafFiberCompIso (forget₂ _ _)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Etale.upperStarCompUliftSheafFiberIso (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)
          (Scheme.specAlgebraMap (placeDecompositionField C W Q)
            (SeparableClosure C.functionField)) ≪≫
        (Scheme.pointSmallEtale _).uliftSheafFiberIso _) _

/-- The local Galois module `torsionBoundaryModule Λ F Q` at `Q`, as a functor of the sheaf
`F`. -/
def torsionBoundaryFunctor :
    Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ) ⥤
      Action AddCommGrpCat.{u + 1}
        Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) :=
  Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q) ⋙
    sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) ⋙
    (Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).sheafFiberAction (Scheme.galoisPointAct _ _)

/-- `torsionBoundaryFunctor` sends a sheaf to its local Galois module `torsionBoundaryModule`. -/
theorem torsionBoundaryFunctor_obj
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    (torsionBoundaryFunctor Λ U Q).obj F = torsionBoundaryModule Λ F Q :=
  rfl

/-- The underlying group homomorphism of `torsionBoundaryFunctor` on a morphism of sheaves is
`torsionBoundaryFiber` on that morphism. -/
theorem torsionBoundaryFunctor_map_hom
    {F G : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)} (f : F ⟶ G) :
    ((torsionBoundaryFunctor Λ U Q).map f).hom = (torsionBoundaryFiber Λ U Q).map f :=
  rfl

/-- `torsionBoundaryFiber` is left exact, being a stalk functor. -/
instance : PreservesFiniteLimits (torsionBoundaryFiber Λ U Q) :=
  preservesFiniteLimits_of_natIso (torsionBoundaryFiberIso Λ U Q).symm

/-- `torsionBoundaryFiber` is right exact, being a stalk functor. -/
instance : PreservesFiniteColimits (torsionBoundaryFiber Λ U Q) :=
  preservesFiniteColimits_of_natIso (torsionBoundaryFiberIso Λ U Q).symm

/-- `torsionBoundaryFiber` preserves zero morphisms. -/
instance : (torsionBoundaryFiber Λ U Q).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (torsionBoundaryFiberIso Λ U Q).symm

/-- Taking the local Galois module at `Q` is exact. -/
theorem shortExact_map_torsionBoundaryFiber
    {S : ShortComplex (Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))}
    (hS : S.ShortExact) : (S.map (torsionBoundaryFiber Λ U Q)).ShortExact :=
  hS.map_of_exact _

variable {Λ U Q}

/-- The underlying abelian group of the local Galois module at `Q` is additively isomorphic to
the stalk of the sheaf at the geometric point `Spec K(C)^sep → U`. -/
def torsionBoundaryFiberAddEquiv (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    (torsionBoundaryFiber Λ U Q).obj F ≃+
      ((Scheme.pointSmallEtale (henselianGeometricPoint U Q)).sheafFiber
        (A := ModuleCat.{u + 1} Λ)).obj F :=
  ((torsionBoundaryFiberIso Λ U Q).app F).addCommGroupIsoToAddEquiv

/-- The local Galois module at `Q` of a finite sheaf over a finite field is finite. -/
theorem finite_torsionBoundaryFiber [Finite Λ]
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    [Scheme.IsFiniteSheaf F] : Finite ((torsionBoundaryFiber Λ U Q).obj F) := by
  have : Module.Finite Λ ((Scheme.pointSmallEtale (henselianGeometricPoint U Q)).sheafFiber
      (A := ModuleCat.{u + 1} Λ) |>.obj F) :=
    (ModuleCat.isFinitelyGenerated_iff _).1
      (Scheme.IsFiniteSheaf.isFinitelyGenerated_sheafFiber
        (FA := fun M N : ModuleCat.{u + 1} Λ ↦ M →ₗ[Λ] N)
        (CA := fun M : ModuleCat.{u + 1} Λ ↦ M) (F := F) _ (henselianGeometricPoint U Q))
  have : Finite ((Scheme.pointSmallEtale (henselianGeometricPoint U Q)).sheafFiber
      (A := ModuleCat.{u + 1} Λ) |>.obj F) :=
    Module.finite_of_finite Λ
  exact Finite.of_equiv _ (torsionBoundaryFiberAddEquiv F).toEquiv.symm

/-- The local Galois module at `Q` of a sheaf of modules over a field `Λ` is killed by the
characteristic of `Λ`. -/
theorem ringChar_nsmul_torsionBoundaryFiber
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (x : (torsionBoundaryFiber Λ U Q).obj F) : ringChar Λ • x = 0 := by
  refine (torsionBoundaryFiberAddEquiv F).injective ?_
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul Λ, ringChar.Nat.cast_ringChar, zero_smul]

/-- The local Galois module at `Q` is a discrete module. -/
theorem isDiscreteModule_torsionBoundaryModule
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    Action.IsDiscreteModule (torsionBoundaryModule Λ F Q) :=
  Scheme.isDiscreteModule_galoisPoint _ _ _

end Sheaf

section SheafSwan

open AlgebraicGeometry

variable {Λ : Type (u + 1)} [Field Λ] {C : Scheme.{u}} [IsIntegral C] {U : C.Opens} [Nonempty U]
  {W : C.Opens} [Nonempty W] {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- `torsionCompletionSwan` is the integral of `swanIntegrand` over `(0, ∞)`, with base `|Λ|`. -/
theorem torsionCompletionSwan_eq_integral
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (D : PlaceCompletionDatum C W Q) :
    torsionCompletionSwan Λ F D = ∫ v in Set.Ioi 0,
      swanIntegrand (torsionBoundaryModule Λ F Q) D.φ.toMulEquiv.toMonoidHom (Nat.card Λ) v :=
  rfl

/-- **Additivity of the torsion Swan conductor** (Raynaud 1965, §1, Proposition 1 (a)). For a
short exact sequence `0 → F₁ → F₂ → F₃ → 0` of étale sheaves of modules over a finite field `Λ`
on `U`, with `F₂` finite, and a completion datum `D` at `Q` whose residue field has
characteristic different from that of `Λ`, `sw(F₂) = sw(F₁) + sw(F₃)`. -/
theorem torsionCompletionSwan_add [Finite Λ]
    {S : ShortComplex (Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))}
    (hS : S.ShortExact) [Scheme.IsFiniteSheaf S.X₂] (D : PlaceCompletionDatum C W Q)
    (hΛ : ringChar Λ ≠ ringChar D.κ) :
    torsionCompletionSwan Λ S.X₂ D =
      torsionCompletionSwan Λ S.X₁ D + torsionCompletionSwan Λ S.X₃ D := by
  have hS' := shortExact_map_torsionBoundaryFiber Λ U Q hS
  have : Finite (torsionBoundaryModule Λ S.X₂ Q).V := finite_torsionBoundaryFiber S.X₂
  have hb : (1 : ℝ) < Nat.card Λ := by exact_mod_cast Finite.one_lt_card
  simp only [torsionCompletionSwan_eq_integral]
  exact integral_swanIntegrand_add D.φ.toMulEquiv.toMonoidHom D.φ.continuous
    (isDiscreteModule_torsionBoundaryModule S.X₂)
    ((torsionBoundaryFunctor Λ U Q).map S.f) ((torsionBoundaryFunctor Λ U Q).map S.g)
    hS'.ab_injective_f hS'.ab_surjective_g ((ShortComplex.ab_exact_iff _).1 hS'.exact)
    (fun x ↦ (S.map (torsionBoundaryFiber Λ U Q)).ab_zero_apply x)
    (ringChar Λ) (CharP.char_is_prime Λ _) hΛ (ringChar_nsmul_torsionBoundaryFiber S.X₃) hb

/-- A ring homomorphism out of a division ring preserves the characteristic. -/
theorem ringChar_eq_of_ringHom {K L : Type*} [DivisionRing K] [NonAssocSemiring L] [Nontrivial L]
    (f : K →+* L) : ringChar K = ringChar L := by
  rw [ringChar.eq_iff, f.charP_iff_charP]
  exact ringChar.charP L

/-- The residue field of a completion datum at a place of the function field of an integral
scheme `X` over a field `k` has the characteristic of `k`: the ring homomorphisms
`k → K(X) → K_Q → κ((t)) ← κ` preserve the characteristic. -/
theorem ringChar_placeCompletionDatum_κ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [IsIntegral X.left] {W : X.left.Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ(X.left, W) (SeparableClosure X.left.functionField))}
    (D : PlaceCompletionDatum X.left W Q) : ringChar D.κ = ringChar k := by
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨genericPoint X.left, trivial⟩⟩
  rw [ringChar_eq_of_ringHom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop ≫ X.left.germToFunctionField ⊤).hom,
    ringChar_eq_of_ringHom
      (algebraMap X.left.functionField (placeDecompositionField X.left W Q)),
    ringChar_eq_of_ringHom D.ι₀, ringChar_eq_of_ringHom (algebraMap D.κ (LaurentSeries D.κ))]

/-- **Additivity of the torsion Swan conductor on a curve** (Raynaud 1965, §1,
Proposition 1 (a)). Let `X` be an integral scheme over a field `k`, `U ⊆ X` a nonempty open,
`Λ` a finite field of characteristic different from that of `k`, and
`0 → F₁ → F₂ → F₃ → 0` a short exact sequence of étale sheaves of `Λ`-modules on `U` with `F₂`
finite. For every completion datum `D` at a place `Q`, `sw(F₂) = sw(F₁) + sw(F₃)`. -/
theorem torsionCompletionSwan_add_of_ringChar_ne (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [IsIntegral X.left] {U : X.left.Opens} [Nonempty U] {Λ : Type (u + 1)} [Field Λ] [Finite Λ]
    (hΛ : ringChar Λ ≠ ringChar k)
    {S : ShortComplex (Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))}
    (hS : S.ShortExact) [Scheme.IsFiniteSheaf S.X₂] {W : X.left.Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ(X.left, W) (SeparableClosure X.left.functionField))}
    (D : PlaceCompletionDatum X.left W Q) :
    torsionCompletionSwan Λ S.X₂ D =
      torsionCompletionSwan Λ S.X₁ D + torsionCompletionSwan Λ S.X₃ D :=
  torsionCompletionSwan_add hS D (by rwa [ringChar_placeCompletionDatum_κ k X D])

end SheafSwan

end Langlands.Henniart.Laumon
