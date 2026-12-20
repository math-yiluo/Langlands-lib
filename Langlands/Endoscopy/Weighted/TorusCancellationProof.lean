import Langlands.Endoscopy.Weighted.TorusCancellation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Removing torus denominators from norms in a polynomial chart: proofs -/

noncomputable section
open Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
open LogGerm

universe t

private theorem prod_zpow_eq_zpow_sum {I G : Type*} [CommGroup G] (s : Finset I) (c : I → ℤ)
    (a : G) :
    ∏ i ∈ s, a ^ c i = a ^ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

section Algebra

variable {I ι : Type} [Fintype I] {F : Type t} [Field F]

theorem torusEval_add (α β : I → ℤ) (b : Torus F I) : eval (α + β) b = eval α b * eval β b := by
  simp only [eval, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem torusEval_zsmul (n : ℤ) (α : I → ℤ) (b : Torus F I) : eval (n • α) b = eval α b ^ n := by
  simp only [eval, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul]

theorem torusEval_one (α : I → ℤ) : eval α (1 : Torus F I) = 1 := by
  simp [eval]

/-- A unit power as a product of a power and a power of the inverse. -/
private theorem units_zpow_split (u : Fˣ) (z : ℤ) :
    ((u ^ z : Fˣ) : F) = (u : F) ^ z.toNat * ((u : F)⁻¹) ^ (-z).toNat := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp
  · simp [zpow_neg]

theorem torusEval_split (β : I → ℤ) (b : Torus F I) :
    (eval β b : F) = ∏ i, ((b i : F) ^ (β i).toNat * ((b i : F)⁻¹) ^ (-β i).toNat) := by
  simp only [eval, Units.coe_prod, units_zpow_split]

/-- The retraction `b ↦ b ν(b^α)⁻¹` onto the kernel of a primitive character. -/
def wallRetract (α ν : I → ℤ) (b : Torus F I) : Torus F I := fun i => b i * eval α b ^ (-ν i)

theorem torusEval_wallRetract (α ν β : I → ℤ) (b : Torus F I) :
    eval β (wallRetract α ν b) = eval β b * eval α b ^ (-(∑ i, β i * ν i)) := by
  simp only [eval, wallRetract, mul_zpow, Finset.prod_mul_distrib, ← zpow_mul]
  congr 1
  rw [prod_zpow_eq_zpow_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem torusEval_wallRetract_self {α ν : I → ℤ} (hν : ∑ i, α i * ν i = 1) (b : Torus F I) :
    eval α (wallRetract α ν b) = 1 := by
  rw [torusEval_wallRetract, hν, zpow_neg_one, mul_inv_cancel]

theorem wallRetract_one (α ν : I → ℤ) : wallRetract α ν (1 : Torus F I) = 1 := by
  funext i
  simp [wallRetract, torusEval_one]

/-- The generating functions `b^β p(x)` of `space`. -/
def spaceMonomial (β : I → ℤ) (p : MvPolynomial ι F) : Torus F I → (ι → F) → F :=
  fun b x => (eval β b : F) * MvPolynomial.eval x p

theorem spaceMonomial_mem {D : ℕ} (β : I → ℤ) {p : MvPolynomial ι F} (hp : p.totalDegree ≤ D) :
    spaceMonomial β p ∈ space F I ι D :=
  Submodule.subset_span ⟨β, p, hp, rfl⟩

/-- Induction over the spanning set of `space F I ι D`. -/
theorem space_induction {D : ℕ} (P : (Torus F I → (ι → F) → F) → Prop)
    (gen : ∀ (β : I → ℤ) (p : MvPolynomial ι F), p.totalDegree ≤ D → P (spaceMonomial β p))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (c : F) f, P f → P (c • f))
    {f : Torus F I → (ι → F) → F} (hf : f ∈ space F I ι D) : P f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨β, p, hp, rfl⟩ := hf
    exact gen β p hp
  | zero => exact zero
  | add f g _ _ hf hg => exact add f g hf hg
  | smul c f _ hf => exact smul c f hf

/-- Precomposition with a map of tori that pulls characters back to characters. -/
theorem space_comp_mem {D : ℕ} (ρ : Torus F I → Torus F I)
    (hρ : ∀ β : I → ℤ, ∃ γ : I → ℤ, ∀ b, eval β (ρ b) = eval γ b)
    {f : Torus F I → (ι → F) → F} (hf : f ∈ space F I ι D) :
    (fun b x => f (ρ b) x) ∈ space F I ι D := by
  refine space_induction (fun f => (fun b x => f (ρ b) x) ∈ space F I ι D)
    (fun β p hp => ?_) ?_ (fun f g hf hg => ?_) (fun c f hf => ?_) hf
  · obtain ⟨γ, hγ⟩ := hρ β
    have h : (fun b x => spaceMonomial β p (ρ b) x) = spaceMonomial γ p := by
      funext b x
      simp only [spaceMonomial, hγ]
    rw [h]
    exact spaceMonomial_mem γ hp
  · exact zero_mem _
  · exact add_mem hf hg
  · exact Submodule.smul_mem _ c hf

/-- For a fixed torus point, a function of the space is polynomial in `x`. -/
theorem space_exists_polynomial {D : ℕ} {f : Torus F I → (ι → F) → F} (hf : f ∈ space F I ι D)
    (b : Torus F I) : ∃ q : MvPolynomial ι F, ∀ x, f b x = MvPolynomial.eval x q := by
  refine space_induction (fun f => ∃ q : MvPolynomial ι F, ∀ x, f b x = MvPolynomial.eval x q)
    (fun β p _ => ?_) ?_ (fun f g hf hg => ?_) (fun c f hf => ?_) hf
  · exact ⟨MvPolynomial.C (eval β b : F) * p, fun x => by simp [spaceMonomial]⟩
  · exact ⟨0, fun x => by simp⟩
  · obtain ⟨q₁, h₁⟩ := hf
    obtain ⟨q₂, h₂⟩ := hg
    exact ⟨q₁ + q₂, fun x => by simp [h₁, h₂]⟩
  · obtain ⟨q, h⟩ := hf
    exact ⟨MvPolynomial.C c * q, fun x => by simp [h]⟩

/-- For a fixed `x`, a function of the space is Laurent in the torus coordinates. -/
theorem space_exists_laurent {D : ℕ} {f : Torus F I → (ι → F) → F} (hf : f ∈ space F I ι D)
    (x : ι → F) : ∃ (N : I → ℕ) (Q : MvPolynomial I F), ∀ b : Torus F I,
      (∏ i, (b i : F) ^ N i) * f b x = MvPolynomial.eval (fun i => (b i : F)) Q := by
  refine space_induction (fun f => ∃ (N : I → ℕ) (Q : MvPolynomial I F), ∀ b : Torus F I,
      (∏ i, (b i : F) ^ N i) * f b x = MvPolynomial.eval (fun i => (b i : F)) Q)
    (fun β p _ => ?_) ?_ (fun f g hf hg => ?_) (fun c f hf => ?_) hf
  · refine ⟨fun i => (-β i).toNat,
      MvPolynomial.C (MvPolynomial.eval x p) * ∏ i, MvPolynomial.X i ^ (β i).toNat, fun b => ?_⟩
    have hb : ∀ i, (b i : F) ^ (-β i).toNat *
        ((b i : F) ^ (β i).toNat * ((b i : F)⁻¹) ^ (-β i).toNat) = (b i : F) ^ (β i).toNat := by
      intro i
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ (Units.ne_zero _), one_pow, mul_one]
    simp only [spaceMonomial, torusEval_split, map_mul, map_prod, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => hb i,
      mul_comm]
  · exact ⟨0, 0, fun b => by simp⟩
  · obtain ⟨N₁, Q₁, h₁⟩ := hf
    obtain ⟨N₂, Q₂, h₂⟩ := hg
    refine ⟨N₁ + N₂, (∏ i, MvPolynomial.X i ^ N₂ i) * Q₁ + (∏ i, MvPolynomial.X i ^ N₁ i) * Q₂,
      fun b => ?_⟩
    simp only [Pi.add_apply, map_add, map_mul, map_prod, map_pow, MvPolynomial.eval_X, ← h₁ b,
      ← h₂ b, pow_add, Finset.prod_mul_distrib]
    ring
  · obtain ⟨N, Q, h⟩ := hf
    refine ⟨N, MvPolynomial.C c * Q, fun b => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_C, ← h b]
    ring

/-- `1 - y^(-m)` is `y - 1` times a Laurent polynomial whose shape does not depend on `y`. -/
private theorem one_sub_zpow_eq (m : ℤ) : ∃ (n : ℕ) (e : ℤ) (c : F), ∀ y : F, y ≠ 0 →
    1 - y ^ (-m) = (y - 1) * (c * ∑ j ∈ Finset.range n, y ^ (e + j)) := by
  have hsum : ∀ y : F, y ≠ 0 → ∀ (e : ℤ) (n : ℕ),
      y ^ (e + n) - y ^ e = (y - 1) * ∑ j ∈ Finset.range n, y ^ (e + j) := by
    intro y hy e n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih]
      have h : y ^ (e + ((n + 1 : ℕ) : ℤ)) = y ^ (e + n) * y := by
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ hy]
      rw [h]
      ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · refine ⟨n, -n, 1, fun y hy => ?_⟩
    have h := hsum y hy (-n) n
    rw [neg_add_cancel, zpow_zero] at h
    rw [one_mul, h]
  · refine ⟨n, 0, -1, fun y hy => ?_⟩
    have h := hsum y hy 0 n
    simp only [zero_add, zpow_zero, zpow_natCast] at h ⊢
    rw [neg_neg, zpow_natCast]
    linear_combination (-1 : F) * h

/-- Subtracting the retracted function leaves a multiple of the wall, with the
quotient in the same space. -/
theorem space_sub_wallRetract {D : ℕ} (α ν : I → ℤ) {f : Torus F I → (ι → F) → F}
    (hf : f ∈ space F I ι D) :
    ∃ g ∈ space F I ι D, ∀ b x, f b x - f (wallRetract α ν b) x = wall α b * g b x := by
  refine space_induction (fun f => ∃ g ∈ space F I ι D,
      ∀ b x, f b x - f (wallRetract α ν b) x = wall α b * g b x)
    (fun β p hp => ?_) ?_ (fun f g hf hg => ?_) (fun c f hf => ?_) hf
  · obtain ⟨n, e, c, hgeo⟩ := one_sub_zpow_eq (F := F) (∑ i, β i * ν i)
    refine ⟨∑ j ∈ Finset.range n, c • spaceMonomial (β + (e + j) • α) p,
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ c (spaceMonomial_mem _ hp), fun b x => ?_⟩
    have key := hgeo (eval α b : F) (Units.ne_zero _)
    simp only [spaceMonomial, wall, torusEval_wallRetract, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, torusEval_add,
      torusEval_zsmul]
    have hs : ∑ j ∈ Finset.range n, c * ((eval β b : F) * (eval α b : F) ^ (e + (j : ℤ)) *
        MvPolynomial.eval x p) = (eval β b : F) * MvPolynomial.eval x p *
          (c * ∑ j ∈ Finset.range n, (eval α b : F) ^ (e + (j : ℤ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hs]
    linear_combination ((eval β b : F) * MvPolynomial.eval x p) * key
  · exact ⟨0, zero_mem _, fun b x => by simp⟩
  · obtain ⟨g₁, hg₁, h₁⟩ := hf
    obtain ⟨g₂, hg₂, h₂⟩ := hg
    refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun b x => ?_⟩
    simp only [Pi.add_apply]
    linear_combination h₁ b x + h₂ b x
  · obtain ⟨g, hg, h⟩ := hf
    refine ⟨c • g, Submodule.smul_mem _ c hg, fun b x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * h b x

end Algebra

section Representation

variable {I ι : Type} [Fintype I] {F : Type t} [Field F]

/-- The generator `b^β q(x)` is represented by the monomial in the positive and
negative parts of `β` times `q`. -/
theorem represents_spaceMonomial {D : ℕ} (β : I → ℤ) {q : MvPolynomial ι F}
    (hq : q.totalDegree ≤ D) :
    ∃ p, Represents D p (spaceMonomial β q) := by
  refine ⟨(∏ i, MvPolynomial.X (Sum.inl (Sum.inl i)) ^ (β i).toNat *
      MvPolynomial.X (Sum.inl (Sum.inr i)) ^ (-β i).toNat) * MvPolynomial.rename Sum.inr q,
    fun z => ?_, fun b x => ?_⟩
  · have h : MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X)
        ((∏ i, MvPolynomial.X (Sum.inl (Sum.inl i)) ^ (β i).toNat *
          MvPolynomial.X (Sum.inl (Sum.inr i)) ^ (-β i).toNat) *
            MvPolynomial.rename Sum.inr q) =
        MvPolynomial.C (∏ i, z (Sum.inl i) ^ (β i).toNat * z (Sum.inr i) ^ (-β i).toNat) * q := by
      simp only [map_mul, map_prod, map_pow, MvPolynomial.bind₁_X_right, Sum.elim_inl,
        Function.comp_apply, MvPolynomial.bind₁_rename, Sum.elim_comp_inr,
        MvPolynomial.bind₁_X_left, AlgHom.id_apply]
    rw [h, MvPolynomial.C_mul']
    exact (MvPolynomial.totalDegree_smul_le _ _).trans hq
  · simp only [spaceMonomial, torusEval_split, map_mul, map_prod, map_pow, MvPolynomial.eval_X,
      Sum.elim_inl, splitParameters, Sum.elim_inr, MvPolynomial.eval_rename, Sum.elim_comp_inr]

/-- Every function of `space F I ι D` has a polynomial representative in the
torus coordinates, their inverses and `x`, of degree at most `D` in `x`. -/
theorem laurentRepresentation : RepresentationStatement.{t} := by
  intro F _ I ι _ _ D f hf
  refine space_induction (fun f => ∃ p, Represents D p f)
    (fun β q hq => represents_spaceMonomial β hq)
    ⟨0, fun z => by simp, fun b x => by simp⟩ (fun f g hf hg => ?_) (fun c f hf => ?_) hf
  · obtain ⟨p₁, hd₁, he₁⟩ := hf
    obtain ⟨p₂, hd₂, he₂⟩ := hg
    refine ⟨p₁ + p₂, fun z => ?_, fun b x => ?_⟩
    · rw [map_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hd₁ z) (hd₂ z))
    · simp only [map_add, he₁, he₂, Pi.add_apply]
  · obtain ⟨p, hd, he⟩ := hf
    refine ⟨c • p, fun z => ?_, fun b x => ?_⟩
    · rw [map_smul]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (hd z)
    · simp only [MvPolynomial.smul_eval, he, Pi.smul_apply, smul_eq_mul]

end Representation

section Topology

variable {I ι : Type} [Fintype I] {F : Type t} [NontriviallyNormedField F]

/-- Characters are continuous on the torus. -/
theorem continuous_torusEval (α : I → ℤ) : Continuous (eval α : Torus F I → Fˣ) :=
  continuous_finsetProd _ fun i _ => (continuous_zpow (α i)).comp (continuous_apply i)

theorem continuous_wall (α : I → ℤ) : Continuous (wall α : Torus F I → F) :=
  (Units.continuous_val.comp (continuous_torusEval α)).sub continuous_const

theorem continuous_wallRetract (α ν : I → ℤ) :
    Continuous (wallRetract α ν : Torus F I → Torus F I) :=
  continuous_pi fun i =>
    (continuous_apply i).mul ((continuous_zpow (-ν i)).comp (continuous_torusEval α))

/-- For a fixed `x`, a function of the space is continuous on the torus. -/
theorem space_continuous {D : ℕ} {f : Torus F I → (ι → F) → F} (hf : f ∈ space F I ι D)
    (x : ι → F) : Continuous fun b => f b x := by
  refine space_induction (fun f => Continuous fun b => f b x)
    (fun β p _ => ?_) ?_ (fun f g hf hg => ?_) (fun c f hf => ?_) hf
  · exact (Units.continuous_val.comp (continuous_torusEval β)).mul continuous_const
  · exact continuous_const
  · exact hf.add hg
  · exact continuous_const.mul hf

omit [Fintype I] in
/-- A neighborhood of one in the torus contains the units of a box with infinite sides. -/
theorem exists_box_of_mem_nhds_one {V : Set (Torus F I)} (hV : V ∈ 𝓝 (1 : Torus F I)) :
    ∃ s : I → Set F, (∀ i, (s i).Infinite) ∧
      ∀ y ∈ Set.pi Set.univ s, ∃ b ∈ V, ∀ i, (b i : F) = y i := by
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S, t, ht, hsub⟩ := hV
  refine ⟨fun i => Units.val '' t i, fun i => ?_, fun y hy => ?_⟩
  · have h : Units.val '' t i ∈ 𝓝 ((1 : Fˣ) : F) :=
      (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).image_mem_nhds.mpr (ht i)
    rw [Units.val_one] at h
    exact infinite_of_mem_nhds 1 h
  · choose b hb hby using fun i => hy i (Set.mem_univ i)
    exact ⟨b, hsub fun i _ => hb i, hby⟩

/-- A nonempty open set contains a box with infinite sides. -/
theorem exists_box_of_isOpen {U : Set (ι → F)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ s : ι → Set F, (∀ i, (s i).Infinite) ∧ Set.pi Set.univ s ⊆ U := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hV := hU.mem_nhds hx₀
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S, t, ht, hsub⟩ := hV
  exact ⟨t, fun i => infinite_of_mem_nhds (x₀ i) (ht i),
    fun y hy => hsub fun i _ => hy i (Set.mem_univ i)⟩

end Topology

/-- Vanishing on a primitive wall near one, for `x` in a nonempty open set,
gives divisibility by the wall within `space F I ι D`. -/
theorem wallDivision : DivisionStatement.{t} := by
  intro F _ I ι _ _ D α hα U hU hne f hf hvan
  obtain ⟨ν, hν⟩ := hα
  obtain ⟨g, hg, hfg⟩ := space_sub_wallRetract α ν hf
  refine ⟨g, hg, fun b x => ?_⟩
  have hfr : (fun b x => f (wallRetract α ν b) x) ∈ space F I ι D :=
    space_comp_mem _ (fun β => ⟨β + (-(∑ i, β i * ν i)) • α, fun b => by
      rw [torusEval_wallRetract, torusEval_add, torusEval_zsmul]⟩) hf
  have h1 : ∀ x ∈ U, ∀ b, f (wallRetract α ν b) x = 0 := by
    intro x hx
    obtain ⟨N, Q, hQ⟩ := space_exists_laurent hfr x
    have hQ' : ∀ b : Torus F I, (∏ i, (b i : F) ^ N i) * f (wallRetract α ν b) x =
        MvPolynomial.eval (fun i => (b i : F)) Q := hQ
    have hev : ∀ᶠ b in 𝓝 (1 : Torus F I), f (wallRetract α ν b) x = 0 := by
      have ht : Tendsto (wallRetract α ν) (𝓝 (1 : Torus F I)) (𝓝 1) := by
        simpa [wallRetract_one] using (continuous_wallRetract (F := F) α ν).tendsto 1
      filter_upwards [ht.eventually (hvan x hx)] with b hb
      exact hb (torusEval_wallRetract_self hν b)
    obtain ⟨s, hs, hsV⟩ := exists_box_of_mem_nhds_one hev
    have hQ0 : Q = 0 := by
      refine MvPolynomial.funext_set s hs fun y hy => ?_
      obtain ⟨b, hb, hby⟩ := hsV y hy
      have hy' : y = fun i => (b i : F) := funext fun i => (hby i).symm
      rw [hy', map_zero, ← hQ' b]
      simp only [Set.mem_ofPred_eq] at hb
      rw [hb, mul_zero]
    intro b
    have h := hQ' b
    rw [hQ0, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Units.ne_zero _))
  have h2 : f (wallRetract α ν b) x = 0 := by
    obtain ⟨q, hq⟩ := space_exists_polynomial hfr b
    have hq' : ∀ y, f (wallRetract α ν b) y = MvPolynomial.eval y q := hq
    obtain ⟨s, hs, hsU⟩ := exists_box_of_isOpen hU hne
    have hq0 : q = 0 := MvPolynomial.funext_set s hs fun y hy => by
      rw [map_zero, ← hq' y]
      exact h1 y (hsU hy) b
    rw [hq' x, hq0, map_zero]
  rw [← hfg b x, h2, sub_zero]

section Norm

/-- An inequality between continuous functions on a dense set near a point
holds on a neighborhood of the point. -/
private theorem eventually_le_of_dense {X : Type*} [TopologicalSpace X] {T : Set X} (hT : Dense T)
    {x : X} {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ᶠ b in 𝓝[T] x, φ b ≤ ψ b) : ∀ᶠ b in 𝓝 x, φ b ≤ ψ b := by
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h
  obtain ⟨V, hV, hVo, hxV⟩ := h
  rw [eventually_nhds_iff]
  refine ⟨V, fun y hy => ?_, hVo, hxV⟩
  have hcl : closure (V ∩ T) ⊆ {b | φ b ≤ ψ b} :=
    (isClosed_le hφ hψ).closure_subset_iff.mpr fun b hb => hV b hb.1 hb.2
  exact hcl (hT.open_subset_closure_inter hVo hy)

/-- Over an ultrametric field the absolute value of a function continuous and
nonzero at a point is locally constant there. -/
private theorem eventually_norm_eq {F : Type t} [NontriviallyNormedField F] [IsUltrametricDist F]
    {X : Type*} [TopologicalSpace X] {u : X → F} {x : X} (hu : ContinuousAt u x)
    (hux : u x ≠ 0) : ∀ᶠ b in 𝓝 x, ‖u b‖ = ‖u x‖ := by
  have h : ∀ᶠ b in 𝓝 x, u b ∈ Metric.ball (u x) ‖u x‖ :=
    hu.tendsto.eventually (Metric.ball_mem_nhds (u x) (norm_pos_iff.mpr hux))
  filter_upwards [h] with b hb
  rw [mem_ball_iff_norm] at hb
  have h' := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hb.ne
  rwa [sub_add_cancel, max_eq_right hb.le] at h'

/-- Induction on the set `s` of walls still to be divided out: the norm `W` is
the norm of a vector of functions in `space F I ι D` near one in `T`. -/
theorem polynomialNorm_of_walls {F : Type t} [NontriviallyNormedField F] [IsUltrametricDist F]
    {I ι κ J : Type} [Fintype I] [Fintype ι] [Fintype κ] {D : ℕ} {α : J → I → ℤ}
    (hα : ∀ j, Primitive (α j)) {T : Set (Torus F I)} (hT : Dense T)
    {u : Torus F I → F} (hu : ContinuousAt u 1) (hu1 : u 1 ≠ 0)
    {W : Torus F I → (ι → F) → ℝ} {U : Set (ι → F)} (hU : IsOpen U) (hne : U.Nonempty)
    (hB : ∀ x ∈ U, ∃ B : ℝ, ∀ᶠ b in 𝓝[T] 1, W b x ≤ B) (s : Finset J) :
    (∀ b ∈ T, ∀ j ∈ s, wall (α j) b ≠ 0) →
    ∀ f : κ → Torus F I → (ι → F) → F, (∀ k, f k ∈ space F I ι D) →
      (∀ᶠ b in 𝓝[T] 1, ∀ x, ‖fun k => f k b x‖ = ‖u b * ∏ j ∈ s, wall (α j) b‖ * W b x) →
      ∃ g : κ → Torus F I → (ι → F) → F, (∀ k, g k ∈ space F I ι D) ∧
        ∀ᶠ b in 𝓝[T] 1, ∀ x, W b x = ‖fun k => g k b x‖ := by
  classical
  have hu' : ∀ᶠ b in 𝓝 (1 : Torus F I), ‖u b‖ = ‖u 1‖ := eventually_norm_eq hu hu1
  induction s using Finset.induction_on with
  | empty =>
    intro _ f hf hfW
    refine ⟨fun k => (u 1)⁻¹ • f k, fun k => Submodule.smul_mem _ _ (hf k), ?_⟩
    filter_upwards [hfW, nhdsWithin_le_nhds hu'] with b hb hub x
    have hv : (fun k => ((u 1)⁻¹ • f k) b x) = (u 1)⁻¹ • fun k => f k b x := by
      funext k
      simp
    rw [hv, norm_smul, hb x, Finset.prod_empty, mul_one, hub, norm_inv, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu1), one_mul]
  | insert j s hj ih =>
    intro hsT f hf hfW
    have hvan : ∀ k, ∀ x ∈ U, ∀ᶠ b in 𝓝 (1 : Torus F I), eval (α j) b = 1 → f k b x = 0 := by
      intro k x hx
      obtain ⟨B, hBx⟩ := hB x hx
      have hle : ∀ᶠ b in 𝓝[T] (1 : Torus F I),
          ‖f k b x‖ ≤ ‖u 1‖ * B * ‖∏ i ∈ insert j s, wall (α i) b‖ := by
        filter_upwards [hfW, hBx, nhdsWithin_le_nhds hu'] with b hb hBb hub
        calc ‖f k b x‖ ≤ ‖fun k => f k b x‖ := norm_le_pi_norm (fun k => f k b x) k
          _ = ‖u b * ∏ i ∈ insert j s, wall (α i) b‖ * W b x := hb x
          _ ≤ ‖u b * ∏ i ∈ insert j s, wall (α i) b‖ * B :=
            mul_le_mul_of_nonneg_left hBb (norm_nonneg _)
          _ = ‖u 1‖ * B * ‖∏ i ∈ insert j s, wall (α i) b‖ := by
            rw [norm_mul, hub]
            ring
      have hle' := eventually_le_of_dense (φ := fun b => ‖f k b x‖)
        (ψ := fun b => ‖u 1‖ * B * ‖∏ i ∈ insert j s, wall (α i) b‖) hT
        (space_continuous (hf k) x).norm
        (continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_wall (α i)).norm)
        hle
      filter_upwards [hle'] with b hb hαb
      have hw : wall (α j) b = 0 := by simp [wall, hαb]
      rw [Finset.prod_insert hj, hw, zero_mul, norm_zero, mul_zero] at hb
      exact norm_le_zero_iff.mp hb
    choose g hg hfg using fun k =>
      wallDivision F I ι D (α j) (hα j) U hU hne (f k) (hf k) (hvan k)
    refine ih (fun b hb i hi => hsT b hb i (Finset.mem_insert_of_mem hi)) g hg ?_
    filter_upwards [hfW, eventually_mem_nhdsWithin] with b hb hbT x
    have hv : (fun k => f k b x) = wall (α j) b • fun k => g k b x := by
      funext k
      simp [hfg k b x]
    have hw : ‖wall (α j) b‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (hsT b hbT j (Finset.mem_insert_self j s))
    have h : ‖wall (α j) b‖ * ‖fun k => g k b x‖ =
        ‖wall (α j) b‖ * (‖u b * ∏ i ∈ s, wall (α i) b‖ * W b x) := by
      rw [← norm_smul, ← hv, hb x, Finset.prod_insert hj, norm_mul, norm_mul, norm_mul]
      ring
    exact mul_left_cancel₀ hw h

/-- A norm with primitive wall denominators that is bounded near one is
polynomial in norm, with a nonzero central value at `x₀`. -/
theorem polynomialNorm : NormStatement.{t} := by
  intro F _ _ I ι κ J _ _ _ _ D α hα T hT hTw u hu hu1 f hf W hfW U hU hB x₀ hx₀ hc
  obtain ⟨c, hc, hcW⟩ := hc
  have hTw' : ∀ b ∈ T, ∀ j ∈ (Finset.univ : Finset J), wall (α j) b ≠ 0 := by
    intro b hb j _
    have h := hTw b hb
    unfold walls at h
    exact Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
  obtain ⟨g, hg, hgW⟩ :=
    polynomialNorm_of_walls hα hT hu hu1 hU ⟨x₀, hx₀⟩ hB Finset.univ hTw' f hf hfW
  refine ⟨g, hg, hgW, ?_⟩
  have hcont : Continuous fun b => ‖fun k => g k b x₀‖ :=
    (continuous_pi fun k => space_continuous (hg k) x₀).norm
  have : NeBot (𝓝[T] (1 : Torus F I)) := mem_closure_iff_nhdsWithin_neBot.mp (hT 1)
  have hlim : Tendsto (fun b => ‖fun k => g k b x₀‖) (𝓝[T] 1) (𝓝 ‖fun k => g k 1 x₀‖) :=
    (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hle : c ≤ ‖fun k => g k 1 x₀‖ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hcW, hgW] with b h₁ h₂
    rw [← h₂ x₀]
    exact h₁
  by_contra h
  have h0 : (fun k => g k 1 x₀) = 0 := funext fun k => by
    by_contra hk
    exact h ⟨k, hk⟩
  rw [h0, norm_zero] at hle
  linarith

end Norm

theorem torusCancellation : TorusCancellationStatement.{t} :=
  ⟨laurentRepresentation, wallDivision, polynomialNorm⟩

end Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
