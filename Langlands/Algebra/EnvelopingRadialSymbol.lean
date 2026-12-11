import Langlands.Algebra.EnvelopingRadialReduction
import Langlands.Algebra.LieEnvelopingSymbol

/-! The leading split symbol in filtered radial reduction. -/

open Langlands.Algebra.LieEnvelopingSymbol

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.UniversalEnveloping

universe u v w x y

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]
  {I : Type w} [Fintype I] [DecidableEq I] (b : Module.Basis I k L) {bs : List I}
  (hbs : bs.Nodup) (hall : ∀ i, i ∈ bs)
  {C : Type x} [CommRing C] [Algebra k C] (q : L →ₗ[k] C)

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "gen" => (UniversalEnvelopingAlgebra.ι k (L := L))

omit [Fintype I] [DecidableEq I] in
private theorem aeval_linearSymbol (X : L) :
    MvPolynomial.aeval (q ∘ b) (ξ b X) = q X := by
  have h : (MvPolynomial.aeval (q ∘ b)).toLinearMap.comp (ξ b) = q := by
    apply b.ext
    intro i
    simp
  exact LinearMap.congr_fun h X

/-- Substitution of split linear symbols into an enveloping degree symbol. -/
def radialPrincipalSymbol (d : ℕ) : U →ₗ[k] C :=
  (MvPolynomial.aeval (q ∘ b)).toLinearMap.comp (symbol b hbs hall d)

theorem radialPrincipalSymbol_word (l : List L) :
    radialPrincipalSymbol b hbs hall q l.length (word k L l) = (l.map q).prod := by
  change MvPolynomial.aeval (q ∘ b) (symbol b hbs hall l.length (word k L l)) = _
  rw [symbol_word_of_length_eq, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun X _ => aeval_linearSymbol b q X

@[simp] theorem radialPrincipalSymbol_ι (X : L) :
    radialPrincipalSymbol b hbs hall q 1 (gen X) = q X := by
  simpa [word] using radialPrincipalSymbol_word b hbs hall q [X]

theorem radialPrincipalSymbol_mul {d e : ℕ} {Y Z : U}
    (hY : Y ∈ degreeFiltration k L d) (hZ : Z ∈ degreeFiltration k L e) :
    radialPrincipalSymbol b hbs hall q (d + e) (Y * Z) =
      radialPrincipalSymbol b hbs hall q d Y * radialPrincipalSymbol b hbs hall q e Z := by
  simp only [radialPrincipalSymbol, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    symbol_mul b hbs hall hY hZ, map_mul]

theorem radialPrincipalSymbol_eq_zero_of_mem {d e : ℕ} (hde : d < e) {Y : U}
    (hY : Y ∈ degreeFiltration k L d) :
    radialPrincipalSymbol b hbs hall q e Y = 0 := by
  simp [radialPrincipalSymbol, symbol_eq_zero_of_mem b hbs hall hde hY]

variable {Ω : Type y}
  (θ : Ω → AlgEquiv k (UniversalEnvelopingAlgebra k L) (UniversalEnvelopingAlgebra k L))
  (B : Subalgebra k (Ω → k))
  (A K N : Set L)

local notation "F" => radialWordFiltration k L θ B A K
local notation "constant" => (LinearMap.const (R := k) (ι := Ω) (M₂ := U))
local notation "σ" => radialPrincipalSymbol b hbs hall q

/-- Subtracting the lifted split symbol of a filtered element lowers its radial split order.
The substitution kills root and compact letters and the lift recovers the split generators. -/
theorem constant_sub_lift_radialPrincipalSymbol_mem
    (hS : Submodule.span k (N ∪ A ∪ K) = ⊤)
    (hN : HasRadialGeneratorReduction k L θ B K N)
    (hkill : ∀ X ∈ N ∪ K, q X = 0) (lift : C →ₐ[k] (UniversalEnvelopingAlgebra k L))
    (hlift : ∀ X ∈ A, lift (q X) = gen X) {d : ℕ} {Y : U}
    (hY : Y ∈ degreeFiltration k L (d + 1)) :
    (fun _ : Ω => Y - lift (radialPrincipalSymbol b hbs hall q (d + 1) Y)) ∈
      radialWordFiltration k L θ B A K (d + 1) d := by
  let Δ : U →ₗ[k] Ω → U :=
    (constant).comp (LinearMap.id - lift.toLinearMap.comp (σ (d + 1)))
  change Y ∈ (F (d + 1) d).comap Δ
  have hbase := degreeFiltration_le_comap_radialWordFiltration k L θ B A K N hS hN d
  have hzero {Z : U} (hz : σ (d + 1) Z = 0) (h : constant Z ∈ F (d + 1) d) :
      Z ∈ (F (d + 1) d).comap Δ := by
    change constant (Z - lift (σ (d + 1) Z)) ∈ F (d + 1) d
    simpa only [hz, map_zero, sub_zero] using h
  have hlower : degreeFiltration k L d ≤ (F (d + 1) d).comap Δ := by
    intro Z hZ
    exact hzero (radialPrincipalSymbol_eq_zero_of_mem b hbs hall q (Nat.lt_succ_self d) hZ)
      (radialWordFiltration_mono k L θ B A K (Nat.le_succ d) le_rfl (hbase hZ))
  have hgen (X : L) : gen X ∈ degreeFiltration k L 1 := by
    rw [degreeFiltration_one]
    exact generator_mem_degreeOne k L X
  refine (degreeFiltration_succ_le_boundedWords_sup_products k L N A K hS d).trans
    (sup_le (sup_le (sup_le hlower ?_) ?_) ?_) hY
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, hle, rfl⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlower (degreeFiltration_mono k L (Nat.le_of_lt_succ hlt)
        (word_mem_degreeFiltration k L l))
    have hw : lift (σ (d + 1) (word k L l)) = word k L l := by
      rw [← heq, radialPrincipalSymbol_word, map_list_prod, word, List.map_map]
      congr 1
      exact List.map_congr_left fun X hX => hlift X (hl X hX)
    change constant (word k L l - lift (σ (d + 1) (word k L l))) ∈ F (d + 1) d
    rw [hw, sub_self, map_zero]
    exact Submodule.zero_mem _
  · rw [← Submodule.span_eq (degreeFiltration k L d), Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨X, hX, rfl⟩, Z, hZ, rfl⟩
    apply hzero _ (constant_root_mul_mem_radialWordFiltration k L θ B A K N hN hbase hX hZ)
    rw [Nat.add_comm d 1, radialPrincipalSymbol_mul b hbs hall q
      (hgen X) hZ, radialPrincipalSymbol_ι, hkill X (Or.inl hX), zero_mul]
  · rw [← Submodule.span_eq (degreeFiltration k L d), Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Z, hZ, _, ⟨X, hX, rfl⟩, rfl⟩
    apply hzero _ (mul_gen_mem_radialWordFiltration k L θ B A K hX (hbase hZ))
    change σ (d + 1) (Z * gen X) = 0
    rw [radialPrincipalSymbol_mul b hbs hall q hZ (hgen X),
      radialPrincipalSymbol_ι, hkill X (Or.inr hX), mul_zero]

end Langlands.Algebra.UniversalEnveloping
