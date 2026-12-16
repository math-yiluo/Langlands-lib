import Langlands.Covering.KazhdanPatterson.KPAffineRotation
import Langlands.Covering.KazhdanPatterson.KPAffineCoverTest
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.KPCharacterLift

/-! # Divisibility of affine character multiplicities on a KP cover -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear LevelZero ValuativeRel MeasureTheory HarmonicAnalysis
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection sectionMap inl)
open scoped commutatorElement
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] {m n : ℕ} {ϖ : Fˣ}
  {A : Type*} [CommGroup A]

namespace kpAffineRotation

/-- The determinant of the rotation has order `n` modulo `n`-th powers. -/
private theorem dvd_of_pow (hϖ : IsUniformizingElement (valuation F) ϖ) {k : ℕ} {v : Fˣ}
    (hv : v ^ n = determinant (kpAffineRotation m ϖ) ^ k) : n ∣ k := by
  obtain ⟨b, hb⟩ := hϖ.2 (v : F) v.ne_zero
  have he := congrArg (fun u : Fˣ => valuation F (u : F)) hv
  simp only [det, Units.val_pow_eq_pow_val, map_pow, hb, Units.val_mul, map_mul,
    Units.val_neg, Units.val_one, Valuation.map_neg, map_one, one_pow, one_mul] at he
  have hz := zpow_right_strictAnti₀ (Iwasawa.valuation_pos (valuation F) ϖ) hϖ.1
  apply Int.natCast_dvd_natCast.mp
  refine ⟨b, (hz.injective ?_)⟩
  rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast, he]

private theorem exists_commutator_value [Finite A] (hϖ : IsUniformizingElement (valuation F) ϖ)
    (m : ℕ) (H : Fˣ →* Fˣ →* A) (c : ℤ) (hA : ∀ x : A, x ^ n = 1)
    (hrad : ∀ x, (∀ y, H x y = 1) ↔ ∃ v, v ^ n = x) (ε : FaithfulCoefficientCharacter A) :
    ∃ t : Fˣ, IsPrimitiveRoot
      (ε.val (H (determinant (kpAffineRotation m ϖ)) t ^ (((m+1 : ℕ) : ℤ) * (2*c+1) - 1)) : ℂ)
      (n / kpCenterDegree (m+1) n c) := by
  let δ := determinant (kpAffineRotation m ϖ)
  have : IsCyclic A := isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp ε.val)
    (Units.val_injective.comp ε.property)
  obtain ⟨⟨x,t,(ht : H δ t = x)⟩, hg⟩ := IsCyclic.exists_generator (α := (H δ).range)
  have hx : orderOf x = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (hA x)) ?_
    have hh (y : Fˣ) : H (δ ^ orderOf x) y = 1 := by
      obtain ⟨i, hi⟩ := hg ⟨H δ y, y, rfl⟩
      have hi' : x ^ i = H δ y := congrArg Subtype.val hi
      rw [map_pow, MonoidHom.pow_apply, ← hi', zpow_pow_orderOf]
    obtain ⟨v, hv⟩ := (hrad _).mp hh
    exact dvd_of_pow hϖ hv
  refine ⟨t, ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf, orderOf_injective ε.val ε.property,
    ht, orderOf_zpow, hx, kpCenterDegree, Int.gcd, Int.natAbs_natCast]
  rw [show (((m+1 : ℕ) : ℤ) * (2*c+1) - 1) = ((m+1 : ℕ) : ℤ) - 1 + 2 * (m+1 : ℕ) * c by ring]

end kpAffineRotation

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear (m+1) F) A}
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  {S : Subgroup σ.Extension} {ho : IsOpen (S : Set σ.Extension)}
  {hc : IsCompact (S : Set σ.Extension)} {hp : Continuous (projection σ)}

namespace kpAffinePullback

/-- Pullback to a subgroup above the radical preserves the character test conditions. -/
theorem isCharacterTest (hs : S.map (projection σ) = iwahoriRadical m)
    (hϖ : IsUniformizingElement (valuation F) ϖ)
    (ψ : AddChar (Residue F) ℂ) (r : Fin (m+1) → Residue F) :
    IsKPCharacterTest S (kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r)) := by
  have hf := isKPCharacterTest_affineGenericTest hϖ ψ r
  refine ⟨?_, fun _ hx => of_notMem hx _, ?_⟩
  · rw [of_mem S.one_mem, map_one, hf.1]
  intro g hg x
  by_cases hx : x ∈ S
  · rw [of_mem (S.mul_mem hg hx), of_mem hg, of_mem hx, map_mul,
      hf.2.2 _ (hs ▸ Subgroup.mem_map_of_mem _ hg)]
  · rw [of_notMem (show g * x ∉ S from fun h => hx ((S.mul_mem_cancel_left hg).mp h)),
      of_notMem hx, mul_zero]

omit [IsNonarchimedeanLocalField F] in
private theorem preserves (hs : S.map (projection σ) = iwahoriRadical m)
    (hs' : ∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y)
    (f : SchwartzBruhat (GeneralLinear (m+1) F)) (a : σ.Extension)
    (ha : ∀ g ∈ iwahoriRadical m, (projection σ a)⁻¹ * g * projection σ a ∈ iwahoriRadical m ∧
      f ((projection σ a)⁻¹ * g * projection σ a) = f g) :
    ∀ g ∈ S, a⁻¹ * g * a ∈ S ∧ kpAffinePullback S ho hc hp f (a⁻¹ * g * a) =
      kpAffinePullback S ho hc hp f g := by
  intro g hg
  have hg' : a⁻¹ * g * a ∈ S := by
    obtain ⟨x, hx, h⟩ := (hs' g).mp hg
    apply (hs' _).mpr
    refine ⟨a⁻¹ * x * a, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv]
      exact (ha _ hx).1
    · simpa only [inv_inv, h] using (conj_pow (a := a⁻¹) (b := x) (i := n))
  refine ⟨hg', ?_⟩
  rw [of_mem hg', of_mem hg, map_mul, map_mul, map_inv]
  exact (ha _ (hs ▸ Subgroup.mem_map_of_mem _ hg)).2

end kpAffinePullback

/-- For a genuine admissible representation, the trace on the constant-weight
pullback is the volume times a nonnegative integral multiple of `n/d`. -/
def KPAffineCoverTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} {A : Type*} [CommGroup A] [Finite A]
    (σ : CentralTwoCocycle (GeneralLinear (m+1) F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ),
    (n : F) ≠ 0 → (∀ x : A, x ^ n = 1) →
    (∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    (∀ a b, H b a = (H a b)⁻¹) → (∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a) →
    ∀ [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
      [MeasurableSpace σ.Extension] [BorelSpace σ.Extension] [T2Space σ.Extension]
      [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (S : Subgroup σ.Extension)
      (ho : IsOpen (S : Set σ.Extension)) (hc : IsCompact (S : Set σ.Extension))
      (hp : Continuous (projection σ)), S.map (projection σ) = iwahoriRadical m →
      (∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y) →
      ∀ {ϖ : Fˣ}, IsUniformizingElement (valuation F) ϖ →
      ∀ (ψ : AddChar (Residue F) ℂ) (t : Residue F) (ε : FaithfulCoefficientCharacter A)
        {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
        (ha : IsAdmissible ρ), (∀ a v, ρ (inl σ a) v = (ε.val a : ℂ) • v) →
      let φ := kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ (fun _ => t))
      ∃ k : ℕ, Character.distribution μ ρ ha φ =
        (μ.real (S : Set σ.Extension) : ℂ) * ((n / kpCenterDegree (m+1) n c : ℕ) : ℂ) * k

theorem kpAffineCoverTrace : KPAffineCoverTraceStatement := by
  intro F _ _ _ _ m n A _ _ σ H c hn hA hσ hsk hrad _ _ _ _ _ _ _ μ _ S ho hc hp hs hs'
    ϖ hϖ ψ t ε V _ _ ρ ha hρ φ
  obtain ⟨u, hu⟩ := kpAffineRotation.exists_commutator_value hϖ m H c hA hrad ε
  let a := sectionMap σ (scalar u)
  let b := (sectionMap σ (kpAffineRotation m ϖ))⁻¹
  let z := H (determinant (kpAffineRotation m ϖ)) u ^ (((m+1 : ℕ) : ℤ) * (2*c+1) - 1)
  have hab : ⁅a,b⁆ = inl σ z := by
    rw [commutator_scalar_lift H c σ hσ hsk n hn hA u a b rfl]
    change inl σ (H u (determinant (projection σ b)) ^ _) = _
    rw [show projection σ b = (kpAffineRotation m ϖ)⁻¹ from map_inv _ _, map_inv, map_inv,
      hsk, inv_inv]
  have hmul (v : V) : ρ a (ρ b v) = (ε.val z : ℂ) • ρ b (ρ a v) := by
    have he : a * b = inl σ z * (b * a) := by rw [← hab, commutatorElement_def]; group
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hρ,
      map_mul, Module.End.mul_apply]
  have hf : IsKPCharacterTest S φ := kpAffinePullback.isCharacterTest hs hϖ ψ _
  obtain ⟨_, he, hd⟩ := kpCompactCharacterTrace μ S ho hc φ hf ρ ha
  have hd' : n / kpCenterDegree (m+1) n c ∣ Module.finrank ℂ (kpTestEigenspace ρ S φ) := by
    refine hd a b ?_ ?_ _ _ hu hmul
    · apply kpAffinePullback.preserves hs hs'
      intro g hg
      have h : g * projection σ a = projection σ a * g :=
        Subgroup.mem_center_iff.mp (scalarToCenter u).property g
      rw [mul_assoc, h, inv_mul_cancel_left]
      exact ⟨hg, rfl⟩
    · apply kpAffinePullback.preserves hs hs'
      intro g hg
      rw [show projection σ b = (kpAffineRotation m ϖ)⁻¹ from map_inv _ _, inv_inv]
      have h := (kpAffineRotation_properties m hϖ).2 g hg
      exact ⟨h.1, h.2 ψ t⟩
  obtain ⟨k, hk⟩ := hd'
  exact ⟨k, by rw [he, hk, Nat.cast_mul, mul_assoc]⟩

end Langlands.KazhdanPatterson
