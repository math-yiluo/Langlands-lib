import Langlands.BaseChange.CyclicIwahoriSimpleCosets
import Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinates
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof

/-!
# A simple Iwahori Hecke operator on principal-series coordinates

The action of the normalized adjacent-transposition double-coset indicator
on the standard Iwahori-fixed principal series is computed using the residue
field coset representatives and rank-one Bruhat factorization.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.BushnellKutzko.SplitTypeJacquet Langlands.Hecke
open scoped Classical

namespace Langlands.BaseChange.CyclicIwahoriSimpleAction

open CyclicIwahoriSimpleCosets CyclicPrincipalSeriesIwahoriCoordinates

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GeneralLinear (m + 1) F
local notation "B₀" => upperTriangularSubgroup (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "P" => GeneralLinear.permutation (m + 1) F
local notation "ιShape" => BlockShape.singletons (m + 1)
local notation "I" => rotationParahoric hπ ιShape
local notation "hI" => isCompact_rotationParahoric hπ ιShape

local notation "σ[" χ "]" => characterRepresentation (R := ℂ) χ
local notation "ρ[" χ "]" => smoothInduced B₀ (characterRepresentation (R := ℂ) χ)
local notation "V[" χ "]" => fixedVectors (ρ[χ]) (OpenSubgroup.toSubgroup I)

omit [IsNonarchimedeanLocalField F] in
private theorem eval_integral_borel (χ : B₀ →* ℂˣ)
    (hχ : ∀ b : B₀, b.val ∈ Kint F m → χ b = 1)
    (f : SmoothFunctions B₀ (σ[χ]))
    {b : G} (hb : b ∈ B₀) (hbK : b ∈ Kint F m) (g : G) :
    eval B₀ (σ[χ]) f (b * g) = eval B₀ (σ[χ]) f g := by
  let b₀ : B₀ := ⟨b, hb⟩
  rw [show eval B₀ (σ[χ]) f (b * g) = (σ[χ]) b₀ (eval B₀ (σ[χ]) f g)
    from eval_covariant B₀ (σ[χ]) f b₀ g]
  change ((χ b₀ : ℂˣ) : ℂ) • eval B₀ (σ[χ]) f g = _
  rw [hχ b₀ hbK, Units.val_one, one_smul]

private theorem integral_upperTransvection_mem_iwahori {i j : Fin (m + 1)}
    (hij : i < j) (c : 𝒪[F]) : (integralTransvection hij.ne c).val ∈ I := by
  let g := integralTransvection hij.ne c
  apply (red_mem_parabolic_iff (B := ιShape) g).mp
  apply (BlockShape.singletons_mem_parabolic_iff _ _).mpr
  rw [red_integralTransvection]
  exact UpperTriangularMaximalSolvable.transvection_mem_upper hij _

private theorem eval_simpleCosetRep {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (χ : B₀ →* ℂˣ) (hχ : ∀ b : B₀, b.val ∈ Kint F m → χ b = 1)
    (f : V[χ]) (w : W) (a : 𝓀[F]) :
    eval B₀ (σ[χ]) f.val (P w⁻¹ * (simpleCosetRep hπ (by omega : i < j) a : G) *
      P (Equiv.swap i j)) =
      if (w⁻¹ : W) i < (w⁻¹ : W) j ∨ a = 0 then evaluate hπ χ f (Equiv.swap i j * w)
      else evaluate hπ χ f w := by
  have hlt : i < j := by omega
  let s := Equiv.swap i j
  let v : W := (s * w)⁻¹
  let u : I := simpleCosetRep hπ hlt a
  let c : 𝒪[F] := IntegralReduction.residueSection _ a
  have hs : (P s)⁻¹ = P s := by simp [s]
  have hpv : P v = P w⁻¹ * P s := by
    change P ((s * w)⁻¹) = _
    rw [mul_inv_rev, map_mul, show s⁻¹ = s from Equiv.swap_inv _ _]
  change eval B₀ (σ[χ]) f.val (P w⁻¹ * u.val * P s) = _
  by_cases hw : (w⁻¹ : W) i < (w⁻¹ : W) j
  · rw [ite_eq_left (Or.inl hw)]
    let b := P w⁻¹ * u.val * (P w⁻¹)⁻¹
    have hb : b ∈ B₀ := by
      change P w⁻¹ * transvectionUnit i j hlt.ne (c : F) * (P w⁻¹)⁻¹ ∈ B₀
      rw [UpperTriangularMaximalSolvable.permutation_conjugate_transvection]
      exact UpperTriangularMaximalSolvable.transvection_mem_upper hw _
    have hwK : P w⁻¹ ∈ Kint F m := AffineGeneric.permutation_mem_integralSubgroup w⁻¹
    have hbK : b ∈ Kint F m :=
      mul_mem (mul_mem hwK (toIntegral hπ u).property) (inv_mem hwK)
    have he : P w⁻¹ * u.val * P s = b * P v := by rw [hpv]; dsimp [b]; group
    rw [he, eval_integral_borel χ hχ f.val hb hbK]
    rfl
  by_cases ha : a = 0
  · subst a
    rw [ite_eq_left (Or.inr rfl)]
    have hu : u.val = 1 := by
      apply Units.ext
      change Matrix.transvection i j ((IntegralReduction.residueSection _ (0 : 𝓀[F]) : 𝒪[F]) : F) =
        1
      rw [IntegralReduction.residueSection_zero, Subring.coe_zero, Matrix.transvection_zero]
    rw [hu, mul_one, ← hpv]
    rfl
  rw [ite_eq_right (fun h => h.elim hw ha)]
  have hwi : (w⁻¹ : W) j < (w⁻¹ : W) i :=
    lt_of_le_of_ne (le_of_not_gt hw) ((w⁻¹ : W).injective.ne hlt.ne.symm)
  have hvi : v i < v j := by simpa [v, s, mul_inv_rev, Equiv.Perm.mul_apply] using hwi
  have hres : IsLocalRing.residue _ c ≠ 0 := by simpa [c] using ha
  have hcU := (IsLocalRing.residue_ne_zero_iff_isUnit c).mp hres
  have hc : (c : F) ≠ 0 := fun h => hcU.ne_zero (Subtype.ext h)
  obtain ⟨t, ht⟩ := hcU
  let tF : Fˣ := Units.map (𝒪[F]).subtype.toMonoidHom t
  have htF : (tF : F) = (c : F) := congrArg Subtype.val ht
  have hcinv : ((↑(t⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = (c : F)⁻¹ := by
    change (↑(tF⁻¹ : Fˣ) : F) = _
    rw [Units.val_inv_eq_inv_val, htF]
  let k := transvectionUnit i j hlt.ne (c : F)⁻¹
  let l := transvectionUnit j i hlt.ne.symm (c : F)⁻¹
  let d : Fin (m + 1) → Fˣ := fun r => if r = i then -(Units.mk0 (c : F) hc)⁻¹
    else if r = j then Units.mk0 (c : F) hc else 1
  have hk : k ∈ I := by
    have h := integral_upperTransvection_mem_iwahori hπ hlt (↑t⁻¹ : 𝒪[F])
    change transvectionUnit i j hlt.ne ((↑(t⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) ∈ I at h
    rwa [hcinv] at h
  have hfct : (P s)⁻¹ * u.val = k * Iwasawa.diagonalUnits d * l := by
    exact PositiveSpherical.permutation_inv_mul_transvectionUnit hij.symm hc
  have hconj : P s * l * (P s)⁻¹ = k := by
    dsimp only [l, k]
    rw [UpperTriangularMaximalSolvable.permutation_conjugate_transvection]
    simp [s]
  have hlk : l * P s = P s * k := by
    calc
      _ = (P s)⁻¹ * (P s * l * (P s)⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel_left, hs]
      _ = _ := by rw [hconj, hs]
  let b := (P v * k * (P v)⁻¹) * (P v * Iwasawa.diagonalUnits d * (P v)⁻¹)
  have hb : b ∈ B₀ := by
    refine mul_mem ?_ ?_
    · dsimp only [k]
      rw [UpperTriangularMaximalSolvable.permutation_conjugate_transvection]
      exact UpperTriangularMaximalSolvable.transvection_mem_upper hvi _
    · rw [permutation_mul_diagonalUnits, mul_assoc, mul_inv_cancel, mul_one]
      exact diagonalUnits_mem_upperTriangular _ _
  have he : P w⁻¹ * u.val * P s = b * P w⁻¹ * k := by
    have hvp : (P v)⁻¹ * P w⁻¹ = P s := by
      rw [hpv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hs]
    calc
      _ = P v * ((P s)⁻¹ * u.val) * P s := by rw [hpv]; group
      _ = (P v * k * Iwasawa.diagonalUnits d) * (P s * k) := by
        rw [hfct, ← hlk]
        simp only [mul_assoc]
      _ = (P v * k * Iwasawa.diagonalUnits d) * ((P v)⁻¹ * P w⁻¹) * k := by
        rw [hvp]
        simp only [mul_assoc]
      _ = _ := by dsimp only [b]; group
  have hbK : b ∈ Kint F m := by
    have hb' : b = (P w⁻¹ * u.val * P s) * k⁻¹ * (P w⁻¹)⁻¹ := by rw [he]; group
    have hwK : P w⁻¹ ∈ Kint F m := AffineGeneric.permutation_mem_integralSubgroup w⁻¹
    have hsK : P s ∈ Kint F m := AffineGeneric.permutation_mem_integralSubgroup s
    have hkK : k ∈ Kint F m := (toIntegral hπ ⟨k, hk⟩).property
    rw [hb']
    exact mul_mem (mul_mem (mul_mem (mul_mem hwK (toIntegral hπ u).property) hsK) (inv_mem hkK))
      (inv_mem hwK)
  rw [he, eval_mul_of_mem_fixedVectors B₀ (σ[χ]) (I).toSubgroup f.property ⟨k, hk⟩,
    eval_integral_borel χ hχ f.val hb hbK]
  rfl

variable [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]

local instance : Fintype 𝓀[F] := Fintype.ofFinite _

private theorem doubleCosetOperator_eq_sum {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (χ : B₀ →* ℂˣ) (f : V[χ]) :
    (doubleCosetOperator I hI μ (ρ[χ]) (smoothInduced_smooth B₀ (σ[χ]))
      (P (Equiv.swap i j)) f).val =
      ∑ a : 𝓀[F], (ρ[χ]) ((simpleCosetRep hπ (by omega : i < j) a : G) *
        P (Equiv.swap i j)) f.val := by
  have hlt : i < j := by omega
  let t := P (Equiv.swap i j)
  let S := conjIntersectionSubgroup I t
  let e : 𝓀[F] ≃ I ⧸ S := simpleCosetEquiv hπ hij
  let : Fintype (I ⧸ S) := Fintype.ofEquiv 𝓀[F] e
  let hρ := smoothInduced_smooth B₀ (σ[χ])
  let c : ℂ := μ.real (I : Set G)
  have hc : c ≠ 0 := HeckeAlgebra.compactOpen_complex_mass_ne_zero μ I hI
  change integratedAction μ (ρ[χ]) hρ
    (c⁻¹ • TestFunction.doubleCosetIndicator I hI t) f.val = _
  rw [map_smul, LinearMap.smul_apply,
    integratedAction_doubleCosetIndicator_of_mem_fixedVectors μ (ρ[χ]) hρ I hI t f.property]
  change c⁻¹ • (c • ∑ q : I ⧸ S, (ρ[χ]) ((q.out : I).val * t) f.val) = _
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  symm
  refine Fintype.sum_equiv e _ _ fun a => ?_
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul S (simpleCosetRep hπ hlt a)
  change (ρ[χ]) ((simpleCosetRep hπ hlt a : G) * t) f.val =
    (ρ[χ]) (((QuotientGroup.mk (simpleCosetRep hπ hlt a) : I ⧸ S).out : I).val * t) f.val
  rw [hh]
  let k : I := ⟨t⁻¹ * ((h.val : I) : G) * t, h.property⟩
  have hk : (↑(simpleCosetRep hπ hlt a * h.val) : G) * t =
      ((simpleCosetRep hπ hlt a : G) * t) * k.val := by
    change (simpleCosetRep hπ hlt a : G) * (h.val : G) * t =
      ((simpleCosetRep hπ hlt a : G) * t) * (t⁻¹ * (h.val : G) * t)
    group
  have hkfix : (ρ[χ]) k.val f.val = f.val := f.property ⟨k.val, k.property⟩
  simp only [hk, map_mul, Module.End.mul_apply, hkfix]

/-- In inverse permutation coordinates, the adjacent-transposition indicator sends
`x` to `q*x(s*w)` in ascent and to `x(s*w)+(q-1)*x(w)` in descent. Here the indicator is
normalized by the Iwahori mass and `q` is the residue cardinality. -/
theorem evaluate_simpleDoubleCoset {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (χ : B₀ →* ℂˣ) (hχ : ∀ b : B₀, b.val ∈ Kint F m → χ b = 1) (f : V[χ]) (w : W) :
    let s := Equiv.swap i j
    let q : ℂ := Nat.card 𝓀[F]
    let x := evaluate hπ χ f
    evaluate hπ χ (doubleCosetOperator I hI μ (ρ[χ]) (smoothInduced_smooth B₀ (σ[χ]))
      (P s) f) w =
      if (w⁻¹ : W) i < (w⁻¹ : W) j then q * x (s * w) else x (s * w) + (q - 1) * x w := by
  let s := Equiv.swap i j
  let q := Nat.card 𝓀[F]
  let x := evaluate hπ χ f
  have hcard : Fintype.card 𝓀[F] = q := Nat.card_eq_fintype_card.symm
  have hlt : i < j := by omega
  change eval B₀ (σ[χ]) (doubleCosetOperator I hI μ (ρ[χ]) _
    (P s) f).val (P w⁻¹) = _
  rw [doubleCosetOperator_eq_sum hπ μ hij, FiniteProductTensorBijective.eval_sum]
  have hvalue (a : 𝓀[F]) :
      eval B₀ (σ[χ]) ((ρ[χ]) ((simpleCosetRep hπ hlt a : G) * P s) f.val) (P w⁻¹) =
        if (w⁻¹ : W) i < (w⁻¹ : W) j ∨ a = 0 then x (s * w) else x w := by
    change eval B₀ (σ[χ]) f.val (P w⁻¹ * ((simpleCosetRep hπ hlt a : G) * P s)) = _
    rw [← mul_assoc]
    exact eval_simpleCosetRep hπ hij χ hχ f w a
  trans ∑ a : 𝓀[F], (if (w⁻¹ : W) i < (w⁻¹ : W) j ∨ a = 0 then x (s * w) else x w)
  · exact Finset.sum_congr rfl fun a _ => hvalue a
  change _ = if (w⁻¹ : W) i < (w⁻¹ : W) j then (q : ℂ) * x (s * w)
    else x (s * w) + ((q : ℂ) - 1) * x w
  by_cases hw : (w⁻¹ : W) i < (w⁻¹ : W) j
  · simp only [hw, true_or, ite_true, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  · simp only [hw, false_or, ite_false]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : 𝓀[F]))]
    have hsum :
        ∑ a ∈ Finset.univ.erase (0 : 𝓀[F]), (if a = 0 then x (s * w) else x w) =
          ((q : ℂ) - 1) * x w := by
      calc
        _ = ∑ _ ∈ Finset.univ.erase (0 : 𝓀[F]), x w := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul,
            Finset.cast_card_erase_of_mem (Finset.mem_univ (0 : 𝓀[F]))]
          simp only [Finset.card_univ, hcard]
    rw [hsum, ite_eq_left rfl, add_comm]

end Langlands.BaseChange.CyclicIwahoriSimpleAction

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIwahoriCoordinates

universe u

/-- The finite simple Hecke generator in inverse Weyl evaluation coordinates. -/
def CyclicIwahoriSimpleActionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {i j : Fin (m + 1)} (_ : j.val = i.val + 1),
    let G := GeneralLinear (m + 1) F
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      (χ : upperTriangularSubgroup (m + 1) F →* ℂˣ),
    (∀ b : upperTriangularSubgroup (m + 1) F, b.val ∈ Kint F m → χ b = 1) →
    let I := rotationParahoric hπ (BlockShape.singletons (m + 1))
    let hI := isCompact_rotationParahoric hπ (BlockShape.singletons (m + 1))
    let B := upperTriangularSubgroup (m + 1) F
    let ρ := smoothInduced B (characterRepresentation χ)
    let hρ := smoothInduced_smooth B (characterRepresentation χ)
    ∀ (f : fixedVectors ρ I.toSubgroup) (w : Equiv.Perm (Fin (m + 1))),
    let s := Equiv.swap i j
    let q : ℂ := Nat.card 𝓀[F]
    let x := evaluate hπ χ f
    evaluate hπ χ (doubleCosetOperator I hI μ ρ hρ
      (GeneralLinear.permutation (m + 1) F s) f) w =
      if w⁻¹ i < w⁻¹ j then q * x (s * w) else x (s * w) + (q - 1) * x w

theorem cyclicIwahoriSimpleAction : CyclicIwahoriSimpleActionStatement := by
  intro F _ _ _ _ m π hπ i j hij G _ _ μ _ χ hχ I hI B ρ hρ f w
  exact CyclicIwahoriSimpleAction.evaluate_simpleDoubleCoset hπ μ hij χ hχ f w

end Langlands.BaseChange
