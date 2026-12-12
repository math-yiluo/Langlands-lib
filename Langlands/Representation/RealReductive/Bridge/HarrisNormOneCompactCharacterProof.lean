import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCompactCharacterStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneIndexDenominatorProof
import Langlands.Representation.Archimedean.HermitianExtremalInvariantsProof
import Langlands.Shimura.PEL.HarrisCoefficientExtremalWeightsProof
import Langlands.Shimura.PEL.HarrisCoefficientLieIrreducible
import Langlands.Shimura.PEL.HarrisEllipticWeylDenominator
import Langlands.Shimura.PEL.HarrisWeylLeadingTermProof

/-! # Proof of the compact Weyl sum for the Harris coefficient -/

noncomputable section

open NumberField Module
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a b

private theorem transportIrreducible
    {L L' V V' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (p : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : L' →ₗ⁅ℂ⁆ Module.End ℂ V')
    (e : L ≃ₗ⁅ℂ⁆ L') (f : V ≃ₗ[ℂ] V')
    (hf : ∀ X v, f (p X v) = q (e X) (f v))
    (hq : IsIrreducibleLieRepresentation q) : IsIrreducibleLieRepresentation p := by
  let : Nontrivial V' := hq.1
  refine ⟨f.symm.injective.nontrivial, fun U hU => ?_⟩
  let U' := U.map f.toLinearMap
  have hU' (X : L') (v : V') (hv : v ∈ U') : q X v ∈ U' := by
    obtain ⟨v, hmem, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨p (e.symm X) v, hU _ _ hmem, ?_⟩
    change f (p (e.symm X) v) = q X (f v)
    rw [hf, e.apply_symm_apply]
  have hcomap : U'.comap f.toLinearMap = U :=
    Submodule.comap_map_eq_of_injective f.injective U
  rcases hq.2 U' hU' with h | h
  · exact Or.inl (by rw [← hcomap, h, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr f.injective])
  · exact Or.inr (by rw [← hcomap, h, Submodule.comap_top])

section HighestGradingSpace

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K L} (H : HermitianGrading P) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  {m : ℕ} (b : Basis (Fin m) ℂ V) (w : Fin m → ℤ) (a : ℤ)
  (hb : ∀ i, π H.element (b i) = -(w i : ℂ) • b i)

include hb

private theorem gradingCoordinate (v : V) (i : Fin m) :
    b.coord i (π H.element v) = -(w i : ℂ) * b.coord i v := by
  have h : (b.coord i).comp (π H.element) = -(w i : ℂ) • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j
      simp [hb]
    · simp [hb, Basis.coord_apply, hij]
  exact DFunLike.congr_fun h v

private theorem highestGradingSpace (hmin : ∀ i, a ≤ w i) (hatt : ∃ i, w i = a)
    (hirr : IsIrreducibleLieRepresentation (H.plusInvariantLie π)) :
    Module.End.eigenspace (π H.element) (-(a : ℂ)) = H.plusInvariants π := by
  let lam : ℂ := -(a : ℂ)
  let U := Module.End.eigenspace (π H.element) lam
  let Vpos := H.plusInvariants π
  have hU (v : V) : v ∈ U ↔ π H.element v = lam • v := Module.End.mem_eigenspace_iff
  have habove (v : V) (hv : π H.element v = (lam + 1) • v) : v = 0 := by
    apply b.ext_elem_iff.mpr
    intro i
    have hc := congrArg (b.coord i) hv
    rw [gradingCoordinate H π b w hb, map_smul, smul_eq_mul] at hc
    have hne : -(w i : ℂ) ≠ lam + 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [lam, Complex.neg_re, Complex.intCast_re, Complex.add_re, Complex.one_re] at hre
      have hle : (a : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hmin i
      linarith
    have hi : b.coord i v = 0 := (mul_eq_mul_right_iff.mp hc).resolve_left hne
    simpa [Basis.coord_apply] using hi
  have hle : U ≤ Vpos := by
    intro v hv
    apply (H.mem_plusInvariants_iff π).mpr
    intro X
    apply habove
    have h := DFunLike.congr_fun (π.map_lie H.element (X : L)) v
    rw [H.mem_plus_iff.mp X.property, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, (hU v).mp hv, map_smul] at h
    rw [add_smul, one_smul, add_comm]
    exact sub_eq_iff_eq_add.mp h.symm
  let U' := U.comap Vpos.subtype
  have hstable (X : P.kAlgebra) (v : Vpos) (hv : v ∈ U') :
      H.plusInvariantLie π X v ∈ U' := by
    change π (X : L) v.val ∈ U
    apply (hU _).mpr
    have h := DFunLike.congr_fun (π.map_lie H.element (X : L)) v.val
    rw [(H.mem_kAlgebra_iff (X : L)).mp X.property, map_zero, LinearMap.zero_apply,
      Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      (hU v.val).mp hv, map_smul] at h
    exact sub_eq_zero.mp h.symm
  have htop : U' = ⊤ := by
    rcases hirr.2 U' hstable with hbot | htop
    · obtain ⟨i, hi⟩ := hatt
      have hbi : b i ∈ U := (hU _).mpr (by rw [hb, hi])
      have hm : (⟨b i, hle hbi⟩ : Vpos) ∈ (⊥ : Submodule ℂ Vpos) :=
        hbot ▸ (show (⟨b i, hle hbi⟩ : Vpos) ∈ U' from hbi)
      have hzero : (⟨b i, hle hbi⟩ : Vpos) = 0 := by simpa using hm
      exact (b.ne_zero i (congrArg Subtype.val hzero)).elim
    · exact htop
  exact le_antisymm hle fun v hv =>
    show (⟨v, hv⟩ : Vpos) ∈ U' from htop ▸ Submodule.mem_top

private theorem trace_highestGradingSpace [FiniteDimensional ℂ V]
    (he : Module.End.eigenspace (π H.element) (-(a : ℂ)) = H.plusInvariants π)
    (T : Module.End ℂ V) (Tpos : Module.End ℂ (H.plusInvariants π))
    (hT : ∀ v, (Tpos v).val = T v.val)
    (q : Fin m → ℂ) (hq : ∀ i, T (b i) = q i • b i) :
    LinearMap.trace ℂ (H.plusInvariants π) Tpos =
      ∑ i, if w i = a then q i else 0 := by
  let Vpos := H.plusInvariants π
  have hmem (i : Fin m) (hi : w i = a) : b i ∈ Vpos := by
    change b i ∈ H.plusInvariants π
    rw [← he, Module.End.mem_eigenspace_iff, hb, hi]
  let t (i : Fin m) : Vpos := if hi : w i = a then ⟨b i, hmem i hi⟩ else 0
  let p : V →ₗ[ℂ] Vpos := b.constr ℂ t
  have hp (i : Fin m) : p (b i) = t i := b.constr_basis ℂ _ _
  have hproj (v : Vpos) : p v.val = v := by
    apply Subtype.ext
    conv_lhs => rw [← b.sum_repr v.val]
    conv_rhs => rw [← b.sum_repr v.val]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp]
    by_cases hi : w i = a
    · simp [t, hi]
    · have hv : v.val ∈ Module.End.eigenspace (π H.element) (-(a : ℂ)) := by
        rw [he]
        exact v.property
      have hl := Module.End.mem_eigenspace_iff.mp hv
      have hc := congrArg (b.coord i) hl
      rw [gradingCoordinate H π b w hb, map_smul, smul_eq_mul] at hc
      have hne : -(w i : ℂ) ≠ -(a : ℂ) := by
        exact fun h => hi (by exact_mod_cast neg_injective h)
      have hz := (mul_eq_mul_right_iff.mp hc).resolve_left hne
      have hz' : b.repr v.val i = 0 := hz
      simp [t, hi, hz']
  have hcomp : (p.comp T).comp Vpos.subtype = Tpos := by
    apply LinearMap.ext
    intro v
    change p (T v.val) = Tpos v
    rw [← hT, hproj]
  rw [← hcomp, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hq, map_smul, hp]
  by_cases hi : w i = a <;> simp [t, hi, Basis.repr_self, smul_eq_mul]

end HighestGradingSpace

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one
local notation "j₋" => (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n)

set_option maxHeartbeats 1300000 in
theorem harrisNormOneCompactCharacter : HarrisNormOneCompactCharacterStatement.{u,v,w,a,b} D C ρ := by
  classical
  let : Module.Finite ℚ A := D.finite_rat
  intro hirr e eL H hmat hgrad had V _ _ _ κ π f hν hK hL
  have hirrπ : IsIrreducibleLieRepresentation π := by
    let q := (D.coefficientLie ρ).comp (normOneLieInclusion D C)
    have hq : IsIrreducibleLieRepresentation q :=
      isIrreducibleLieRepresentation_harrisUnitaryCoefficient D C ρ hirr
    exact transportIrreducible π q eL f hL hq
  refine ⟨hirrπ, ?_⟩
  intro η hη d k hdi hdiag
  let place : I ≃ Fin (Nat.card I) := Finite.equivFin I
  obtain ⟨m, b, wts, a, hatt, hmin, hstrict, hgrade, hweight, htrace⟩ :=
    harrisCoefficientExtremalWeights D C ρ hn hirr place
  let bV := b.map f.symm
  let p (i : Fin m) := wts i C.distinguished j₋
  let lo := a C.distinguished j₋
  have hX : normOneLieInclusion D C (eL H.element) =
      D.harrisSplitDiagonalLie C place (fun q =>
        if q = some (place C.distinguished, j₋) then -1 else 0) := by
    apply (D.complexLieChartEquiv C).injective
    change (D.complexLieChartEquiv C) ((D.complexLieChartEquiv C).symm
      (HarrisLieAlgebra.mk 0 (eL H.element).matrices)) =
      (D.complexLieChartEquiv C) ((D.complexLieChartEquiv C).symm
        (HarrisLieAlgebra.mk _ _))
    rw [LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply, hmat, hgrad]
    congr 1
    funext τ
    congr 1
    funext i
    have hi : ¬ i.val < n - 1 ↔ i = j₋ := by
      constructor
      · intro h
        apply Fin.ext
        change i.val = n - 1
        have := i.isLt
        omega
      · rintro rfl
        exact lt_irrefl _
    have hit : i.val < n := i.isLt
    by_cases hτ : τ = C.distinguished
    · subst τ
      by_cases hj : i = j₋
      · simp [harrisNormOneGradingDiagonal, hj]
      · have hlt : i.val < n - 1 := not_not.mp (mt hi.mp hj)
        simp [harrisNormOneGradingDiagonal, hlt, hj]
    · have hp : place τ ≠ place C.distinguished := fun he => hτ (place.injective he)
      simp [harrisNormOneGradingDiagonal, hτ, hit, hp]
  have hgradeV (i : Fin m) : π H.element (bV i) = -(p i : ℂ) • bV i := by
    apply f.injective
    rw [hL, hX, map_smul]
    simpa [bV, p, Basis.map_apply] using hgrade i
  have hplus := (hermitianExtremalInvariantsStatement _ _ (S).harishChandraPair H V π hirrπ).2.1
  have he := highestGradingSpace H π bV p lo hgradeV hmin hatt hplus
  let y (i : Fin n) (τ : I) (j : Fin n) :=
    d τ (harrisWeylTransposition C.distinguished hn i τ j)
  have hy (i : Fin n) (τ : I) :
      pointMatrices D C (k i).val.val τ = Matrix.diagonal (fun j => (y i τ j : ℂ)) := by
    rw [hdiag]
    unfold harrisDiagonalOrder y harrisWeylTransposition
    split <;> simp_all
  let Δ (i : Fin n) := LinearMap.det ((1 : Module.End ℂ H.minus) - H.minusAd (k i))
  have hΔ (i : Fin n) : Δ i =
      ∏ j : {i : Fin n // i.val < n - 1},
        (1 - (y i C.distinguished j₋ : ℂ) / (y i C.distinguished j.val : ℂ)) := by
    rw [show Δ i = _ from harrisNormOneIndexDenominator D C e H hgrad had (k i) (y i) (hy i)]
    simp only [Units.val_inv_eq_inv_val, div_eq_mul_inv]
  have hΔne (i : Fin n) : Δ i ≠ 0 := by
    rw [hΔ]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hj : j₋ ≠ j.val := by
      intro h
      have h' := congrArg Fin.val h
      change n - 1 = j.val.val at h'
      have := j.property
      omega
    have hyne : (y i C.distinguished j₋ : ℂ) ≠ (y i C.distinguished j.val : ℂ) := by
      intro h
      exact hj ((harrisWeylTransposition C.distinguished hn i C.distinguished).injective
        (hdi C.distinguished (Units.ext h)))
    exact sub_ne_zero.mpr (fun h => hyne ((div_eq_one_iff_eq (y i C.distinguished j.val).ne_zero).mp h.symm))
  refine ⟨hΔne, ?_⟩
  let mon (x : I → Fin n → ℂ) (j : Fin m) := ∏ τ, ∏ i, x τ i ^ wts j τ i
  let altMon (x : I → Fin n → ℂ) := ∏ τ, ∏ i, x τ i ^ a τ i
  have hterm (i : Fin n) : LinearMap.trace ℂ (H.plusInvariants π) (η (k i)) / Δ i =
      harrisSignatureWeylAlternant C.distinguished hn altMon (fun τ j => (y i τ j : ℂ)) /
        harrisWeylDenominator (fun τ j => (y i τ j : ℂ)) := by
    let x (τ : I) (j : Fin n) : ℂ := y i τ j
    let P (z : ℂ) : ℂ := ∑ j, z ^ (p j - lo).toNat * mon x j
    have hP : Continuous P :=
      continuous_finsetSum _ fun j _ => (continuous_id.pow ((p j - lo).toNat)).mul continuous_const
    have hP0 : P 0 = LinearMap.trace ℂ (H.plusInvariants π) (η (k i)) := by
      rw [trace_highestGradingSpace H π bV p lo hgradeV he (κ (k i)) (η (k i)) (hη (k i))
        (mon x) (fun j => ?_)]
      · apply Finset.sum_congr rfl
        intro j _
        by_cases hj : p j = lo
        · simp [hj]
        · have hlt : lo < p j := lt_of_le_of_ne (hmin j) (Ne.symm hj)
          have hj' : 0 < (p j - lo).toNat := by omega
          simp [hj, zero_pow hj'.ne']
      · apply f.injective
        rw [hK, map_smul]
        simpa [bV, Basis.map_apply, mon, x] using
          hweight (k i).val.val (y i) (hν (k i)) (hy i) j
    have hlead := harrisWeylLeadingTerm C.distinguished hn x a P 1
      (fun τ j => (y i τ j).ne_zero) hstrict hP ?_
    · rw [hP0, one_mul, ← hΔ] at hlead
      have hden : harrisWeylDenominator x ≠ 0 :=
        harrisWeylDenominator_ne_zero (fun τ _ _ h =>
          (harrisWeylTransposition C.distinguished hn i τ).injective (hdi τ (Units.ext h)))
      exact (div_eq_div_iff (hΔne i) hden).mpr (by simpa [mul_comm] using hlead)
    · intro z hz
      let xz := harrisScaleLastDiagonal C.distinguished hn x z
      let yz (τ : I) (j : Fin n) : ℂˣ :=
        if τ = C.distinguished ∧ j = j₋ then Units.mk0 z hz * y i τ j else y i τ j
      have hyz : (fun τ j => (yz τ j : ℂ)) = xz := by
        funext τ j
        by_cases hj : τ = C.distinguished ∧ j = j₋ <;>
          simp [yz, xz, harrisScaleLastDiagonal, x, hj]
      obtain ⟨htr, hw⟩ := htrace yz
      change harrisSplitDiagonalCoefficientTrace D C ρ yz 1 =
        ∑ j, mon (fun τ l => (yz τ l : ℂ)) j at htr
      rw [hyz] at hw htr
      rw [one_mul, ← hw, htr]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hzpow := harrisScaledDiagonalMonomial C.distinguished hn x (wts j) (fun _ => 1) z
      change (∏ τ, ∏ l, xz τ l ^ wts j τ l) = z ^ p j * mon x j at hzpow
      change z ^ lo * (z ^ (p j - lo).toNat * mon x j) = ∏ τ, ∏ l, xz τ l ^ wts j τ l
      rw [hzpow, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz,
        Int.toNat_of_nonneg (sub_nonneg.mpr (hmin j))]
      rw [show lo + (p j - lo) = p j by omega]
  let dℂ (τ : I) (j : Fin n) : ℂ := d τ j
  calc
    _ = ∑ i, harrisSignatureWeylAlternant C.distinguished hn altMon
        (fun τ j => (y i τ j : ℂ)) / harrisWeylDenominator (fun τ j => (y i τ j : ℂ)) :=
      Finset.sum_congr rfl fun i _ => hterm i
    _ = harrisFullWeylAlternant altMon dℂ / harrisWeylDenominator dℂ :=
      harrisEllipticWeylQuotientSum C.distinguished hn (K := ℂ) dℂ altMon
    _ = _ := (div_eq_iff (harrisWeylDenominator_ne_zero
      (fun τ _ _ h => hdi τ (Units.ext h)))).mpr (by simpa only [mul_comm] using (htrace d).2.symm)

end Langlands.RealReductive.Bridge
