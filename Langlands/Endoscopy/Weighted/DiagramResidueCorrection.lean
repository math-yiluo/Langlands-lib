import Langlands.Endoscopy.Weighted.DiagramNormCharacter
import Langlands.Endoscopy.Weighted.DiagramUnramifiedRoots

/-! # The type three correction by squares in the root residue fields -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable
set_option maxHeartbeats 1500000

namespace RootCharacter
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {L : Type*} [NormedField L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hL : ∀ z : L, ‖z‖ = spectralNorm F L z) (σ : Gal(L/F))
  (hs : Function.Involutive σ.toRingEquiv) (hi : σ ∈ inertia F L)
  (h2 : ‖(2 : L)‖ = 1)

include hL hi h2 in
private theorem two_square (x : L) (hx : x * σ x = 2) :
    IsSquare (2 : ResidueField (extensionIntegers F L)) := by
  have hn : ‖σ x‖ = ‖x‖ := by rw [hL,hL x,← spectralNorm_eq_of_equiv σ]
  have hu : ‖x‖ = 1 := by
    rw [← hx,norm_mul,hn,← pow_two,sq_eq_one_iff] at h2
    exact h2.resolve_right (by have := norm_nonneg x; linarith)
  let O := extensionIntegers F L
  let b : O := ⟨x, show spectralNorm F L x ≤ 1 by rw [← hL,hu]⟩
  have hb : b * integerAut F L σ b = 2 := Subtype.ext (by
    change x * σ x = O.subtype 2
    rw [hx,map_ofNat])
  refine ⟨residue O b,?_⟩
  rw [← map_ofNat (residue O) 2,← hb,map_mul,(mem_inertia_iff F L σ).mp hi b]

include hL hi h2 in
private theorem two_value (χ : L →*₀ ℂ) (ht : TameRootCharacter χ)
    (hinv : ∀ z, χ (σ z) = (χ z)⁻¹) (h : IsSquare (2 : ResidueField (extensionIntegers F L))) :
    χ 2 = 1 := by
  let O := extensionIntegers F L
  obtain ⟨a,ha⟩ := h
  obtain ⟨y,rfl⟩ := residue_surjective a
  have hm : y * integerAut F L σ y - 2 ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff,map_sub,map_mul,map_ofNat,(mem_inertia_iff F L σ).mp hi y,← ha,sub_self]
  have hy : ‖(y : L) * σ y - 2‖ < 1 := by
    rw [hL]
    have hp := (mem_maximalIdeal_iff_lt (spectralValuation F L) _).mp hm
    have he : O.subtype (y * integerAut F L σ y - 2) = (y : L) * σ y - 2 := by
      rw [map_sub,map_mul,map_ofNat]; rfl
    rw [← he]
    exact hp
  have hx0 : (2 : L) ≠ 0 := by intro he; simp [he] at h2
  have hy0 : (y : L) ≠ 0 := by intro he; simp [he,h2] at hy
  have he := ht ((y : L) * σ y / 2) (by rwa [div_sub_one hx0,norm_div,h2,div_one])
  rw [map_div₀,map_mul,hinv,mul_inv_cancel₀ (IsUnit.ne_zero ((isUnit_iff_ne_zero.mpr hy0).map χ)),
    one_div,inv_eq_one] at he
  exact he

include hL hi h2 hs in
/-- A tame extension of the norm character at a ramified quadratic pair
has value one at two precisely when the residue of two is a square. -/
theorem ramified_two (χ : Lˣ →* ℂˣ) (ht : TameRootCharacter (atZero χ))
    (hinv : ∀ z, atZero χ (σ z) = (atZero χ z)⁻¹)
    (hk : ∀ x : fixedUnits σ.toRingEquiv, χ x = 1 ↔ x ∈ (relativeNorm σ.toRingEquiv hs).range) :
    atZero χ 2 = 1 ↔ IsSquare (2 : ResidueField (extensionIntegers F L)) := by
  refine ⟨fun h => ?_,two_value hL σ hi h2 _ ht hinv⟩
  have h0 : (2 : L) ≠ 0 := by intro he; simp [he] at h2
  let x : fixedUnits σ.toRingEquiv := ⟨Units.mk0 2 h0,show σ 2 = 2 from map_ofNat σ 2⟩
  change atZero χ x.val = 1 at h
  rw [atZero_apply] at h
  obtain ⟨y,hy⟩ := (hk x).mp (Units.ext h)
  exact two_square hL σ hi h2 y (congrArg (fun z => (z.val : L)) hy)

end RootCharacter

open RootCharacter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

namespace DiagramTransferRoots
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [NormedField K] [Algebra F K] [FiniteDimensional F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]
  (q : DiagramTransferRoots R)

/-- The doubled orbits reversed by inertia for which two is a nonsquare
in the residue field of the root. -/
def negativeRows : Finset R.Index := Finset.univ.filter fun i =>
  (q.factor i).kind = .doubled ∧ R.InertiaSymmetric i ∧
    ¬IsSquare (2 : ResidueField (extensionIntegers F (R.rootField i)))

/-- Agreement of the chosen characters with tame extensions of the
quadratic norm characters at the doubled representatives only. -/
def NormDoubled : Prop := ∃ (N : R.NormCharacters), ∀ i, (q.factor i).kind = .doubled →
  ∃ e : N.Extension i, q.χ i = atZero e.χ

variable [CharZero F] [IsUltrametricDist K]
  (hK : ∀ z : K, ‖z‖ = spectralNorm F K z) (ho : 2 < residueChar F)
  (hq : q.NormDoubled)
include hK ho hq

theorem correction_residue (i : R.Index) :
    (q.factor i).correction = if i ∈ q.negativeRows then -1 else 1 := by
  simp only [RootFactor.correction,negativeRows,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hd : (q.factor i).kind = .doubled
  · simp only [hd,ite_true,true_and]
    obtain ⟨N,hN⟩ := hq
    obtain ⟨e,he⟩ := hN i hd
    change q.χ i 2 = _
    rw [he]
    have hp : ‖(residueChar F : R.rootField i)‖ < 1 := by
      have he' : ‖(residueChar F : R.rootField i)‖ = ‖(residueChar F : K)‖ :=
        congrArg norm (map_natCast (R.rootField i).val _)
      exact he'.trans_lt (DiagramRootChart.spectral_residue_lt hK)
    let : IsUltrametricDist (R.rootField i) := IsUltrametricDist.subtype _
    have h2 : ‖(2 : R.rootField i)‖ = 1 := by
      simpa using norm_natCast_eq_one_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    by_cases hi : R.InertiaSymmetric i
    · have hi' := hi
      obtain ⟨σ,_,hσ⟩ := hi
      have h : R.Symmetric i := ⟨_,hσ⟩
      simp only [hi',true_and]
      have hh : h.reverses.involution ∈ inertia F (R.rootField i) := h.signResidue_eq_one.mpr hi'
      have ht := ramified_two (DiagramRootChart.spectral_root hK i) h.reverses.involution h.involutive
        hh h2 e.χ e.tame (e.inverse h) (fun x => by rw [e.restrict h x]; exact N.kernel i h x)
      split
      · rename_i hu
        have hinv := e.inverse h 2
        rw [map_ofNat] at hinv
        have hn : atZero e.χ 2 ≠ 0 := (IsUnit.ne_zero ((isUnit_iff_ne_zero.mpr (two_ne_zero :
          (2 : R.rootField i) ≠ 0)).map (atZero e.χ)))
        have hsq : atZero e.χ 2 ^ 2 = 1 := by
          rw [sq]
          exact (congrArg (atZero e.χ 2 * ·) hinv).trans (mul_inv_cancel₀ hn)
        exact (sq_eq_one_iff.mp hsq).resolve_left (fun h1 => hu (ht.mp h1))
      · rename_i hu
        exact ht.mpr (not_not.mp hu)
    · rw [ite_eq_right (fun h => hi h.1)]
      by_cases h : R.Symmetric i
      · apply (e.units h).mpr _ _ h2
        intro x hx
        rw [N.kernel]
        exact N.fixed_unit_norm hK (DiagramRootChart.spectral_residue_lt hK) ho i h hi x hx
      · change atZero e.χ (Units.mk0 2 (two_ne_zero : (2 : R.rootField i) ≠ 0)) = 1
        rw [atZero_apply,e.asymmetric h]
        rfl
  · simp only [hd,ite_false,false_and]

theorem correction_parity : typeThreeCorrection q.factor = (-1 : ℂ) ^ q.negativeRows.card := by
  rw [typeThreeCorrection,Finset.prod_congr rfl (fun i _ => q.correction_residue hK ho hq i),
    ← Finset.prod_filter,Finset.prod_const]
  simp

theorem correction_iff_even : typeThreeCorrection q.factor = 1 ↔ Even q.negativeRows.card := by
  rw [q.correction_parity hK ho hq,neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)]

end DiagramTransferRoots

namespace DiagramRootChart
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [NormedField K] [Algebra F K] [FiniteDimensional F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (R : DiagramRootChart C K S)
  [CharZero F] [CharZero K] [IsUltrametricDist K] {γ₀ : D'.X →+ Additive Kˣ}
  (hr : DiagramGroupRegular C γ₀) (hK : ∀ z : K, ‖z‖ = spectralNorm F K z)
  (ho : 2 < residueChar F) (s : D.Y →+ Additive ℂˣ) (ε : rationalPoints S.toGrp)

theorem transferRoots_normDoubled : (R.transferRoots hr hK ho s ε).NormDoubled :=
  ⟨R.normCharacters hr hK,fun i _ =>
    ⟨(R.normCharacters hr hK).extend (spectral_residue_lt hK) ho i,rfl⟩⟩

variable [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

theorem transferRoots_parity :
    typeThreeCorrection (R.transferRoots hr hK ho s ε).factor =
      (-1 : ℂ) ^ (R.transferRoots hr hK ho s ε).negativeRows.card :=
  (R.transferRoots hr hK ho s ε).correction_parity hK ho
    (R.transferRoots_normDoubled hr hK ho s ε)

theorem transferRoots_correction_unramified (hs : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp))
    (ht : IsSplitTorus (baseChanged F K S.toGrp)) :
    typeThreeCorrection (R.transferRoots hr hK ho s ε).factor = 1 := by
  rw [R.transferRoots_parity hr hK ho s ε]
  have he : (R.transferRoots hr hK ho s ε).negativeRows = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact R.no_reversal_of_unramified hr hs ht i (Finset.mem_filter.mp hi).2.2.1
  rw [he,Finset.card_empty,pow_zero]

end DiagramRootChart
end Langlands.Endoscopy.Weighted
