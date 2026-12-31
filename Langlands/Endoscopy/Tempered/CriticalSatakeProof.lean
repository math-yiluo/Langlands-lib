import Langlands.Endoscopy.Tempered.CriticalSatakeStatement
import Langlands.Endoscopy.Tempered.CriticalStringProof
import Langlands.BaseChange.AuxiliaryRegularElliptic
import Langlands.Global.Factors.CuspidalNormPowerTwist
import Langlands.Representation.Unramified.WeakTransfer

/-! # From standard spherical data to the polynomial of one Arthur block -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Unramified

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global

universe B

private theorem satakeProduct_sum {m : ℕ} (a : ℂˣ) (t : Fin m → Multiset ℂˣ) :
    satakeProduct a (∑ j, t j) = ∏ j, satakeProduct a (t j) := by
  suffices ∀ s : Finset (Fin m), satakeProduct a (∑ j ∈ s, t j) =
      ∏ j ∈ s, satakeProduct a (t j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [satakeProduct]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    simp [satakeProduct]

/-- Express the normalized product of a tuple by a diagonal matrix. -/
theorem satakeProduct_tuple {n : ℕ} (a : ℂˣ) (z : Fin n → ℂˣ) :
    satakeProduct a (Eigenvalues.ofTuple z) =
      Matrix.charpoly (Matrix.diagonal fun i => (a : ℂ) * (z i : ℂ)) := by
  simp [satakeProduct, Eigenvalues.ofTuple, List.map_ofFn, Function.comp_def,
    List.prod_ofFn, Matrix.charpoly_diagonal]

/-- The same additional scalar can be applied to the spectrum and the matrix. -/
theorem satakeProduct_scale {n : ℕ} (a u : ℂˣ) (t : Eigenvalues n)
    (M : Matrix (Fin n) (Fin n) ℂ) (h : M.charpoly = satakeProduct a t) :
    satakeProduct a (Eigenvalues.scale u t) = Matrix.charpoly ((u : ℂ) • M) := by
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective n t
  let D := Matrix.diagonal fun i => (a : ℂ) * (z i : ℂ)
  have hd : M.charpoly = D.charpoly := h.trans (satakeProduct_tuple a z)
  have he : Matrix.charpoly ((u : ℂ) • M) = Matrix.charpoly ((u : ℂ) • D) := by
    rw [BaseChange.ResidueRigidity.charpoly_smul u.ne_zero,
      BaseChange.ResidueRigidity.charpoly_smul u.ne_zero, hd]
  rw [he, Eigenvalues.scale_ofTuple, satakeProduct_tuple]
  dsimp only [D]
  rw [← Matrix.diagonal_smul]
  congr 2
  funext i
  simp [mul_left_comm]

variable {K : Type} [Field K] [NumberField K]

private theorem shift_value (w : FinitePlace K) (m j : ℕ) :
    ((HeckeCharacter.normPower K (((m : ℂ) + 1) / 2 - ((j : ℂ) + 1))).finiteUniformizerValue w : ℂ) =
      ((Real.rpow (Ideal.absNorm w.asIdeal) (-((((m : ℚ) - 1) / 2 - j : ℚ) : ℝ))) : ℂ) := by
  rw [NormPowerTwist.finiteUniformizerValue_normPower,
    CuspidalPairEulerConvergence.residueCardinality_eq_absNorm,
    Real.rpow_eq_pow, Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 1
  ring

private theorem string_polynomial {F : Type} [Field F] [NumberField F] [Algebra F K]
    {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F} (Φ : HeckeParameter X K C N)
    (w : FinitePlace K) (a : ℂˣ) {d : ℕ} (l : C.Class d.succPNat) (m : ℕ) (hm : 0 < m)
    (t : Eigenvalues (d + 1))
    (h : Matrix.charpoly (lWeil (Φ.finite w d.succPNat l).val frobenius).val =
      satakeProduct a t) :
    satakeProduct a (∑ j : Fin m, (Eigenvalues.scale
      ((HeckeCharacter.normPower K (((m : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))).finiteUniformizerValue w)
      t : Multiset ℂˣ)) =
      Φ.blockPolynomial w ⟨d.succPNat, l, ⟨m, hm⟩⟩ := by
  simp only [satakeProduct_sum, HeckeParameter.blockPolynomial, exponents,
    bind_pure_comp, List.map_eq_map, List.map_map, Function.comp_def]
  rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro j _
  rw [satakeProduct_scale a _ t _ h, shift_value]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem criticalSatake : CriticalSatakeStatement := by
  intro hg F _ _ K _ _ _ _ C r X _ _ A _ _ _ κ H Φ τ hc hl W hW
  obtain ⟨P, V, y, hP, hy, hy0, hyV, hchart⟩ := hc W hW
  obtain ⟨m, d, S, Q, hm, hdeg, hS, hs⟩ := criticalString hg K r P hP
  have he : (d + 1) * m = r + 1 := (Nat.mul_comm _ _).trans hdeg
  obtain ⟨l, hl⟩ := hl d ⟨m, he.symm⟩ S Q hS
  refine ⟨⟨d.succPNat, l, ⟨m, hm⟩⟩, V, y, he, hy, hy0, hyV, ?_⟩
  have hfin := eventually_cofinite.mp hl
  filter_upwards [hchart, SpectralSystem.eventually_avoidsAbove (F := F) Q.exceptional,
    SpectralSystem.eventually_avoidsAbove (F := F) hfin.toFinset] with p hchart hQ hgood hp
  choose t χ ht hχ hval using fun w : FinitePlacesAbove K p => hs w.val (hQ w)
  obtain ⟨z, hz, hz'⟩ := hchart hp t fun w => ⟨χ w, hχ w, hval w⟩
  refine ⟨z, hz, fun w => ?_⟩
  have hw := hgood w
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hw
  obtain ⟨hlu, hpoly⟩ := hw (hQ w)
  refine ⟨hlu, fun x hx => (hz' w x hx).trans ?_⟩
  rw [ht w]
  exact string_polynomial Φ w.val (τ w.val) l m hm _ hpoly

/-- Use a degree given as a field of the global setting. The charts can be
specified after identifying the degree with any successor. -/
theorem criticalSatake_of_positive
    (hg : Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearCuspidalDatumGramClassStatement)
    {F : Type} [Field F] [NumberField F] [Algebra F K] [CompactSpace (AdeleQuotient K)]
    {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type*} {H : HeckeLevi X A κ} {Φ : HeckeParameter X K C N}
    {τ : FinitePlace K → ℂˣ}
    (hc : ∀ (r : ℕ) (h : N = r + 1), StandardCharts H (h ▸ Φ.std) τ)
    (hl : CuspidalPolynomials Φ τ) : BlockVectors H Φ := by
  cases N with
  | zero => exact (Nat.lt_irrefl _ Φ.positive).elim
  | succ r => exact criticalSatake hg (hc r rfl) hl

end Langlands.Endoscopy.Tempered
