import Langlands.BaseChange.Unitary.SimilitudeRootSigns
import Langlands.BaseChange.Unitary.PrincipalSeriesMirrorPermutations

/-!
# Permutation representatives of the relative Weyl group

The monomial matrix model determines a permutation in each component of a Weyl class.
In a similitude group the antidiagonal involution relates the permutations in conjugate
factors. In a standard Levi the permutations also preserve the consecutive blocks.
These conditions suffice for the permutation matrices to give compact representatives.
-/

set_option autoImplicit false

open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm
open Langlands.Group.RelativeWeyl

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace PrincipalSeries.BorelData.MatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {n : ℕ} {S : Type*} {L : S → Type*} [∀ s, Field (L s)] (X : B.MatrixModel n L)

/-- Two monomial matrices with the same permutation represent the same Weyl class. -/
theorem mk_eq_mk_of_monomial_perm {x y : normalizer B.borel.M}
    {σ : S → Equiv.Perm (Fin n)}
    (hx : ∀ s, ∃ d : Fin n → (L s)ˣ, X.toHom x s = Iwasawa.diagonalUnits d *
      permutation n (L s) (σ s))
    (hy : ∀ s, ∃ d : Fin n → (L s)ˣ, X.toHom y s = Iwasawa.diagonalUnits d *
      permutation n (L s) (σ s)) :
    (QuotientGroup.mk x : B.W) = QuotientGroup.mk y := by
  apply X.mk_eq_mk_of_inv_mul_mem
  rw [X.mem_M_iff]
  intro s
  obtain ⟨d, hd⟩ := hx s
  obtain ⟨d', hd'⟩ := hy s
  have hperm : IsMonomial (permutation n (L s) (σ s)) := ⟨σ s, 1, by simp⟩
  rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hd, hd']
  simpa only [inv_inv, map_mul, map_inv, mul_inv_rev, mul_assoc] using
    (isDiag_monomial_conj (isMonomial_inv hperm)
      (isDiag_diagonalUnits (d⁻¹ * d')))

/-- The permutation of a Weyl class can be read from any monomial representative. -/
theorem weylPerm_mk_of_monomial (x : normalizer B.borel.M) (s : S)
    {σ : Equiv.Perm (Fin n)} {d : Fin n → (L s)ˣ}
    (h : X.toHom x s = Iwasawa.diagonalUnits d * permutation n (L s) σ) :
    X.weylPerm (QuotientGroup.mk x) s = σ := by
  let w : B.W := QuotientGroup.mk x
  let y : normalizer B.borel.M := Quotient.out w
  have hxy : (QuotientGroup.mk x : B.W) = QuotientGroup.mk y :=
    (QuotientGroup.out_eq' w).symm
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hxy
  obtain ⟨a, ha⟩ := X.exists_diagonalUnits (X.mem_M_of_mem_centralizer hxy) s
  change X.toHom ((x : G)⁻¹ * y) s = _ at ha
  obtain ⟨b, hb⟩ := X.toHom_out w s
  have hy : (y : G) = x * ((x : G)⁻¹ * y) := (mul_inv_cancel_left _ _).symm
  have he : X.toHom y s = Iwasawa.diagonalUnits (d * fun i => a (σ⁻¹ i)) *
      permutation n (L s) σ := by
    rw [hy, map_mul, Pi.mul_apply, h, ha, mul_assoc, permutation_mul_diagonalUnits,
      ← mul_assoc, ← map_mul]
  apply Equiv.ext
  intro j
  have hj : (X.toHom y s).val (X.weylPerm w s j) j ≠ 0 := by
    rw [show X.toHom y s = _ from hb]
    exact (monomial_ne_zero_iff _ _ _ _).mpr rfl
  rw [he] at hj
  exact ((monomial_ne_zero_iff _ _ _ _).mp hj).symm

theorem weylPerm_injective : Function.Injective X.weylPerm := by
  intro x y he
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
  apply X.mk_eq_mk_of_monomial_perm (X.toHom_out x)
  simpa only [he] using X.toHom_out y

/-- The matrix permutations as a faithful homomorphism of the relative Weyl group. -/
def weylPermHom : B.W →* (S → Equiv.Perm (Fin n)) where
  toFun := X.weylPerm
  map_one' := by
    funext s
    have h : X.toHom (↑(1 : normalizer B.borel.M)) s =
        Iwasawa.diagonalUnits 1 * permutation n (L s) 1 := by simp
    simpa only [QuotientGroup.mk_one, Pi.one_apply] using X.weylPerm_mk_of_monomial 1 s h
  map_mul' x y := by
    funext s
    obtain ⟨d, hd⟩ := X.toHom_out x s
    obtain ⟨d', hd'⟩ := X.toHom_out y s
    let σ := X.weylPerm x s
    let τ := X.weylPerm y s
    have h : X.toHom (↑((Quotient.out x : normalizer B.borel.M) * Quotient.out y)) s =
        Iwasawa.diagonalUnits (d * fun i => d' (σ⁻¹ i)) *
          permutation n (L s) (σ * τ) := by
      rw [Subgroup.coe_mul, map_mul, Pi.mul_apply, hd, hd', mul_assoc,
        ← mul_assoc (permutation n (L s) σ), permutation_mul_diagonalUnits,
        map_mul, map_mul]
      simp only [σ, τ, mul_assoc]
    simpa only [QuotientGroup.mk_mul, QuotientGroup.out_eq', Pi.mul_apply, σ, τ] using
      X.weylPerm_mk_of_monomial _ s h

theorem weylPermHom_apply (x : B.W) (s : S) : X.weylPermHom x s = X.weylPerm x s := rfl

end PrincipalSeries.BorelData.MatrixModel

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- Permutation matrices as monomial matrices with all coefficients equal to one. -/
theorem toPi_permElement_monomial {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (w : C.unitary.W) :
    C.toPi (C.permElement hσ) w = Iwasawa.diagonalUnits 1 *
      permutation n (C.unitary.B w) (σ w) := by
  rw [C.toPi_permElement, map_one, one_mul]
  rfl

theorem permElement_mul {σ τ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (hτ : C.IsMirrorFamily τ) :
    C.permElement (IsMirrorFamily.mul C hσ hτ) = C.permElement hσ * C.permElement hτ := by
  apply C.toPi_injective
  rw [map_mul, C.toPi_permElement, C.toPi_permElement, C.toPi_permElement]
  funext w
  exact map_mul (permutation n (C.unitary.B w)) _ _

theorem permElement_one : C.permElement C.isMirrorFamily_one = 1 := by
  apply C.toPi_injective
  rw [C.toPi_permElement, map_one]
  funext w
  exact map_one (permutation n (C.unitary.B w))

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem permElement_mem_standardLevi (P : StandardLeviShape C.unitary)
    {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ)
    (hP : ∀ w i, (P.blocks w).coordinateBlock (σ w i) = (P.blocks w).coordinateBlock i) :
    C.permElement hσ ∈ C.standardLevi P :=
  C.mem_standardLevi_of_perm P (fun w => ⟨1, C.toPi_permElement_monomial hσ w⟩) hP

/-- A block-preserving permutation is represented in the corresponding standard Levi. -/
def leviPermRepresentative (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
    {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ)
    (hP : ∀ w i, (P.blocks w).coordinateBlock (σ w i) = (P.blocks w).coordinateBlock i) :
    (C.standardLeviPrincipalSeriesBorel P).WeylRepresentative where
  element := ⟨⟨C.permElement hσ, C.permElement_mem_standardLevi P hσ hP⟩,
    (C.standardLeviMatrixModel h2 P).mem_normalizer_of_isPiMonomial
      (fun w => ⟨σ w, 1, C.toPi_permElement_monomial hσ w⟩)⟩
  mem_level := C.permElement_mem_K hσ

theorem weylPerm_permRepresentative (h2 : IsUnit (2 : S))
    {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ) :
    (C.principalSeriesMatrixModel h2).weylPerm (C.permRepresentative hσ).classOf = σ := by
  funext w
  exact (C.principalSeriesMatrixModel h2).weylPerm_mk_of_monomial _ w
    (C.toPi_permElement_monomial hσ w)

theorem weylPerm_leviPermRepresentative (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ)
    (hP : ∀ w i, (P.blocks w).coordinateBlock (σ w i) = (P.blocks w).coordinateBlock i) :
    (C.standardLeviMatrixModel h2 P).weylPerm (C.leviPermRepresentative h2 P hσ hP).classOf =
      σ := by
  funext w
  exact (C.standardLeviMatrixModel h2 P).weylPerm_mk_of_monomial _ w
    (C.toPi_permElement_monomial hσ w)

namespace MatrixChart

variable {C} {G : Type*} [Group G] [TopologicalSpace G]
  {B : PrincipalSeries.BorelData G} (M : C.MatrixChart B)

theorem isMirrorFamily_weylPerm (w : B.W) : C.IsMirrorFamily (M.model.weylPerm w) := by
  intro v i
  simpa only [Fin.rev_rev] using C.perm_bar_rev (M.toPi_out w) v i.rev

end MatrixChart

/-- The Weyl class has a compact representative given by its component permutations. -/
def weylRepresentative (h2 : IsUnit (2 : S)) (w : C.principalSeriesBorel.W) :
    C.principalSeriesBorel.WeylRepresentative :=
  C.permRepresentative ((C.fullMatrixChart h2).isMirrorFamily_weylPerm w)

theorem classOf_weylRepresentative (h2 : IsUnit (2 : S)) (w : C.principalSeriesBorel.W) :
    (C.weylRepresentative h2 w).classOf = w :=
  (C.principalSeriesMatrixModel h2).weylPerm_injective
    (C.weylPerm_permRepresentative h2 ((C.fullMatrixChart h2).isMirrorFamily_weylPerm w))

theorem standardLevi_weylPerm_preserves_blocks (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) (w : (C.standardLeviPrincipalSeriesBorel P).W)
    (v : C.unitary.W) (i : Fin n) :
    (P.blocks v).coordinateBlock ((C.standardLeviMatrixModel h2 P).weylPerm w v i) =
      (P.blocks v).coordinateBlock i := by
  exact C.coordinateBlock_perm_of_mem_standardLevi P ((C.leviMatrixChart h2 P).toPi_out w)
    ((Quotient.out w : normalizer (C.standardLeviPrincipalSeriesBorel P).borel.M).1).2 v i

/-- The permutation representative of a Weyl class of a standard Levi. -/
def leviWeylRepresentative (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
    (w : (C.standardLeviPrincipalSeriesBorel P).W) :
    (C.standardLeviPrincipalSeriesBorel P).WeylRepresentative :=
  C.leviPermRepresentative h2 P ((C.leviMatrixChart h2 P).isMirrorFamily_weylPerm w)
    (C.standardLevi_weylPerm_preserves_blocks h2 P w)

theorem classOf_leviWeylRepresentative (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
    (w : (C.standardLeviPrincipalSeriesBorel P).W) :
    (C.leviWeylRepresentative h2 P w).classOf = w :=
  (C.standardLeviMatrixModel h2 P).weylPerm_injective
    (C.weylPerm_leviPermRepresentative h2 P ((C.leviMatrixChart h2 P).isMirrorFamily_weylPerm w)
      (C.standardLevi_weylPerm_preserves_blocks h2 P w))

end SimilitudeModel

end

end Langlands.BaseChange.Unitary
