import Langlands.BaseChange.Unitary.SimilitudeTorusLattice
import Langlands.BaseChange.Unitary.SimilitudeLeviIwasawa
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

/-! # Weyl elements of similitude groups as permutations of diagonal coordinates

See `SimilitudeWeylPermutation.md`.
-/

noncomputable section

set_option autoImplicit false

universe u v w

namespace Langlands.GeneralLinear.BruhatNormalForm

variable {K : Type*} [Field K] {n : ℕ}

/-- The support of a monomial matrix is the graph of its permutation. -/
theorem monomial_ne_zero_iff (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) (i j : Fin n) :
    (Iwasawa.diagonalUnits d * permutation n K σ) i j ≠ 0 ↔ σ j = i := by
  rw [monomial_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The support of the inverse of a monomial matrix is the graph of the inverse permutation. -/
theorem monomial_inv_ne_zero_iff (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) (i j : Fin n) :
    (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹ i j ≠ 0 ↔ σ i = j := by
  rw [mul_inv_rev, permutation_inv, permutation_mul_entry, inv_inv, ← map_inv]
  change (Iwasawa.diagonalUnits d⁻¹).val (σ i) j ≠ 0 ↔ σ i = j
  rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Conjugation by a monomial matrix moves the diagonal entries of a matrix along the
permutation. -/
theorem monomial_conj_apply_perm (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (b : GeneralLinear n K) (i : Fin n) :
    (Iwasawa.diagonalUnits d * permutation n K σ * b *
      (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹) (σ i) (σ i) = b i i := by
  have e : Iwasawa.diagonalUnits d * permutation n K σ * b *
      (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹ =
      Iwasawa.diagonalUnits d * (permutation n K σ * b * (permutation n K σ)⁻¹) *
        (Iwasawa.diagonalUnits d)⁻¹ := by group
  have hσ : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  rw [e, diagonalUnits_conj_apply, permutation_conjugate_entry, hσ,
    mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end Langlands.GeneralLinear.BruhatNormalForm

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

namespace PrincipalSeries.BorelData.MatrixModel

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {n : ℕ} {S : Type v}
  {L : S → Type w} [∀ s, Field (L s)] (Y : B.MatrixModel n L)

/-- The permutation of the monomial image, in the component `s`, of the chosen representative of
a Weyl element. -/
def weylPerm (x : B.W) (s : S) : Equiv.Perm (Fin n) :=
  Classical.choose (Y.isPiMonomial_of_mem_normalizer (Quotient.out x).property s)

theorem toHom_out (x : B.W) (s : S) :
    ∃ d : Fin n → (L s)ˣ, Y.toHom ((Quotient.out x : normalizer B.borel.M) : G) s =
      Iwasawa.diagonalUnits d * permutation n (L s) (Y.weylPerm x s) :=
  Classical.choose_spec (Y.isPiMonomial_of_mem_normalizer (Quotient.out x).property s)

theorem torusAction_eq_out (x : B.W) (t : B.borel.M) :
    (torusAction B.borel.M x t : G) =
      (Quotient.out x : normalizer B.borel.M) * t * ((Quotient.out x : normalizer B.borel.M) : G)⁻¹ := by
  have h := torusAction_mk_apply B.borel.M (Quotient.out x) t
  rwa [QuotientGroup.out_eq'] at h

/-- A Weyl element moves the diagonal entries of a torus element along its permutation. -/
theorem toHom_torusAction_apply (x : B.W) (t : B.borel.M) (s : S) (i : Fin n) :
    (Y.toHom (torusAction B.borel.M x t : G) s).val (Y.weylPerm x s i) (Y.weylPerm x s i) =
      (Y.toHom (t : G) s).val i i := by
  obtain ⟨d, hd⟩ := Y.toHom_out x s
  rw [torusAction_eq_out x t, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply,
    Pi.inv_apply, hd]
  exact monomial_conj_apply_perm _ d _ i

end PrincipalSeries.BorelData.MatrixModel

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The entries of a similitude and the reversed entries of the inverse of its conjugate
component vanish together. -/
theorem toPi_ne_zero_iff_bar (g : C.G) (x : C.unitary.W) (i j : Fin n) :
    (C.toPi g x).val i j ≠ 0 ↔ ((C.toPi g (C.unitary.bar x))⁻¹).val j.rev i.rev ≠ 0 := by
  have h : (C.twistPi (C.toPi g) x).val i j =
      ((MulEquiv.piUnits (Langlands.Shimura.AlgebraInvolution.scalarUnits (A := C.unitary.R)
        (C.multiplier g)⁻¹) * C.toPi g) x).val i j := by
    rw [C.twistPi_toPi]
  rw [C.twistPi_entry, C.scalarUnits_mul_entry] at h
  have hs : C.scalar (((C.multiplier g)⁻¹ : Sˣ) : S) x ≠ 0 :=
    ((((C.multiplier g)⁻¹).isUnit.map C.scalar).map
      (Pi.evalMonoidHom (fun x => C.unitary.B x) x)).ne_zero
  rw [← map_ne_zero_iff _ (C.unitary.c x).injective, h]
  exact ⟨fun h0 => mul_ne_zero hs h0, fun h0 h1 => h0 (by rw [h1, mul_zero])⟩

variable {C}

/-- The permutations of a similitude with monomial components are compatible with reversing the
index and conjugating the component. -/
theorem perm_bar_rev {g : C.G} {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hg : ∀ x, ∃ d : Fin n → (C.unitary.B x)ˣ,
      C.toPi g x = Iwasawa.diagonalUnits d * permutation n (C.unitary.B x) (σ x))
    (x : C.unitary.W) (j : Fin n) : σ (C.unitary.bar x) j.rev = (σ x j).rev := by
  obtain ⟨d, hd⟩ := hg x
  obtain ⟨d', hd'⟩ := hg (C.unitary.bar x)
  have h1 : (C.toPi g x).val (σ x j) j ≠ 0 := by
    rw [hd]
    exact (monomial_ne_zero_iff _ _ _ _).mpr rfl
  have h2 := (C.toPi_ne_zero_iff_bar g x (σ x j) j).mp h1
  rw [hd'] at h2
  exact (monomial_inv_ne_zero_iff _ _ _ _).mp h2

/-- A similitude with monomial components lies in a standard Levi when its permutations preserve
the blocks. -/
theorem mem_standardLevi_of_perm (P : StandardLeviShape C.unitary) {g : C.G}
    {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hg : ∀ x, ∃ d : Fin n → (C.unitary.B x)ˣ,
      C.toPi g x = Iwasawa.diagonalUnits d * permutation n (C.unitary.B x) (σ x))
    (hσ : ∀ x j, (P.blocks x).coordinateBlock (σ x j) = (P.blocks x).coordinateBlock j) :
    g ∈ C.standardLevi P := by
  rw [C.mem_standardLevi_iff_offBlock_eq_zero]
  intro x i j hij
  obtain ⟨d, hd⟩ := hg x
  by_contra hne
  have h : (C.toPi g x).val i j ≠ 0 := hne
  rw [hd] at h
  have he : σ x j = i := (monomial_ne_zero_iff _ _ _ _).mp h
  exact hij (he ▸ hσ x j)

/-- The permutations of a monomial element of a standard Levi preserve the blocks. -/
theorem coordinateBlock_perm_of_mem_standardLevi (P : StandardLeviShape C.unitary) {g : C.G}
    {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hg : ∀ x, ∃ d : Fin n → (C.unitary.B x)ˣ,
      C.toPi g x = Iwasawa.diagonalUnits d * permutation n (C.unitary.B x) (σ x))
    (hL : g ∈ C.standardLevi P) (x : C.unitary.W) (j : Fin n) :
    (P.blocks x).coordinateBlock (σ x j) = (P.blocks x).coordinateBlock j := by
  by_contra hij
  obtain ⟨d, hd⟩ := hg x
  have h0 := (C.mem_standardLevi_iff_offBlock_eq_zero P g).mp hL x (σ x j) j hij
  have h1 : (C.toPi g x).val (σ x j) j ≠ 0 := by
    rw [hd]
    exact (monomial_ne_zero_iff _ _ _ _).mpr rfl
  exact h1 h0

section Charts

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

variable (C) in
/-- The torus chart of the principal-series Borel data of the similitude group. -/
def fullTorusChart : C.TorusChart C.principalSeriesBorel where
  incl := MonoidHom.id C.T
  surjective := Function.surjective_id
  mem_torusLevel_iff _ := Iff.rfl

variable (C) in
/-- The torus chart of the principal-series Borel data of a standard Levi subgroup. -/
def leviTorusChart (P : StandardLeviShape C.unitary) :
    C.TorusChart (C.standardLeviPrincipalSeriesBorel P) where
  incl := C.standardLeviTorusInclusion P
  surjective t := ⟨⟨⟨t, C.torus_le_standardLevi P t.2⟩, t.2⟩, rfl⟩
  mem_torusLevel_iff _ := Iff.rfl

theorem principalSeriesMatrixModel_toHom (h2 : IsUnit (2 : S)) (t : C.principalSeriesBorel.borel.M) :
    (C.principalSeriesMatrixModel h2).toHom (t : C.G) = C.toPi (C.fullTorusChart.incl t) :=
  rfl

theorem standardLeviMatrixModel_toHom (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
    (t : (C.standardLeviPrincipalSeriesBorel P).borel.M) :
    (C.standardLeviMatrixModel h2 P).toHom (t : C.standardLevi P) =
      C.toPi ((C.leviTorusChart P).incl t) :=
  rfl

end Charts

section Lattice

variable [IsTopologicalRing S] [T2Space S] [NeZero n] {G : Type*} [Group G] [TopologicalSpace G]
  {B : PrincipalSeries.BorelData G} (X : C.TorusChart B) (Y : B.MatrixModel n C.unitary.B)
  {Tc : PrincipalSeries.TorusCoordinates B}

/-- The Weyl action on cocharacters permutes their lattice orders. -/
theorem TorusChart.latticeOrd_action (hXY : ∀ t : B.borel.M, Y.toHom (t : G) = C.toPi (X.incl t))
    (R : PrincipalSeries.RootData Tc) (x : B.W) (τ : Tc.Lattice) (s : C.unitary.W) (a : Fin n) :
    X.latticeOrd Tc s (Y.weylPerm x s a)
        (Multiplicative.toAdd (R.action x (Multiplicative.ofAdd τ))) =
      X.latticeOrd Tc s a τ := by
  have hv : Multiplicative.ofAdd τ = Tc.valuation (Tc.atUniformizer τ) :=
    (Tc.valuation_uniformizer _).symm
  rw [hv, ← R.valuation_equivariant, X.latticeOrd_valuation, X.latticeOrd_apply,
    C.diagonalOrd_eq_ord, C.diagonalOrd_eq_ord, ← hXY, ← hXY, Y.toHom_torusAction_apply]

end Lattice

end SimilitudeModel

end Langlands.BaseChange.Unitary
