import Langlands.Covering.BrylinskiDeligne.LatticeDatumBaseChange
import Langlands.Covering.BrylinskiDeligne.NumberFieldGlobalLGroup
import Langlands.Covering.Dual.GlobalFundamentalLatticeChange

/-! # From the local L-group at a place to the global L-group

Let `K / k` be a field extension, `pK` a base change of a split pinning `p` over `k`, and
`(Q, 𝓔, f)` a lattice datum for `p` with base change `(Q_K, 𝓔_K, f_K)`. Take the data of a global
fundamental extension of the lattice datum over `k`: a skew bimultiplicative pairing `h` with
`n`-torsion values in `ℂˣ` on a commutative group `A`, trivial on a subgroup `R`, and a
homomorphism `j : kˣ/kˣⁿ → A` into `R`. Take a pairing `h_v` on `Kˣ/Kˣⁿ` and a homomorphism
`φ : Kˣ/Kˣⁿ → A` with `h(φ a, φ b) = h_v(a, b)` and `h(j b, φ a) = h_v(b_K, a)`, where `b_K` is the
image of `b` in `Kˣ/Kˣⁿ`.

Then the identification `Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}`, the homomorphism
`E_{Q,n} → E_{Q_K,n}` of the lattice extensions of Gan–Gao (5.1) and `φ` give a homomorphism from
the local fundamental extension of `(Q_K, 𝓔_K, f_K)` with the pairing `h_v` to the global
fundamental extension of `(Q, 𝓔, f)`: on the character groups it is restriction along the
identification of the lattice quotients, and it covers `a ↦ [φ a]`. With homomorphisms `θ` of the
groups into whose centres the character groups are pushed and `τ : W_v → W` of the groups over
which the extensions are pulled back, it gives a homomorphism from the local L-group extension to
the global one.

For a number field `K` with a primitive `n`-th root of unity, a homomorphism
`ε : μₙ(K) → ℂˣ` and a place `v`, the local pairing is the `n`-th Hilbert pairing of the
completion `K_v` through `ε`, `φ` is the inclusion of `K_vˣ/K_vˣⁿ` into `𝔸ˣ/𝔸ˣⁿ` at `v`, `R` is
the image of `Kˣ` and `j` the principal map; the two compatibilities are the restriction of the
idelic Hilbert pairing to one place. This gives a homomorphism into the global L-group extension
of Gan–Gao §13.2 from the L-group extension of the base change of the lattice datum to `K_v`. -/

noncomputable section

universe u v w x y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.KTheory
open scoped NumberField

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

section BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  (pK : p.BaseChange K)

section LatticeQuotient

variable (Q : WeylInvariantQuadraticForm p) (n : ℕ) [NeZero n]

/-- The identification `Y_{Q,n} ≃ Y'_{Q_K,n}` maps `Y^sc_{Q,n}` into `Y'^sc_{Q_K,n}`. -/
theorem modifiedCorootLattice_le_comap_baseChange :
    modifiedCorootLattice Q n ≤
      (modifiedCorootLattice (Q.baseChange pK) n).comap
        (congruenceLatticeBaseChange pK Q n).toLinearMap :=
  Submodule.map_le_iff_le_comap.mp (map_modifiedCorootLattice pK Q n).le

omit [NeZero n] in
/-- The identification `Y_{Q,n} ≃ Y'_{Q_K,n}` carries the restriction of `Q` to the restriction
of `Q_K`. -/
theorem congruenceQuadraticForm_baseChange (y : congruenceLattice (polarization Q.form) n) :
    congruenceQuadraticForm (Q.baseChange pK) n (congruenceLatticeBaseChange pK Q n y) =
      congruenceQuadraticForm Q n y := by
  rw [congruenceQuadraticForm_apply, congruenceQuadraticForm_apply,
    coe_congruenceLatticeBaseChange, WeylInvariantQuadraticForm.baseChange_form_cocharacterEquiv]

/-- Characters of `Y'_{Q_K,n}/Y'^sc_{Q_K,n}` restricted along the identification
`Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}`. -/
def latticeQuotientCharacterBaseChange :
    LatticeQuotientCharacter (Q.baseChange pK) n →* LatticeQuotientCharacter Q n :=
  Dual.precompose (latticeQuotientBaseChangeHom pK Q n)

@[simp] theorem latticeQuotientCharacterBaseChange_apply
    (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    latticeQuotientCharacterBaseChange pK Q n ψ = ψ.comp (latticeQuotientBaseChangeHom pK Q n) :=
  rfl

/-- Restriction of characters along the identification of the lattice quotients is bijective. -/
theorem latticeQuotientCharacterBaseChange_bijective :
    Function.Bijective (latticeQuotientCharacterBaseChange pK Q n) := by
  let f := latticeQuotientBaseChange pK Q n
  let finv : Multiplicative (congruenceLattice (polarization Q.form) n ⧸ modifiedCorootLattice Q n)
      →* Multiplicative (congruenceLattice (polarization (Q.baseChange pK).form) n ⧸
        modifiedCorootLattice (Q.baseChange pK) n) :=
    AddMonoidHom.toMultiplicative f.toLinearMap.toAddMonoidHom
  let ginv : Multiplicative (congruenceLattice (polarization (Q.baseChange pK).form) n ⧸
        modifiedCorootLattice (Q.baseChange pK) n) →*
      Multiplicative (congruenceLattice (polarization Q.form) n ⧸ modifiedCorootLattice Q n) :=
    AddMonoidHom.toMultiplicative f.symm.toLinearMap.toAddMonoidHom
  refine Function.bijective_iff_has_inverse.mpr ⟨fun χ => χ.comp ginv, fun ψ => ?_, fun χ => ?_⟩
  · refine MonoidHom.ext fun z => ?_
    change ψ (Multiplicative.ofAdd (f (f.symm z.toAdd))) = ψ z
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · refine MonoidHom.ext fun z => ?_
    change χ (Multiplicative.ofAdd (f.symm (f z.toAdd))) = χ z
    rw [LinearEquiv.symm_apply_apply]
    rfl

section FirstTwist

variable {A : Type w} [CommGroup A] (h : A →* A →* ℂˣ) (hpow : ∀ a b, h a b ^ n = 1)
  (hv : UnitsModPow K n →* UnitsModPow K n →* ℂˣ)

/-- For the first-twist data of `(Q, n)` and of `(Q_K, n)`, the homomorphism of lattice
quotients induced by `Y_{Q,n} ≃ Y'_{Q_K,n}` is the identification of the lattice quotients. -/
theorem latticeQuotientMap_baseChange
    (z : Multiplicative (congruenceLattice (polarization Q.form) n ⧸ modifiedCorootLattice Q n)) :
    (firstTwistDataOn Q n h hpow).latticeQuotientMap (firstTwistData (Q.baseChange pK) n hv)
        (congruenceLatticeBaseChange pK Q n).toLinearMap
        (modifiedCorootLattice_le_comap_baseChange pK Q n) z =
      latticeQuotientBaseChangeHom pK Q n z := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (modifiedCorootLattice Q n)
    (Multiplicative.toAdd z)
  have hz : z = Multiplicative.ofAdd (Submodule.Quotient.mk y) := by
    rw [hy]
    rfl
  subst hz
  rfl

/-- For the first-twist data of `(Q, n)` and of `(Q_K, n)`, restriction of characters along the
homomorphism of lattice quotients is `latticeQuotientCharacterBaseChange`. -/
theorem characterMap_baseChange (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    (firstTwistDataOn Q n h hpow).characterMap (firstTwistData (Q.baseChange pK) n hv)
        (congruenceLatticeBaseChange pK Q n).toLinearMap
        (modifiedCorootLattice_le_comap_baseChange pK Q n) ψ =
      latticeQuotientCharacterBaseChange pK Q n ψ :=
  MonoidHom.ext fun z => congrArg ψ (latticeQuotientMap_baseChange pK Q n h hpow hv z)

end FirstTwist

end LatticeQuotient

namespace LatticeDatum

variable {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)
  (n : ℕ) [NeZero n] {A : Type w} [CommGroup A]
  (h : A →* A →* ℂˣ) (hpow : ∀ a b, h a b ^ n = 1)
  (R : Subgroup A) (trivial : ∀ r s : R, h (r : A) (s : A) = 1)
  (skew : ∀ a b : A, h b a = (h a b)⁻¹)
  (j : UnitsModPow k n →* A) (hj : ∀ b, j b ∈ R)
  (hv : UnitsModPow K n →* UnitsModPow K n →* ℂˣ) (φ : UnitsModPow K n →* A)
  (hφ : ∀ a b, h (φ a) (φ b) = hv a b)
  (hκ : ∀ b a, h (j b) (φ a) = hv (unitsModPowMap k K n b) a)

/-- The homomorphism `E_{Q,n} → E_{Q_K,n}` of the lattice extensions of Gan–Gao (5.1) lies over
the homomorphism of lattice quotients of the first-twist data of `(Q, n)` and `(Q_K, n)`. -/
theorem rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap
    (z : SecondTwistLattice 𝔈 n) :
    (secondTwistLatticeExtension (𝔈.baseChange pK) n).rightHom
        (𝔈.secondTwistLatticeBaseChange pK n z) =
      (firstTwistDataOn Q n h hpow).latticeQuotientMap (firstTwistData (Q.baseChange pK) n hv)
        (congruenceLatticeBaseChange pK Q n).toLinearMap
        (modifiedCorootLattice_le_comap_baseChange pK Q n)
        ((latticeExtensionOn 𝔈 n h hpow).rightHom z) :=
  (𝔈.rightHom_secondTwistLatticeBaseChange pK n z).trans
    (latticeQuotientMap_baseChange pK Q n h hpow hv _).symm

/-- The homomorphism from the fundamental extension of the base-changed lattice datum, formed with
a pairing `h_v` on `Kˣ/Kˣⁿ`, to the global fundamental extension of the lattice datum, formed with
`h`, `R` and `j`, induced by `φ : Kˣ/Kˣⁿ → A`, the identification of the lattice quotients and the
homomorphism of the lattice extensions of Gan–Gao (5.1). -/
def fundamentalLocalGlobal :
    Fundamental (𝔈.baseChange pK) n hv →* GlobalFundamental 𝔈 n h hpow R trivial skew j hj :=
  ((firstTwistDataOn Q n h hpow).fundamentalLatticeChange
    (firstTwistData (Q.baseChange pK) n hv) (congruenceLatticeBaseChange pK Q n).toLinearMap
    (modifiedCorootLattice_le_comap_baseChange pK Q n) φ
    (congruenceQuadraticForm_baseChange pK Q n) hφ R trivial skew j hj
    (K := UnitsModPow k n) (E := SecondTwistLattice 𝔈 n)
    (Ev := SecondTwistLattice (𝔈.baseChange pK) n)
    (latticeExtensionOn 𝔈 n h hpow) (secondTwistLatticeExtension (𝔈.baseChange pK) n)
    (unitsModPowMap k K n) (𝔈.secondTwistLatticeBaseChange pK n)
    (𝔈.secondTwistLatticeBaseChange_inl pK n)
    (𝔈.rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap pK n h hpow hv) hκ :)

/-- On the character groups the local–global homomorphism of fundamental extensions is
restriction along the identification of the lattice quotients. -/
theorem fundamentalLocalGlobal_inl (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    𝔈.fundamentalLocalGlobal pK n h hpow R trivial skew j hj hv φ hφ hκ
        ((fundamentalExtension (𝔈.baseChange pK) n hv).inl ψ) =
      (globalFundamentalExtension 𝔈 n h hpow R trivial skew j hj).inl
        (latticeQuotientCharacterBaseChange pK Q n ψ) :=
  ((firstTwistDataOn Q n h hpow).fundamentalLatticeChange_inl
    (firstTwistData (Q.baseChange pK) n hv) (congruenceLatticeBaseChange pK Q n).toLinearMap
    (modifiedCorootLattice_le_comap_baseChange pK Q n) φ
    (congruenceQuadraticForm_baseChange pK Q n) hφ R trivial skew j hj
    (K := UnitsModPow k n) (E := SecondTwistLattice 𝔈 n)
    (Ev := SecondTwistLattice (𝔈.baseChange pK) n)
    (latticeExtensionOn 𝔈 n h hpow) (secondTwistLatticeExtension (𝔈.baseChange pK) n)
    (unitsModPowMap k K n) (𝔈.secondTwistLatticeBaseChange pK n)
    (𝔈.secondTwistLatticeBaseChange_inl pK n)
    (𝔈.rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap pK n h hpow hv) hκ ψ :).trans
    (congrArg (globalFundamentalExtension 𝔈 n h hpow R trivial skew j hj).inl
      (characterMap_baseChange pK Q n h hpow hv ψ))

/-- The local–global homomorphism of fundamental extensions covers `a ↦ [φ a]`. -/
theorem fundamentalLocalGlobal_rightHom (z : Fundamental (𝔈.baseChange pK) n hv) :
    (globalFundamentalExtension 𝔈 n h hpow R trivial skew j hj).rightHom
        (𝔈.fundamentalLocalGlobal pK n h hpow R trivial skew j hj hv φ hφ hκ z) =
      QuotientGroup.mk' R (φ ((fundamentalExtension (𝔈.baseChange pK) n hv).rightHom z)) :=
  ((firstTwistDataOn Q n h hpow).fundamentalLatticeChange_rightHom
    (firstTwistData (Q.baseChange pK) n hv) (congruenceLatticeBaseChange pK Q n).toLinearMap
    (modifiedCorootLattice_le_comap_baseChange pK Q n) φ
    (congruenceQuadraticForm_baseChange pK Q n) hφ R trivial skew j hj
    (K := UnitsModPow k n) (E := SecondTwistLattice 𝔈 n)
    (Ev := SecondTwistLattice (𝔈.baseChange pK) n)
    (latticeExtensionOn 𝔈 n h hpow) (secondTwistLatticeExtension (𝔈.baseChange pK) n)
    (unitsModPowMap k K n) (𝔈.secondTwistLatticeBaseChange pK n)
    (𝔈.secondTwistLatticeBaseChange_inl pK n)
    (𝔈.rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap pK n h hpow hv) hκ z :)

section LGroup

variable {H : Type x} [Group H] {Hv : Type*} [Group Hv] {W : Type y} [Group W]
  {Wv : Type*} [Group Wv]
  (ζ : LatticeQuotientCharacter Q n →* Subgroup.center H)
  (ζv : LatticeQuotientCharacter (Q.baseChange pK) n →* Subgroup.center Hv)
  (θ : Hv →* H)
  (hθ : ∀ ψ, θ (ζv ψ : Hv) = (ζ (latticeQuotientCharacterBaseChange pK Q n ψ) : H))
  (ρ : W →* A ⧸ R) (ρv : Wv →* UnitsModPow K n) (τ : Wv →* W)
  (hρ : ∀ w, ρ (τ w) = QuotientGroup.mk' R (φ (ρv w)))

include hθ in
/-- The compatibility of `θ` with the pushouts, stated with the character map of the first-twist
data. -/
theorem characterMap_compatible_baseChange (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    θ (ζv ψ : Hv) =
      (ζ ((firstTwistDataOn Q n h hpow).characterMap (firstTwistData (Q.baseChange pK) n hv)
        (congruenceLatticeBaseChange pK Q n).toLinearMap
        (modifiedCorootLattice_le_comap_baseChange pK Q n) ψ) : H) := by
  rw [characterMap_baseChange]
  exact hθ ψ

/-- The homomorphism from the L-group extension of the base-changed lattice datum over `W_v`,
with kernel `H_v`, to the global L-group extension of the lattice datum over `W`, with kernel
`H`, induced by `θ : H_v → H` compatible with the pushouts and by `τ : W_v → W` with
`ρ ∘ τ = [φ ∘ ρ_v]`. -/
def lGroupLocalGlobal :
    LGroup (𝔈.baseChange pK) n hv ζv ρv →* GlobalLGroup 𝔈 n h hpow R trivial skew j hj ζ ρ :=
  ((firstTwistDataOn Q n h hpow).lGroupLatticeChange
    (firstTwistData (Q.baseChange pK) n hv) (congruenceLatticeBaseChange pK Q n).toLinearMap
    (modifiedCorootLattice_le_comap_baseChange pK Q n) φ
    (congruenceQuadraticForm_baseChange pK Q n) hφ R trivial skew j hj
    (K := UnitsModPow k n) (E := SecondTwistLattice 𝔈 n)
    (Ev := SecondTwistLattice (𝔈.baseChange pK) n)
    (latticeExtensionOn 𝔈 n h hpow) (secondTwistLatticeExtension (𝔈.baseChange pK) n)
    (unitsModPowMap k K n) (𝔈.secondTwistLatticeBaseChange pK n)
    (𝔈.secondTwistLatticeBaseChange_inl pK n)
    (𝔈.rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap pK n h hpow hv) hκ
    ζ ζv θ (characterMap_compatible_baseChange pK n h hpow hv ζ ζv θ hθ) ρ ρv τ hρ :)

/-- On the kernels the local–global homomorphism of L-group extensions is `θ`. -/
theorem lGroupLocalGlobal_inl (c : Hv) :
    𝔈.lGroupLocalGlobal pK n h hpow R trivial skew j hj hv φ hφ hκ ζ ζv θ hθ ρ ρv τ hρ
        ((lGroupExtension (𝔈.baseChange pK) n hv ζv ρv).inl c) =
      (globalLGroupExtension 𝔈 n h hpow R trivial skew j hj ζ ρ).inl (θ c) :=
  ((firstTwistDataOn Q n h hpow).lGroupLatticeChange_inl
    (firstTwistData (Q.baseChange pK) n hv) (congruenceLatticeBaseChange pK Q n).toLinearMap
    (modifiedCorootLattice_le_comap_baseChange pK Q n) φ
    (congruenceQuadraticForm_baseChange pK Q n) hφ R trivial skew j hj
    (K := UnitsModPow k n) (E := SecondTwistLattice 𝔈 n)
    (Ev := SecondTwistLattice (𝔈.baseChange pK) n)
    (latticeExtensionOn 𝔈 n h hpow) (secondTwistLatticeExtension (𝔈.baseChange pK) n)
    (unitsModPowMap k K n) (𝔈.secondTwistLatticeBaseChange pK n)
    (𝔈.secondTwistLatticeBaseChange_inl pK n)
    (𝔈.rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap pK n h hpow hv) hκ
    ζ ζv θ (characterMap_compatible_baseChange pK n h hpow hv ζ ζv θ hθ) ρ ρv τ hρ c :)

/-- The local–global homomorphism of L-group extensions covers `τ : W_v → W`. -/
theorem lGroupLocalGlobal_rightHom (z : LGroup (𝔈.baseChange pK) n hv ζv ρv) :
    (globalLGroupExtension 𝔈 n h hpow R trivial skew j hj ζ ρ).rightHom
        (𝔈.lGroupLocalGlobal pK n h hpow R trivial skew j hj hv φ hφ hκ ζ ζv θ hθ ρ ρv τ hρ z) =
      τ ((lGroupExtension (𝔈.baseChange pK) n hv ζv ρv).rightHom z) :=
  rfl

/-- The local–global homomorphism of L-group extensions carries the canonical splitting over the
kernel of `ρ_v` to the canonical splitting over the kernel of `ρ`. -/
theorem lGroupLocalGlobal_kerSplitting (w' : ρv.ker) :
    𝔈.lGroupLocalGlobal pK n h hpow R trivial skew j hj hv φ hφ hκ ζ ζv θ hθ ρ ρv τ hρ
        (lGroupKerSplitting (𝔈.baseChange pK) n hv ζv ρv w') =
      globalLGroupKerSplitting 𝔈 n h hpow R trivial skew j hj ζ ρ
        ⟨τ w', pullbackMap_mem_ker ρv ρ τ ((QuotientGroup.mk' R).comp φ) hρ w'⟩ :=
  ((firstTwistDataOn Q n h hpow).lGroupLatticeChange_kerSplitting
    (firstTwistData (Q.baseChange pK) n hv) (congruenceLatticeBaseChange pK Q n).toLinearMap
    (modifiedCorootLattice_le_comap_baseChange pK Q n) φ
    (congruenceQuadraticForm_baseChange pK Q n) hφ R trivial skew j hj
    (K := UnitsModPow k n) (E := SecondTwistLattice 𝔈 n)
    (Ev := SecondTwistLattice (𝔈.baseChange pK) n)
    (latticeExtensionOn 𝔈 n h hpow) (secondTwistLatticeExtension (𝔈.baseChange pK) n)
    (unitsModPowMap k K n) (𝔈.secondTwistLatticeBaseChange pK n)
    (𝔈.secondTwistLatticeBaseChange_inl pK n)
    (𝔈.rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap pK n h hpow hv) hκ
    ζ ζv θ (characterMap_compatible_baseChange pK n h hpow hv ζ ζv θ hθ) ρ ρv τ hρ w' :)

end LGroup

end LatticeDatum

end BaseChange

section NumberField

open scoped CategoryTheory.MonObj

attribute [local instance high] idelesModPowCommGroup

variable {K : Type} [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ) (v : NumberFieldPlace K)

omit [NeZero n] in
/-- The map `Kˣ/Kˣⁿ → K_vˣ/K_vˣⁿ` through the idèles is the map induced by `K → K_v`. -/
theorem principalPlaceModPow_eq_unitsModPowMap :
    principalPlaceModPow (n := n) v = unitsModPowMap K (placeCompletion K v) n :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun a =>
    (principalPlaceModPow_mk v a).trans (unitsModPowMap_mk K (placeCompletion K v) n a).symm)

/-- The idelic Hilbert pairing, composed with `ε`, of two classes supported at `v` is the local
Hilbert pairing at `v` composed with `ε`. -/
theorem ideleComplexHilbertPairing_singlePlace (a b : UnitsModPow (placeCompletion K v) n) :
    ideleComplexHilbertPairing K n hζ ε (singlePlaceIdeleModPow v a)
        (singlePlaceIdeleModPow v b) =
      placeComplexHilbertPairing K n hζ ε v a b :=
  DFunLike.congr_fun
    (DFunLike.congr_fun (ideleComplexHilbertPairing_comp_singlePlace K n hζ ε v) a) b

/-- The idelic Hilbert pairing, composed with `ε`, of a principal class and a class supported at
`v` is the local Hilbert pairing at `v` of the image of the principal class in `K_vˣ/K_vˣⁿ`. -/
theorem ideleComplexHilbertPairing_principal_singlePlace (b : UnitsModPow K n)
    (a : UnitsModPow (placeCompletion K v) n) :
    ideleComplexHilbertPairing K n hζ ε (principalIdeleModPow b) (singlePlaceIdeleModPow v a) =
      placeComplexHilbertPairing K n hζ ε v (unitsModPowMap K (placeCompletion K v) n b) a := by
  rw [← principalPlaceModPow_eq_unitsModPowMap]
  change ε (ideleHilbertPairingModPow hζ (principalIdeleModPow b) (singlePlaceIdeleModPow v a)) =
    ε (placeHilbertPairingModPow hζ v (principalPlaceModPow v b) a)
  rw [ideleHilbertPairingModPow_principal_singlePlace]

variable {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)
  (pK : p.BaseChange (placeCompletion K v))

/-- The homomorphism from the fundamental extension of the base change of the lattice datum to
the completion `K_v`, formed with the local Hilbert pairing at `v`, to the global fundamental
extension of the lattice datum over the number field `K`. -/
def numberFieldFundamentalLocalGlobal :
    Fundamental (𝔈.baseChange pK) n (placeComplexHilbertPairing K n hζ ε v) →*
      NumberFieldGlobalFundamental 𝔈 n hζ ε :=
  (𝔈.fundamentalLocalGlobal pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (placeComplexHilbertPairing K n hζ ε v) (singlePlaceIdeleModPow v)
    (ideleComplexHilbertPairing_singlePlace n hζ ε v)
    (ideleComplexHilbertPairing_principal_singlePlace n hζ ε v) :)

/-- On the character groups the homomorphism is restriction along the identification of the
lattice quotients. -/
theorem numberFieldFundamentalLocalGlobal_inl
    (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    numberFieldFundamentalLocalGlobal n hζ ε v 𝔈 pK
        ((fundamentalExtension (𝔈.baseChange pK) n (placeComplexHilbertPairing K n hζ ε v)).inl
          ψ) =
      (numberFieldGlobalFundamentalExtension 𝔈 n hζ ε).inl
        (latticeQuotientCharacterBaseChange pK Q n ψ) :=
  (𝔈.fundamentalLocalGlobal_inl pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (placeComplexHilbertPairing K n hζ ε v) (singlePlaceIdeleModPow v)
    (ideleComplexHilbertPairing_singlePlace n hζ ε v)
    (ideleComplexHilbertPairing_principal_singlePlace n hζ ε v) ψ :)

/-- The homomorphism covers the map `K_vˣ/K_vˣⁿ → 𝔸ˣ/Kˣ𝔸ˣⁿ` given by the inclusion at `v`. -/
theorem numberFieldFundamentalLocalGlobal_rightHom
    (z : Fundamental (𝔈.baseChange pK) n (placeComplexHilbertPairing K n hζ ε v)) :
    (numberFieldGlobalFundamentalExtension 𝔈 n hζ ε).rightHom
        (numberFieldFundamentalLocalGlobal n hζ ε v 𝔈 pK z) =
      QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
        (singlePlaceIdeleModPow v
          ((fundamentalExtension (𝔈.baseChange pK) n
            (placeComplexHilbertPairing K n hζ ε v)).rightHom z)) :=
  (𝔈.fundamentalLocalGlobal_rightHom pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (placeComplexHilbertPairing K n hζ ε v) (singlePlaceIdeleModPow v)
    (ideleComplexHilbertPairing_singlePlace n hζ ε v)
    (ideleComplexHilbertPairing_principal_singlePlace n hζ ε v) z :)

section LGroup

variable {Hv : Type*} [Group Hv] {W : Type y} [Group W] {Wv : Type*} [Group Wv]
  (ζv : LatticeQuotientCharacter (Q.baseChange pK) n →* Subgroup.center Hv)
  (θ : Hv →* DualGroupPoints Q n)
  (hθ : ∀ ψ, θ (ζv ψ : Hv) =
    (dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ) : DualGroupPoints Q n))
  (ρ : W →* IdelesModPrincipalPow K n) (ρv : Wv →* UnitsModPow (placeCompletion K v) n)
  (τ : Wv →* W)
  (hρ : ∀ w, ρ (τ w) =
    QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
      (singlePlaceIdeleModPow v (ρv w)))

/-- The homomorphism from the L-group extension over `W_v` of the base change of the lattice
datum to `K_v`, formed with the local Hilbert pairing at `v`, a homomorphism `ζ_v` from the
character group into the centre of a group `H_v` and `ρ_v : W_v → K_vˣ/K_vˣⁿ`, to the global
L-group extension over `W` of Gan–Gao §13.2, for a homomorphism `θ : H_v → G∨(ℂ)` compatible with
the pushouts and a homomorphism `τ : W_v → W` with `ρ ∘ τ` equal to `ρ_v` followed by the
inclusion at `v`. -/
def numberFieldLGroupLocalGlobal :
    LGroup (𝔈.baseChange pK) n (placeComplexHilbertPairing K n hζ ε v) ζv ρv →*
      NumberFieldGlobalLGroup 𝔈 n hζ ε ρ :=
  (𝔈.lGroupLocalGlobal pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (placeComplexHilbertPairing K n hζ ε v) (singlePlaceIdeleModPow v)
    (ideleComplexHilbertPairing_singlePlace n hζ ε v)
    (ideleComplexHilbertPairing_principal_singlePlace n hζ ε v)
    (dualCentreCharacter Q n) ζv θ hθ ρ ρv τ hρ :)

/-- On the kernels the homomorphism is `θ`. -/
theorem numberFieldLGroupLocalGlobal_inl (c : Hv) :
    numberFieldLGroupLocalGlobal n hζ ε v 𝔈 pK ζv θ hθ ρ ρv τ hρ
        ((lGroupExtension (𝔈.baseChange pK) n (placeComplexHilbertPairing K n hζ ε v) ζv
          ρv).inl c) =
      (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).inl (θ c) :=
  (𝔈.lGroupLocalGlobal_inl pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (placeComplexHilbertPairing K n hζ ε v) (singlePlaceIdeleModPow v)
    (ideleComplexHilbertPairing_singlePlace n hζ ε v)
    (ideleComplexHilbertPairing_principal_singlePlace n hζ ε v)
    (dualCentreCharacter Q n) ζv θ hθ ρ ρv τ hρ c :)

/-- The homomorphism covers `τ : W_v → W`. -/
theorem numberFieldLGroupLocalGlobal_rightHom
    (z : LGroup (𝔈.baseChange pK) n (placeComplexHilbertPairing K n hζ ε v) ζv ρv) :
    (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).rightHom
        (numberFieldLGroupLocalGlobal n hζ ε v 𝔈 pK ζv θ hθ ρ ρv τ hρ z) =
      τ ((lGroupExtension (𝔈.baseChange pK) n (placeComplexHilbertPairing K n hζ ε v) ζv
        ρv).rightHom z) :=
  rfl

end LGroup

end NumberField

end Langlands.Covering.BrylinskiDeligne
