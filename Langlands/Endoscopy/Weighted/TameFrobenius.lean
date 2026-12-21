import Langlands.Endoscopy.Weighted.TameKummerField
import Langlands.Endoscopy.Weighted.ArithmeticTorusHelpers
import Langlands.Ngo.Counting.LocalFrobeniusProof

/-! # An arithmetic Frobenius fixing the chosen tame roots -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon IsLocalRing Ngo.Counting ProfiniteCohomology
open LocalGalois ValuativeRel

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Arithmetic Frobenius of a finite field raises to the power `q`. -/
theorem arithmeticFrobenius_apply (K : Type*) [Field K] [Finite K] (x : AlgebraicClosure K) :
    Galois.FiniteField.arithmetic K (AlgebraicClosure K) x = x ^ Nat.card K := by
  let := Fintype.ofFinite K
  change FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K) x = _
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Fintype.card_eq_nat_card]

/-- The inverse of a `Ẑ`-generator is a `Ẑ`-generator. -/
theorem isZHatGenerator_inv {G : Type*} [Group G] [TopologicalSpace G] {σ : G}
    (h : IsZHatGenerator σ) : IsZHatGenerator σ⁻¹ where
  dense := by
    unfold IsTopologicalGenerator
    rw [Subgroup.zpowers_inv]
    exact h.dense
  exists_hom n hn := by
    obtain ⟨φ, hker, hφ⟩ := h.exists_hom n hn
    refine ⟨invMonoidHom.comp φ, ?_, ?_⟩
    · have hk : (invMonoidHom.comp φ).ker = φ.ker := by
        ext g
        simp [MonoidHom.mem_ker]
      rw [hk]
      exact hker
    · simp [hφ]

section Field

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F

private local instance tameFrobNormedField : NontriviallyNormedField F := localNormedField F
private local instance tameFrobUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
private local instance tameFrobComplete : CompleteSpace F := localNormedField_complete F

/-- The arithmetic Frobenius condition, read on the residue field of the separable closure. -/
theorem absoluteResidueHom_eq_arithmetic_iff (g : Gal(Ω/F)) :
    SepClosed.absoluteResidueHom F Ω g = Galois.FiniteField.arithmeticFrobenius 𝓀[F] ↔
      ∀ x : ResidueField (extensionIntegers F Ω), residueHom F Ω g x = x ^ Nat.card 𝓀[F] := by
  let e := SepClosed.residueClosureEquiv F Ω
  constructor
  · intro h x
    apply e.injective
    have h' := congrArg (fun γ : Gal(AlgebraicClosure 𝓀[F]/𝓀[F]) => γ (e x)) h
    change e (residueHom F Ω g (e.symm (e x))) =
      Galois.FiniteField.arithmetic 𝓀[F] (AlgebraicClosure 𝓀[F]) (e x) at h'
    rw [e.symm_apply_apply, arithmeticFrobenius_apply] at h'
    rw [h', map_pow]
  · intro h
    apply AlgEquiv.ext
    intro w
    change e (residueHom F Ω g (e.symm w)) =
      Galois.FiniteField.arithmetic 𝓀[F] (AlgebraicClosure 𝓀[F]) w
    rw [h, map_pow, e.apply_symm_apply, arithmeticFrobenius_apply]

/-- An arithmetic Frobenius lift satisfies the density and cyclic-quotient conditions. -/
theorem isFrobeniusLift_of_arithmetic (Fr : Gal(Ω/F))
    (hFr : SepClosed.absoluteResidueHom F Ω Fr = Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    IsFrobeniusLift (separableInertia F) Fr := by
  have hdeg : Weil.Local.SepClosed.localResidueDegree F Ω Fr =
      (Weil.frobenius (Multiplicative.ofAdd (1 : ℤ)))⁻¹ := by
    change Galois.FiniteField.profiniteEquivalence 𝓀[F] (SepClosed.absoluteResidueHom F Ω Fr) = _
    rw [hFr, Galois.FiniteField.profiniteEquivalence_arithmetic, ofAdd_neg, map_inv]
  exact isFrobeniusLift_of_degree _ (Weil.Local.SepClosed.localResidueDegree F Ω)
    (Weil.Local.SepClosed.localResidueDegree_isOpenMap F Ω)
    (Weil.Local.SepClosed.localResidueDegree_ker F Ω) Fr
    (by rw [hdeg]; exact isZHatGenerator_inv isZHatGenerator_frobenius_one)

end Field

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F

private local instance tameFrobNormedField' : NontriviallyNormedField F := localNormedField F
private local instance tameFrobUltrametric' : IsUltrametricDist F := localNormedField_ultrametric F
private local instance tameFrobComplete' : CompleteSpace F := localNormedField_complete F

/-- The residue action is arithmetic Frobenius of `k̄/k` exactly when the residue action on the
residue field of the separable closure raises to the power `q`. -/
theorem TameFrame.residueAut_eq_arithmetic_iff (B : TameFrame A) (g : Gal(Ω/F)) :
    B.residueAut g = Galois.FiniteField.arithmeticFrobenius k ↔
      ∀ x : ResidueField (extensionIntegers F Ω), residueHom F Ω g x = x ^ Nat.card k := by
  let e := B.extensionIntegersResidue
  constructor
  · intro h x
    apply e.injective
    have h' := congrArg (fun γ : Gal(AlgebraicClosure k/k) => γ (e x)) h
    change e (residueHom F Ω g (e.symm (e x))) =
      Galois.FiniteField.arithmetic k (AlgebraicClosure k) (e x) at h'
    rw [e.symm_apply_apply, arithmeticFrobenius_apply] at h'
    rw [h', map_pow]
  · intro h
    apply AlgEquiv.ext
    intro w
    change e (residueHom F Ω g (e.symm w)) =
      Galois.FiniteField.arithmetic k (AlgebraicClosure k) w
    rw [h, map_pow, e.apply_symm_apply, arithmeticFrobenius_apply]

/-- The residue field of `F` has the cardinality of `k`. -/
theorem FieldFrame.card_residueField (A : FieldFrame k F) : Nat.card 𝓀[F] = Nat.card k :=
  A.card

/-- The two arithmetic Frobenius conditions agree. -/
theorem TameFrame.residueAut_eq_arithmetic_iff_absolute (B : TameFrame A) (g : Gal(Ω/F)) :
    B.residueAut g = Galois.FiniteField.arithmeticFrobenius k ↔
      SepClosed.absoluteResidueHom F Ω g = Galois.FiniteField.arithmeticFrobenius 𝓀[F] := by
  rw [B.residueAut_eq_arithmetic_iff, absoluteResidueHom_eq_arithmetic_iff,
    A.card_residueField]

/-- The tame operator of an arithmetic Frobenius fixing every chosen root. -/
def frobeniusOperator (k : Type v) [Field k] [Finite k] : TameOperator k :=
  ⟨Galois.FiniteField.arithmeticFrobenius k, 1⟩

/-- An automorphism realizing the Frobenius operator is an arithmetic Frobenius lift and fixes
every chosen root. -/
theorem TameFrame.frobenius_of_realizes (B : TameFrame A) {σ : Gal(B.tameField/F)}
    (hσ : (frobeniusOperator k).Realizes B σ) {g : Gal(Ω/F)}
    (hg : ∀ x : B.tameField, ((σ x : B.tameField) : Ω) = g x) :
    SepClosed.absoluteResidueHom F Ω g = Galois.FiniteField.arithmeticFrobenius 𝓀[F] ∧
      B.residueAut g = Galois.FiniteField.arithmeticFrobenius k ∧
      ∀ e, g (B.root e) = B.root e := by
  obtain ⟨h₁, h₂⟩ := (B.realizes_iff _ σ g hg).mp hσ
  refine ⟨(B.residueAut_eq_arithmetic_iff_absolute g).mp h₁, h₁, fun e => ?_⟩
  have hr : B.galRootRatio g e = 1 := by
    apply B.eq_of_residue_eq (e := e) (B.galRootRatio_pow g e) (one_pow _)
    rw [h₂ e, map_one, map_one]
    rfl
  rw [B.apply_root_eq_mul g e, hr]
  simp

/-- There is an arithmetic Frobenius lift fixing every chosen root. -/
theorem TameFrame.exists_frobenius (B : TameFrame A) :
    ∃ Fr : Gal(Ω/F),
      SepClosed.absoluteResidueHom F Ω Fr = Galois.FiniteField.arithmeticFrobenius 𝓀[F] ∧
      B.residueAut Fr = Galois.FiniteField.arithmeticFrobenius k ∧
      ∀ e, Fr (B.root e) = B.root e := by
  obtain ⟨σ, hσ⟩ := B.exists_realizes (frobeniusOperator k)
  have := B.normal_tameField
  exact ⟨σ.liftNormal Ω, B.frobenius_of_realizes hσ
    (fun x => (AlgEquiv.liftNormal_commutes σ Ω x).symm)⟩

end Langlands.Endoscopy.Weighted
