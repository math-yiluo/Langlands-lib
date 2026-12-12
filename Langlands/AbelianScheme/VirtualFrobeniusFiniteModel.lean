import Langlands.AbelianScheme.FiniteFieldFrobeniusCenter
import Langlands.AbelianScheme.FiniteFieldModel
import Langlands.AbelianScheme.IteratedRelativeFrobenius

/-! # Virtual Frobenius and a central genuine Frobenius power -/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u w v

namespace Langlands.AbelianScheme

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)
local notation "incl" => CoefficientExtension.inclusion (PrimeLocalIntegers p)
local notation "baseMap" K:max L:max => Spec.map (CommRingCat.ofHom (algebraMap K L))

section Transport

variable {S : Scheme.{u}} (φ : S ⟶ S) (hS : (p : Γ(S, ⊤)) = 0) (m : ℕ)
variable (hφ : φ = S.iterateFrobenius Fact.out hS m)

private def transportVirtualTwistIso {A B : AbelianScheme S} (i : A ≅ B)
    (v : loc ((baseChange φ).obj A) ≅ loc A) :
    loc ((baseChange φ).obj B) ≅ loc B := by
  let I : loc A ≅ loc B := (incl).mapIso i
  let J : loc ((baseChange φ).obj A) ≅ loc ((baseChange φ).obj B) :=
    (primeToPBaseChange p φ).mapIso I
  exact (J.symm.trans v).trans I

private theorem conj_comp_under_iso {C : Type w} [Category.{v} C]
    {A B A' B' : C} (I : A ≅ B) (J : A' ≅ B')
    (rA : A ⟶ A') (rB : B ⟶ B') (f : A' ⟶ A) (h : I.inv ≫ rA = rB ≫ J.inv) :
    I.conj (End.of (rA ≫ f)) = End.of (rB ≫ (J.inv ≫ f) ≫ I.hom) := by
  apply End.ext
  rw [Iso.conj_apply_asHom]
  change I.inv ≫ (rA ≫ f) ≫ I.hom = rB ≫ (J.inv ≫ f) ≫ I.hom
  calc
    _ = I.inv ≫ rA ≫ f ≫ I.hom :=
      congrArg (fun z => I.inv ≫ z) (Category.assoc rA f I.hom)
    _ = (I.inv ≫ rA) ≫ f ≫ I.hom := (Category.assoc _ _ _).symm
    _ = (rB ≫ J.inv) ≫ f ≫ I.hom := congrArg (fun z => z ≫ f ≫ I.hom) h
    _ = rB ≫ J.inv ≫ f ≫ I.hom := Category.assoc _ _ _
    _ = _ := congrArg (fun z => rB ≫ z) (Category.assoc J.inv f I.hom).symm

private theorem virtualFrobeniusP_transport {A B : AbelianScheme S} (i : A ≅ B)
    (v : loc ((baseChange φ).obj A) ≅ loc A) :
    ((incl).mapIso i).conj (virtualFrobeniusP φ hS m hφ v) =
      virtualFrobeniusP φ hS m hφ (transportVirtualTwistIso φ i v) := by
  let rA := homToHomP p (relativeFrobenius Fact.out hS m hφ A)
  let rB := homToHomP p (relativeFrobenius Fact.out hS m hφ B)
  let I : loc A ≅ loc B := (incl).mapIso i
  let J : loc ((baseChange φ).obj A) ≅ loc ((baseChange φ).obj B) :=
    (primeToPBaseChange p φ).mapIso I
  have h : I.inv ≫ rA = rB ≫ J.inv := by
    change compP p B A ((baseChange φ).obj A) I.inv rA =
      compP p B ((baseChange φ).obj B) ((baseChange φ).obj A) rB
        (baseChangeHomP p φ (A := B) (B := A) I.inv)
    exact relativeFrobenius_naturalityP Fact.out hS m hφ p (A := B) (B := A) I.inv
  have hl : virtualFrobeniusP φ hS m hφ v = End.of (rA ≫ v.hom) := rfl
  have hr : virtualFrobeniusP φ hS m hφ (transportVirtualTwistIso φ i v) =
      End.of (rB ≫ (J.inv ≫ v.hom) ≫ I.hom) := rfl
  exact (congrArg I.conj hl).trans ((conj_comp_under_iso I J rA rB v.hom h).trans hr.symm)

end Transport

variable {k : Type u} [Field k]

variable (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
    (hS : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0) (m : ℕ)

section Model

variable {F : Type u} [Field F] [Finite F] [Algebra F k]

/-- In the prime-local category a power of the given endomorphism factors
as a central genuine Frobenius power followed by a prime-local automorphism. -/
def HasCentralGenuinePowerFactor (A : AbelianScheme (Spec (.of F)))
    (x : EndP p ((baseChange (baseMap F k)).obj A)) : Prop :=
  let X := (baseChange (baseMap F k)).obj A
  let π := baseChangedFieldFrobenius (L := k) A
  ∃ (n d : ℕ), 0 < n ∧ 0 < d ∧
    ∃ c : loc X ≅ loc X,
      x ^ n = End.of c.hom * endToEndP p X (π ^ d) ∧
        (endToEnd0 X π) ^ d ∈ Subalgebra.center ℚ (End0 X)

theorem hasCentralGenuinePowerFactor_virtualFrobeniusP [Algebra.IsAlgebraic F k]
    (hφ : φ = Scheme.iterateFrobenius (Spec (CommRingCat.of k)) Fact.out hS m)
    (A : AbelianScheme (Spec (.of F)))
    (v : loc ((baseChange φ).obj ((baseChange (baseMap F k)).obj A)) ≅
      loc ((baseChange (baseMap F k)).obj A)) (hm : 0 < m) (hpF : ringChar F = p) :
    HasCentralGenuinePowerFactor (p := p) (k := k) A (virtualFrobeniusP φ hS m hφ v) := by
  let a := Nat.log (ringChar F) (Nat.card F)
  have hcard : Nat.card F = p ^ a := by
    rw [← hpF]
    exact FiniteField.ringChar_pow_log_card.symm
  have ha : 0 < a := by
    by_contra h
    rw [show a = 0 by omega, pow_zero] at hcard
    exact (Finite.one_lt_card (α := F)).ne' hcard
  obtain ⟨s, hs, hc⟩ := hasCentralFieldFrobeniusPower (k := k) A
  let n := a * s
  let d := s * m
  have hexp : a * d = m * n := by dsimp [n, d]; ring
  obtain ⟨c, h⟩ := exists_virtualFrobeniusP_pow_factor φ hS m hφ
    (baseMap F k) A v n d a hpF hcard hexp
  refine ⟨n, d, Nat.mul_pos ha hs, Nat.mul_pos hs hm, c, ?_, ?_⟩
  · refine h.trans ?_
    exact congrArg (fun z => End.of c.hom * endToEndP p ((baseChange (baseMap F k)).obj A) (End.of z))
      (baseChangedFieldFrobenius_pow_asHom (L := k) A d).symm
  · change (endToEnd0 _ (baseChangedFieldFrobenius A)) ^ (s * m) ∈ _
    rw [pow_mul]
    exact Subalgebra.pow_mem _ hc _

end Model

section Descent

variable {F : Type u} [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]

/-- A virtual Frobenius over an algebraic extension of a finite field
admits a finite model on which it is compared to a central genuine
Frobenius power. -/
theorem exists_virtualFrobeniusP_finiteModel [CharP k p]
    (hφ : φ = Scheme.iterateFrobenius (Spec (CommRingCat.of k)) Fact.out hS m)
    (A : AbelianScheme (Spec (CommRingCat.of k)))
    (v : loc ((baseChange φ).obj A) ≅ loc A) (hm : 0 < m) :
    ∃ (L : IntermediateField F k) (hL : Finite L)
      (A₀ : AbelianScheme (Spec (.of L)))
      (i : A ≅ (baseChange (baseMap L k)).obj A₀),
      let _ : Finite L := hL
      HasCentralGenuinePowerFactor (p := p) (k := k) A₀
        (((incl).mapIso i).conj (virtualFrobeniusP φ hS m hφ v)) := by
  obtain ⟨L, hL, _, A₀, ⟨i⟩⟩ := exists_finiteFieldModel F A ∅
  let _ : Finite L := hL
  let _ : CharP L p := (Algebra.charP_iff L k p).mpr inferInstance
  let _ : Algebra.IsAlgebraic L k := Algebra.IsAlgebraic.tower_top (K := F) L
  refine ⟨L, hL, A₀, i, ?_⟩
  rw [virtualFrobeniusP_transport φ hS m hφ i v]
  exact hasCentralGenuinePowerFactor_virtualFrobeniusP φ hS m hφ A₀
    (transportVirtualTwistIso φ i v) hm (ringChar.eq L p)

end Descent

end Langlands.AbelianScheme
