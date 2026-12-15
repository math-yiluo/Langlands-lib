import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection

/-! # Rational polarized isogenies of virtual Harris objects -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

namespace VirtualDatum

variable {X Y Z : VirtualDatum C P v r}

/-- An identification up to isogeny with a given rational form on a virtual object.
The form on the target can differ from its specified polarization. -/
def MarkedBy (X Y : VirtualDatum C P v r) (ν : Hom0 Y.abelian (Y.dualWitness.dual P)) : Prop :=
  ∃ (f : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian) (q : ℚˣ),
    X.Intertwines Y f.hom ∧
    X.dualWitness.rationalPullback P Y.dualWitness f.hom ν = (q : ℚ) • X.polarization

/-- Rational isogeny preserving the algebra action, Frobenius and the polarization line. -/
def Isogenous (X Y : VirtualDatum C P v r) : Prop := X.MarkedBy Y Y.polarization

theorem Intertwines.comp {f : Hom0 X.abelian Y.abelian} {g : Hom0 Y.abelian Z.abelian}
    (hf : X.Intertwines Y f) (hg : Y.Intertwines Z g) :
    X.Intertwines Z (comp0 _ _ _ f g) := by
  constructor
  · rw [← comp0_assoc, hf.1, comp0_assoc, hg.1, comp0_assoc]
  · intro a
    rw [← comp0_assoc, hf.2 a, comp0_assoc, hg.2 a, comp0_assoc]

theorem Intertwines.inv {f : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian}
    (hf : X.Intertwines Y f.hom) : Y.Intertwines X f.inv := by
  have hinv : ∀ (x : Hom0 X.abelian X.abelian) (y : Hom0 Y.abelian Y.abelian),
      comp0 _ _ _ x f.hom = comp0 _ _ _ f.hom y → comp0 _ _ _ y f.inv = comp0 _ _ _ f.inv x := by
    intro x y he
    have h₁ : comp0 _ _ _ f.inv f.hom = id0 Y.abelian := f.inv_hom_id
    have h₂ : comp0 _ _ _ f.hom f.inv = id0 X.abelian := f.hom_inv_id
    have h₃ := congrArg (fun a => comp0 _ _ _ (comp0 _ _ _ f.inv a) f.inv) he
    dsimp only at h₃
    rw [← comp0_assoc, ← comp0_assoc, comp0_assoc _ f.hom, h₂, comp0_id0,
      h₁, id0_comp0] at h₃
    exact h₃.symm
  exact ⟨hinv _ _ hf.1, fun a => hinv _ _ (hf.2 a)⟩

@[refl] theorem Isogenous.refl (X : VirtualDatum C P v r) : Isogenous X X := by
  refine ⟨Iso.refl _, 1, ?_, ?_⟩
  · change X.Intertwines X (id0 X.abelian)
    simp only [Intertwines, comp0_id0, id0_comp0, forall_const, and_self]
  · change X.dualWitness.rationalPullback P X.dualWitness (id0 X.abelian) X.polarization = _
    rw [DualWitness.rationalPullback_id, Units.val_one, one_smul]

theorem Isogenous.trans_markedBy (hxy : X.Isogenous Y) {ν : Hom0 Z.abelian (Z.dualWitness.dual P)}
    (hyz : Y.MarkedBy Z ν) : X.MarkedBy Z ν := by
  obtain ⟨f, q, hf, hq⟩ := hxy
  obtain ⟨g, s, hg, hs⟩ := hyz
  refine ⟨f.trans g, s * q, hf.comp hg, ?_⟩
  change X.dualWitness.rationalPullback P Z.dualWitness (comp0 _ _ _ f.hom g.hom) ν = _
  rw [DualWitness.rationalPullback_comp, hs, DualWitness.rationalPullback_smul, hq,
    smul_smul, Units.val_mul]

theorem Isogenous.trans (hxy : X.Isogenous Y) (hyz : Y.Isogenous Z) : X.Isogenous Z :=
  hxy.trans_markedBy hyz

theorem MarkedBy.isogenous {ν : Hom0 Z.abelian (Z.dualWitness.dual P)}
    (hx : X.MarkedBy Z ν) (hy : Y.MarkedBy Z ν) : X.Isogenous Y := by
  obtain ⟨f, q, hf, hq⟩ := hx
  obtain ⟨g, s, hg, hs⟩ := hy
  have hi := DualWitness.rationalPullback_inverse_multiple P Y.dualWitness Z.dualWitness
    g s Y.polarization ν hs
  refine ⟨f.trans g.symm, s⁻¹ * q, hf.comp (Intertwines.inv (f := g) hg), ?_⟩
  change X.dualWitness.rationalPullback P Y.dualWitness (comp0 _ _ _ f.hom g.inv) Y.polarization = _
  rw [DualWitness.rationalPullback_comp, hi, DualWitness.rationalPullback_smul, hq,
    smul_smul, Units.val_mul]

theorem Isogenous.symm (hxy : X.Isogenous Y) : Y.Isogenous X :=
  MarkedBy.isogenous (Z := Y) (ν := Y.polarization) (Isogenous.refl Y) hxy

def isogenySetoid : Setoid (VirtualDatum C P v r) where
  r := Isogenous
  iseqv := ⟨Isogenous.refl, Isogenous.symm, Isogenous.trans⟩

end VirtualDatum

open KottwitzLocal
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {U : FrobeniusExtension.{0} p r} {t : KottwitzTriple D p U.field.Carrier}
  {Z : VirtualReference C P v r hAway t.rational} {b : VirtualChange (D := D) t.rational}
  {X Y : VirtualDatum C P v r}

/-- The realizations of a given rational change, if inhabited, form one isogeny class. -/
theorem VirtualReference.ChangedBy.iff_isogenous (hY : Z.ChangedBy U t b Y) :
    Z.ChangedBy U t b X ↔ X.Isogenous Y := by
  let ν := Z.X.changeForm (Z.ρ b.val.val)
  change Y.MarkedBy Z.X ν at hY
  change X.MarkedBy Z.X ν ↔ _
  exact ⟨fun hX => hX.isogenous hY, fun e => e.trans_markedBy hY⟩

end Langlands.Shimura.PEL.KottwitzPointCount
