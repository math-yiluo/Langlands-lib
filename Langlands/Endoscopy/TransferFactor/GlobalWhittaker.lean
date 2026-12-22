import Langlands.Endoscopy.TransferFactor.GlobalProduct
import Langlands.Endoscopy.TransferFactor.Whittaker
import Langlands.HarmonicAnalysis.Basic

/-! # The global Whittaker normalization for quasi-split groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

open Langlands.Stabilization.Elliptic Langlands.HarmonicAnalysis Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Local

variable {M K : Type} [Field M] [Field K] [Algebra M K] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [IsSepClosure M K]
    {V : Type} [Group V] [TopologicalSpace V] {L : TwistedMatrixLGroup V}
    {aL : V → ComplexGL L.n} (D : EndoscopicDatum L aL)
    {G H : GroupScheme (Spec (CommRingCat.of M))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (q : V →* Gal(K/M)) (a₀ : AlgebraicFundamentalGroup.Choice M G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData M K a₀.cover)
    (dG : GaloisPinningData M K G) (dH : GaloisPinningData M K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily M K V) (art : Subgroup V → V → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : V → ComplexGL L.n)
    (v : AbsoluteValue M ℝ)
    (γH : Lie.AffinePoints H M) (δ : Lie.AffinePoints G M)

/-- A value of a Whittaker normalized local function, with its rational part
`A` and the pairing `z` before inversion, computed with the same choices. -/
def HasWhittakerPieces (ε A : ℂ) (z : ℂˣ) (value : ℂ) : Prop :=
  ∃ (Δ : Lie.AffinePoints H M → Lie.AffinePoints G M → ℂ) (c : QuasiSplitChoice M K L G H),
    IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ ∧
    IsStronglyRegularPoint M K δ ∧
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH δ c ∧
    A = deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ∧
    z⁻¹ = deltaIIIOne M K (choiceWithTorus a₀ c.inclusion c.isMaximal) δ c.image c.sT ∧
    value = Δ γH δ

theorem whittaker_of_pieces {ε A : ℂ} {z : ℂˣ} {value : ℂ}
    (h : HasWhittakerPieces D q a₀ dsc dG dH ℓ pair art jH s₀ sH v γH δ ε A z value) :
    value = ε * (A / (z : ℂ)) := by
  obtain ⟨Δ, c, hn, hr, hc, rfl, hz, rfl⟩ := h
  rw [hn γH δ c hr hc, deltaZero, ← hz, deltaQuasiSplitPart, Units.val_inv_eq_inv_val,
    div_eq_mul_inv]
  ac_rfl

end Local

universe u

variable {F : Type} [Field F] [NumberField F]

/-- Local Artin root numbers on complexified character lattices of tori,
indexed by the global additive character and the place. -/
abbrev TorusRootNumbers (F : Type) [Field F] [NumberField F] :=
  CommGroupScheme (Spec (CommRingCat.of F)) → UnitaryAdditiveCharacter (Adeles F) →
    Places F → ℂˣ

/-- The product law for Artin root numbers of rational representations,
restricted to the character lattices of tori. -/
def HasArtinProduct (ε : TorusRootNumbers F) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T).toGrp →
    ∀ ψ : UnitaryAdditiveCharacter (Adeles F), (∀ x : F, ψ (Langlands.Global.diagonal F x) = 1) →
      HasFiniteProduct (ε T ψ) 1

variable {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type u} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (p : LiftedTwist F G G) [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom]
    (E : TransferData F G H W Wv)

/-- A global splitting and a nontrivial additive character of the adeles
trivial on the field, in the quasi-split presentation with trivial lift. -/
structure WhittakerData where
  trivial : ∀ σ, p.u σ = 1
  diagonal_eq : ∀ t, p.twistedPoint (diagonal F G t) =
    geometricDiagonal F G (GaloisPoint.extend F (AlgebraicClosure F) G t)
  rational : IsRationalSplitting E.dG ∧ IsRationalSplitting E.dH
  s : GaloisPinningData F (AlgebraicClosure F) p.cover
  splitting : IsRationalSplitting s
  ψ : UnitaryAdditiveCharacter (Adeles F)
  onField : ∀ x : F, ψ (Langlands.Global.diagonal F x) = 1

variable {p E}

/-- The KS §5.3 virtual character module is `X*(T_G) - X*(T_H)` in
standard endoscopy. Use the quotient in this order. -/
def WhittakerData.epsilon (d : WhittakerData p E) (ε : TorusRootNumbers F) (v : Places F) : ℂˣ :=
  ε E.dG.torus d.ψ v / ε E.dH.torus d.ψ v

/-- The splitting producing the first term is the one in the global datum. -/
def WhittakerData.usesSplitting (d : WhittakerData p E) {i γH δ} (a : PairData p E i γH δ) : Prop :=
  ∃ (b : splitCharacters F (AlgebraicClosure F) a.c.a.T → (AlgebraicClosure F)ˣ)
    (c : TorusH1 F (AlgebraicClosure F) (p.choice a.c.a).scTorus),
    IsGlobalSplittingInvariant (p.choice a.c.a) d.s b c ∧
    ∀ v, PairsAt (p.choice a.c.a).scTorus i a.κ v
      (localizeTorusH1 (p.choice a.c.a).scTorus v (i v) c) (a.first v)

variable (E)

/-- Finite-place comparison with the quasi-split factor of the localized
datum, normalized as in KS §5.3. -/
def IsFiniteWhittaker (i : Embeddings F) (w : FinitePlace F)
    (γH : Lie.AffinePoints H F) (δ : AdelicGroupPoints F G)
    (ε A : ℂ) (z : ℂˣ) (value : ℂ) : Prop :=
  let v : Places F := .inr w
  let M := Completion F v
  letI : ValuativeRel M := finiteVal w
  letI : IsNonarchimedeanLocalField M := finiteLocal w
  letI : CharZero M := finiteChar w
  let K := AlgebraicClosure M
  let J := atGroup G v
  let I := atGroup H v
  let V := Wv v
  ∃ (_ : IsAffineHom J.X.hom) (_ : IsAffineHom I.X.hom)
    (_ : LocallyOfFiniteType J.X.hom) (_ : LocallyOfFiniteType I.X.hom)
    (q : V →* Gal(K/M)) (a₀ : AlgebraicFundamentalGroup.Choice M J)
    (_ : IsAffineHom a₀.cover.X.hom) (_ : LocallyOfFiniteType a₀.cover.X.hom)
    (dsc : GaloisPinningData M K a₀.cover) (dG : GaloisPinningData M K J)
    (dH : GaloisPinningData M K I)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily M K V) (art : Subgroup V → V → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL E.L.n) (s₀ sH : V → ComplexGL E.L.n),
    (∀ t, Langlands.Galois.decompositionMonoidHom M (i v) (q t) = E.q (E.loc v t)) ∧
    HasWhittakerPieces (E.D.localizeStandard v) q a₀ dsc dG dH ℓ pair art jH s₀ sH
      (completionAbs F v) (atPoint H v (diagonal F H γH)) (atPoint G v δ) ε A z value

theorem finite_whittaker_eq {i : Embeddings F} {w : FinitePlace F}
    {γH : Lie.AffinePoints H F} {δ : AdelicGroupPoints F G} {ε A : ℂ} {z : ℂˣ} {value : ℂ}
    (h : IsFiniteWhittaker E i w γH δ ε A z value) : value = ε * (A / (z : ℂ)) := by
  obtain ⟨_, _, _, _, q, a₀, _, _, dsc, dG, dH, ℓ, pair, art, jH, s₀, sH, -, hc⟩ := h
  let : ValuativeRel (Completion F (.inr w)) := finiteVal w
  let : IsNonarchimedeanLocalField (Completion F (.inr w)) := finiteLocal w
  let : CharZero (Completion F (.inr w)) := finiteChar w
  exact whittaker_of_pieces (E.D.localizeStandard (.inr w)) q a₀ dsc dG dH ℓ pair art
    jH s₀ sH _ _ _ hc

variable {E}

/-- Global presentations on the image locus, with a single-torus pairing.
At infinity the quasi-split formula is specified directly. -/
def IsWhittakerFamily (d : WhittakerData p E) (ε : TorusRootNumbers F)
    (γH : Lie.AffinePoints H F) (Δ : ∀ v, PlaceGroupPoints F G v → ℂ) : Prop :=
  ∃ i : Embeddings F, ∀ δ, IsAdelicImage p E γH δ →
    ∃ (a : PairData p E i γH δ) (x : ∀ v, PlaceH1 (p.choice a.c.a).scTorus v)
      (z : Places F → ℂˣ),
      d.usesSplitting a ∧ IsAssembled (p.choice a.c.a).scTorus i a.y x ∧
      (∀ v, PairsAt (p.choice a.c.a).scTorus i a.κ v (x v) (z v)) ∧
      (∀ w : FinitePlace F, let v : Places F := .inr w
        IsFiniteWhittaker E i w γH δ (d.epsilon ε v) (a.part v) (z v)
          (Δ v (AdelicGroupPoints.atPlace F G v δ))) ∧
      ∀ w : InfinitePlace F, let v : Places F := .inl w
        Δ v (AdelicGroupPoints.atPlace F G v δ) = (d.epsilon ε v : ℂ) * (a.part v / (z v : ℂ))

end Langlands.Endoscopy.TransferFactor.Global
