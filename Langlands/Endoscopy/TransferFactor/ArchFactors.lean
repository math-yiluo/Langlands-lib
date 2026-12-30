import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.GroupScheme.Torus.WeilCocharacterTransfer

/-! # Transfer factors at an infinite place

The Tate representative of a norm-zero cocharacter takes complex conjugation
to its value at `-1`. The complex absolute value contributes twice the
exponent of the real one in the discriminant term.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

/-- Tate–Nakayama evaluation at an infinite place, using the sign cocycle.
The absolute Galois group of a real field has order two. For a complex field
the norm-zero condition forces the cocharacter to vanish. -/
def HasSignValue (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ) : Prop :=
  ∃ (_ : Fintype (K ≃ₐ[F] K))
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)),
    (∑ σ : K ≃ₐ[F] K, torusAction F K T σ x) = 0 ∧
    κ.val (Multiplicative.ofAdd x) = v ∧
    ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val), lcClass z hz = y ∧
      ∀ σ, z.val σ = if σ = 1 then 1 else
        WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom x) K (-1)

/-- The local degree for the usual modulus at infinity. -/
def placePower (F : Type u) [Field F] : ℕ := if IsAlgClosed F then 2 else 1

section Absolute

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The pairing of the splitting invariant with the restricted dual element, LS (3.2). -/
def IsDeltaIValue {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (v : ℂˣ) : Prop :=
  IsRationalSplitting d ∧
    IsADatum (characterLattice.galoisRepresentation F K a.torus) (rootFinset K a.inclusion)
      aData ∧
    ∃ (aSc : splitCharacters F K a.scTorus → Kˣ) (c : TorusH1 F K a.scTorus)
      (κ : fixedDual (torusAction F K a.scTorus)),
      (∀ α ∈ rootFinset K a.inclusion,
        aSc (characterLattice.precompose
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) α) = aData α) ∧
      IsSplittingInvariant d a.scInclusion aSc c ∧ κ.val = scRestriction F K a sT ∧
      HasSignValue F K a.scTorus κ c v

def deltaI {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ) : ℂˣ :=
  if h : ∃ v, IsDeltaIValue F K a d aData sT v then h.choose else 1

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- The inverse pairing for the invariant of a quasi-split matching pair, LS (3.4). -/
def IsDeltaIIIOneValue (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (v : ℂˣ) : Prop :=
  ∃ (c : TorusH1 F K a.scTorus) (κ : fixedDual (torusAction F K a.scTorus)),
    IsInvariantClass F K a γG γT c ∧ κ.val = scRestriction F K a sT ∧
      HasSignValue F K a.scTorus κ c v⁻¹

def deltaIIIOne (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) : ℂˣ :=
  if h : ∃ v, IsDeltaIIIOneValue F K a γG γT sT v then h.choose else 1

end Absolute

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)

/-- Choices for a matching pair with the two sign pairings at infinity. -/
structure IsQuasiSplitChoice (γH : affinePoints H (CommAlgCat.of F F))
    (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H) : Prop where
  rational : IsRationalSplitting dG ∧ IsRationalSplitting dH
  admissible : IsAdmissibleEmbedding dG dH ℓ c.inclusion c.inclusionH c.embedding
  point : affinePointsTarget c.torusH.toGrp c.inclusionH (CommAlgCat.of F F) c.point = γH
  aDatum : IsADatum (characterLattice.galoisRepresentation F K c.torus) (rootFinset K c.inclusion)
    c.aData
  chiDatum : IsChiDatum (characterLattice.galoisRepresentation F K c.torus)
    (rootFinset K c.inclusion) c.chi
  chi_weilChi : ∀ α ∈ rootFinset K c.inclusion,
    ∀ w ∈ plusStabilizer q (characterLattice.galoisRepresentation F K c.torus) α,
      c.weilChi α w = c.chi α
        (art (plusStabilizer q (characterLattice.galoisRepresentation F K c.torus) α) w)
  rootDatum : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) c.rootDatum
  rootSubpairing : IsRootSubpairing c.rootDatum c.rootDatumH
  rootsH : Set.range c.rootDatumH.root = ↑(rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
  dualTorus_eq : ∃ (hH : affinePoints H (CommAlgCat.of F K))
    (eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH),
    IsConjugatingIso dH c.inclusionH hH eH ∧
      ∀ t, c.dualTorus t = jH (t.comp (cocharacterTransport dH eH c.embedding).toMultiplicative)
  sT : c.dualTorus c.sT = D.s
  deltaI : ∃ v, IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v
  deltaIIIOne : ∃ v, IsDeltaIIIOneValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG
    c.image c.sT v
  deltaIIITwo : ∃ v, IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH
    (characterLattice.galoisRepresentation F K c.torus)
    (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
    (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH v

variable (v : AbsoluteValue F ℝ)

/-- The quasi-split product of the five factors in LS (3.7). -/
def deltaZero (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ) *
    deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
    (deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT : ℂ) *
    (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) *
    ((deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ^ placePower F : ℝ) : ℂ)

/-- The ratio of the two quasi-split products at the indicated pairs. -/
def IsRelativeFactorValue (γH : affinePoints H (CommAlgCat.of F F))
    (γG : affinePoints G (CommAlgCat.of F F)) (γH' : affinePoints H (CommAlgCat.of F F))
    (γG' : affinePoints G (CommAlgCat.of F F)) (r : ℂ) : Prop :=
  ∃ c c' : QuasiSplitChoice F K L G H,
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c ∧
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c' ∧
      r = deltaZero D q a₀ dsc pair s₀ sH v γG c / deltaZero D q a₀ dsc pair s₀ sH v γG' c'

/-- The quasi-split transfer factor relative to the given reference pair. -/
def IsTransferFactorAt (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ)
    (γH' : affinePoints H (CommAlgCat.of F F)) (γG' : affinePoints G (CommAlgCat.of F F)) :
    Prop :=
  ∀ γH γG (c c' : QuasiSplitChoice F K L G H),
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c' →
      Δ γH γG = Δ γH' γG' *
        (deltaZero D q a₀ dsc pair s₀ sH v γG c / deltaZero D q a₀ dsc pair s₀ sH v γG' c')

end Factor

section Pairing

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G G' H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  {T T' TH TH' U : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
  (iH : TH.toGrp ⟶ H) (iH' : TH'.toGrp ⟶ H) (f : TH ⟶ T) (f' : TH' ⟶ T')
  (left : (choiceWithTorus a₀ i hi).scTorus ⟶ U) (right : (choiceWithTorus a₀ i' hi').scTorus ⟶ U)
  (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
  (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
  (γG γG' : affinePoints G' (CommAlgCat.of F F))
  (γT : affinePoints T.toGrp (CommAlgCat.of F F)) (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
  (sT : Multiplicative ((choiceWithTorus a₀ i hi).lattice K) →* ℂˣ)
  (sT' : Multiplicative ((choiceWithTorus a₀ i' hi').lattice K) →* ℂˣ)

/-- The direct sign pairing on the quotient torus for LS (3.4). -/
def IsDeltaIIIOneRelValue (v : ℂˣ) : Prop :=
  ∃ (c : TorusH1 F K U) (κ : fixedDual (torusAction F K U)),
    IsRelativeInvariantClass F K a₀ i hi i' hi' left right ψ u γG γG' γT γT' c ∧
      IsSUElement a₀ dG dH ℓ i hi i' hi' iH iH' f f' left right sT sT' κ.val ∧
      HasSignValue F K U κ c v

def deltaIIIOneRel : ℂˣ :=
  if h : ∃ v, IsDeltaIIIOneRelValue a₀ dG dH ℓ i hi i' hi' iH iH' f f' left right ψ u γG γG' γT γT'
      sT sT' v then h.choose
  else 1

end Pairing

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G G' H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
  (v : AbsoluteValue F ℝ)

/-- The four factors evaluated in the quasi-split form for LS (3.7). -/
def deltaQuasiSplitPart (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ) *
    deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
    (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) *
    ((deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ^ placePower F : ℝ) : ℂ)

structure IsInnerFormChoice
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
    (γH γH' : affinePoints H (CommAlgCat.of F F)) (γG γG' : affinePoints G' (CommAlgCat.of F F))
    (c c' : QuasiSplitChoice F K L G H) {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (left : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ⟶ U)
    (right : (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus ⟶ U) : Prop where
  twist : IsInnerTwistCochain F K a₀ ψ u
  quotient : IsInvariantQuotient F K (choiceWithTorus a₀ c.inclusion c.isMaximal).scInclusion
    (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scInclusion left right
  choice : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c
  choice' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c'
  deltaIIIOne : ∃ v, IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion
    c'.isMaximal c.inclusionH c'.inclusionH c.embedding c'.embedding left right ψ u γG γG'
    c.image c'.image c.sT c'.sT v

def IsInnerFormRelativeFactorValue
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G' (CommAlgCat.of F F))
    (γH' : affinePoints H (CommAlgCat.of F F)) (γG' : affinePoints G' (CommAlgCat.of F F))
    (r : ℂ) : Prop :=
  ∃ (c c' : QuasiSplitChoice F K L G H) (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (left : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ⟶ U)
    (right : (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus ⟶ U),
    IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' left right ∧
      r = deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c /
          deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c' *
        (deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
          c.inclusionH c'.inclusionH c.embedding c'.embedding left right ψ u γG γG' c.image
          c'.image c.sT c'.sT : ℂ)

end Factor

end Langlands.Endoscopy.TransferFactor.Arch
