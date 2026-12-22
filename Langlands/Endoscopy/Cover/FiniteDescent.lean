import Langlands.Endoscopy.Cover.ChiDataComparison
import Langlands.Endoscopy.TransferFactor.DeltaIIITwo
import Langlands.Endoscopy.TransferFactor.Relative
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Finite Galois descent of χ-data embeddings

Transport of the χ-data embeddings of Langlands–Shelstad §2.6 along an identification of the
character and cocharacter lattices of a torus over two fields of coefficients, with the Weil
group acting through two Galois groups. The main case is a torus `T` over `F` split by a finite
Galois extension `E/F` inside a larger extension `K` (a separable closure): the lattices of `T_E`
and `T_K` are identified by extension of scalars, and the Weil group acts on them through
`Gal(E/F)` and through `Aut(K/F)`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open TransferFactor Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.LocalDuality Multiplicative

universe u v v' w w' x y

section Transport

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {Γ' : Type v'} [Group Γ']
  (q : W →* Γ) (q' : W →* Γ')
  {ι : Type w} {X X' : Type x} [AddCommGroup X] [AddCommGroup X']
  {Y Y' : Type y} [AddCommGroup Y] [AddCommGroup Y']
  (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y)
  (ρX' : Representation ℤ Γ' X') (ρY' : Representation ℤ Γ' Y')
  (P : RootPairing ι ℤ X Y) (P' : RootPairing ι ℤ X' Y') (eX : X ≃+ X') (eY : Y ≃+ Y')

/-- The isomorphisms `eX : X ≃ X'` and `eY : Y ≃ Y'` of character and cocharacter lattices
intertwine the actions of `W` through `q` and `q'`, preserve the pairings, and carry the roots
and coroots of `P` to those of `P'` with the same index. -/
structure IsPairingTransport : Prop where
  actX : ∀ w a, eX (ρX (q w) a) = ρX' (q' w) (eX a)
  actY : ∀ w a, eY (ρY (q w) a) = ρY' (q' w) (eY a)
  pairing : ∀ a b, P'.toLinearMap (eX a) (eY b) = P.toLinearMap a b
  root : ∀ i, P'.root i = eX (P.root i)
  coroot : ∀ i, P'.coroot i = eY (P.coroot i)

/-- The isomorphism `t ↦ t ∘ eY⁻¹` of dual tori `Hom(Y, ℂˣ) → Hom(Y', ℂˣ)` attached to an
isomorphism `eY : Y ≃ Y'` of cocharacter lattices. -/
def dualTransport (eY : Y ≃+ Y') : (Multiplicative Y →* ℂˣ) →* (Multiplicative Y' →* ℂˣ) where
  toFun t := t.comp eY.symm.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

end Transport

/-- Transport of the χ-data embeddings of LS §2.6 along an identification of lattices
(`IsPairingTransport`) with bases of the same support, χ-data with `χ'_{eX α} = χ_α` on the
stabilizer `W_{+α}` of every character `α`, and dual tori with `j' ∘ dualTransport = j`. The matrix part `c` is not
changed: `s₀` is a Γ-splitting for the first data if and only if for the second, and `c` is the
matrix part of a χ-data embedding for the first data if and only if for the second. -/
def ChiEmbeddingTransportStatement : Prop :=
  ∀ (W : Type u) [Group W] (Γ : Type v) [Group Γ] (Γ' : Type v') [Group Γ']
    (q : W →* Γ) (q' : W →* Γ') (ι : Type w) [Fintype ι]
    (X X' : Type x) [AddCommGroup X] [AddCommGroup X'] (Y Y' : Type y) [AddCommGroup Y]
    [AddCommGroup Y'] (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y)
    (ρX' : Representation ℤ Γ' X') (ρY' : Representation ℤ Γ' Y')
    (P : RootPairing ι ℤ X Y) (P' : RootPairing ι ℤ X' Y') (eX : X ≃+ X') (eY : Y ≃+ Y'),
    IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY →
    ∀ (b : P.Base) (b' : P'.Base), b'.support = b.support →
    ∀ (n : ℕ) (grp : Subgroup (ComplexGL n × W)) (χ : X → W → ℂˣ) (χ' : X' → W → ℂˣ),
      (∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w) →
    ∀ (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
      (j' : (Multiplicative Y' →* ℂˣ) →* ComplexGL n),
      (∀ t, j' (dualTransport eY t) = j t) →
    ∀ (xs : ι → Multiplicative ℂ →* ComplexGL n) (s₀ : W → ComplexGL n),
      (IsDualSplitting grp P b j xs s₀ ↔ IsDualSplitting grp P' b' j' xs s₀) ∧
      ∀ c : W → ComplexGL n, IsChiEmbedding grp P b ρX ρY q χ j xs s₀ c ↔
        IsChiEmbedding grp P' b' ρX' ρY' q' χ' j' xs s₀ c

/-- Transport of the cocycle `a` of LS §3.5 (`IsDeltaIIITwoCocycle`) along an identification of
lattices carrying both the root pairing `P` of `G` and the root pairing `PH` of `H` (on the same
lattices), with bases of the same supports, χ-data with `χ'_{eX α} = χ_α` on the stabilizer
`W_{+α}` of every character `α`, and dual tori with `j' ∘ dualTransport = j`. The sections `s₀`, `sH`
and the root homomorphisms are unchanged, and the cocycle is transported by `dualTransport`. -/
def DeltaIIITwoCocycleTransportStatement : Prop :=
  ∀ (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL)
    (Γ : Type v) [Group Γ] (Γ' : Type v') [Group Γ'] (q : W →* Γ) (q' : W →* Γ')
    (ι : Type w) [Fintype ι] (ιH : Type w') [Fintype ιH]
    (X X' : Type x) [AddCommGroup X] [AddCommGroup X'] (Y Y' : Type y) [AddCommGroup Y]
    [AddCommGroup Y'] (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y)
    (ρX' : Representation ℤ Γ' X') (ρY' : Representation ℤ Γ' Y')
    (P : RootPairing ι ℤ X Y) (P' : RootPairing ι ℤ X' Y')
    (PH : RootPairing ιH ℤ X Y) (PH' : RootPairing ιH ℤ X' Y') (eX : X ≃+ X') (eY : Y ≃+ Y'),
    IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY →
    IsPairingTransport q q' ρX ρY ρX' ρY' PH PH' eX eY →
    ∀ (b : P.Base) (b' : P'.Base) (bH : PH.Base) (bH' : PH'.Base),
      b'.support = b.support → bH'.support = bH.support →
    ∀ (χ : X → W → ℂˣ) (χ' : X' → W → ℂˣ),
      (∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w) →
    ∀ (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
      (j' : (Multiplicative Y' →* ℂˣ) →* ComplexGL L.n), (∀ t, j' (dualTransport eY t) = j t) →
    ∀ (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
      (s₀ sH : W → ComplexGL L.n) (a : W → Multiplicative Y →* ℂˣ),
      (IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH a ↔
        IsDeltaIIITwoCocycle D P' b' PH' bH' ρX' ρY' q' χ' j' x xH s₀ sH
          (fun w => dualTransport eY (a w))) ∧
      (TransferFactor.IsDualCocycle q ρY a ↔
        TransferFactor.IsDualCocycle q' ρY' (fun w => dualTransport eY (a w))) ∧
      ∀ w t, dualTransport eY (TransferFactor.dualAct q ρY w t) =
        TransferFactor.dualAct q' ρY' w (dualTransport eY t)

section Finite

variable (F E K : Type u) [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [Algebra E K] [IsScalarTower F E K]

/-- Extension of scalars `X^*(T_E) → X^*(T_K)` of characters along `E ⊆ K`. -/
def characterExtension (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    splitCharacters F E T → splitCharacters F K T :=
  StarActionFiniteStage.towerCharacterOf (algebraBaseMap F E) (algebraBaseMap E K) T
    (algebraBaseMap F K) (Lie.algebraBaseMap_tower (k := F) (K := E) (L := K))

/-- The action of `W` on the normal subextension `E` through `q : W → Aut(K/F)`: the Weil action
on the finite quotient `Gal(E/F)`. -/
def finiteWeilMap [Normal F E] {W : Type w} [Group W] (q : W →* (K ≃ₐ[F] K)) :
    W →* (E ≃ₐ[F] E) :=
  (AlgEquiv.restrictNormalHom E).comp q

/-- The restriction `χ_E(α, x) = χ(α_K, x)` of χ-data over `K` (functions on `K^×`) to functions
on `E^×` attached to characters of `T_E`. -/
def chiRestriction (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : splitCharacters F K T → Kˣ → ℂˣ) : splitCharacters F E T → Eˣ → ℂˣ :=
  fun α x => χ (characterExtension F E K T α) (Units.map (algebraMap E K : E →* K) x)

/-- `artE` is an `E`-valued form of `art` on the stabilizers `W_{+α}` of the characters
`α ∈ R`. -/
def IsArtinRestriction {W : Type w} [Group W] (q : W →* (K ≃ₐ[F] K)) {X : Type x}
    [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X)
    (art : Subgroup W → W → Kˣ) (artE : Subgroup W → W → Eˣ) : Prop :=
  ∀ α ∈ R, ∀ w ∈ plusStabilizer q ρ α,
    algebraMap E K (artE (plusStabilizer q ρ α) w : E) = (art (plusStabilizer q ρ α) w : K)

end Finite

/-- The pullback `X^*(T_E) → X^*(T_{H,E})` of characters along a homomorphism `f : T_H → T` of
tori over `F`. -/
def characterPullback (F E : Type u) [Field F] [Field E] [Algebra F E]
    {T TH : CommGroupScheme (Spec (CommRingCat.of F))} (f : TH ⟶ T)
    (α : splitCharacters F E T) : splitCharacters F E TH :=
  (CommGroupScheme.baseChange (algebraBaseMap F E)).map f ≫ α

/-- Finite Galois descent of the lattices, root data, χ-data and `a`-data of a torus `T` over
`F` split by a finite Galois extension `E ⊆ K`, with `K/F` Galois. Extension of scalars gives
isomorphisms `eX`, `eY` of character and cocharacter lattices of `T_E` and `T_K`, preserving the
pairing and intertwining the action of `σ ∈ Aut(K/F)` with that of its restriction to `E`. For a
maximal torus `i : T → G` of a connected reductive group: the roots correspond; every root
datum of `(G_K, T_K)` comes from one of `(G_E, T_E)` with the same index, reducedness and bases;
χ-data over `K` are exactly those whose restriction to `E` is χ-data over `E`; and `a`-data over
`K` take values in `E` at the roots. -/
def FiniteSplittingDescentStatement : Prop :=
  ∀ (F E K : Type u) [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] [FiniteDimensional F E] [IsGalois F E] [IsGalois F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
    ∃ (eX : splitCharacters F E T ≃+ splitCharacters F K T)
      (eY : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T) ≃+
        cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)),
      ⇑eX = characterExtension F E K T ∧ ⇑eY = cocharacterLattice.towerExtension F E K T ∧
      (∀ a b, latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) (eX a) (eY b) =
        latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T) a b) ∧
      (∀ (σ : K ≃ₐ[F] K) a,
        eX (characterLattice.galoisRepresentation F E T (σ.restrictNormal E) a) =
          characterLattice.galoisRepresentation F K T σ (eX a)) ∧
      (∀ (σ : K ≃ₐ[F] K) a,
        eY (cocharacterLattice.galoisRepresentation F E T (σ.restrictNormal E) a) =
          cocharacterLattice.galoisRepresentation F K T σ (eY a)) ∧
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        [LocallyOfFiniteType G.X.hom] (i : T.toGrp ⟶ G),
        IsConnectedReductive G → IsMaximalTorus i →
        (∀ α, α ∈ rootFinset E i ↔ eX α ∈ rootFinset K i) ∧
        (∀ (ι : Type v) (PK : SplitPairing F K T ι), IsSplitPairingOf i PK →
          ∃ PE : SplitPairing F E T ι, IsSplitPairingOf i PE ∧
            (∀ {W : Type w} [Group W] (q : W →* (K ≃ₐ[F] K)),
              IsPairingTransport (finiteWeilMap F E K q) q
                (characterLattice.galoisRepresentation F E T)
                (cocharacterLattice.galoisRepresentation F E T)
                (characterLattice.galoisRepresentation F K T)
                (cocharacterLattice.galoisRepresentation F K T) PE PK eX eY) ∧
            (PE.IsReduced ↔ PK.IsReduced) ∧
            ∀ b : PK.Base, ∃ bE : PE.Base, bE.support = b.support) ∧
        (∀ χ : splitCharacters F K T → Kˣ → ℂˣ,
          IsChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E i)
              (chiRestriction F E K T χ) ↔
            IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ) ∧
        ∀ aK : splitCharacters F K T → Kˣ,
          IsADatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) aK →
          ∃ aE : splitCharacters F E T → Eˣ,
            IsADatum (characterLattice.galoisRepresentation F E T) (rootFinset E i) aE ∧
            ∀ α ∈ rootFinset E i, algebraMap E K (aE α : E) = (aK (eX α) : K)

/-- Compatibility of the finite descent with enlarging the splitting field: for
`F ⊆ E ⊆ E' ⊆ K`, extension of scalars of characters and cocharacters, restriction of χ-data and
the Weil action on the finite quotients are transitive. -/
def FiniteFieldChangeStatement : Prop :=
  ∀ (F E E' K : Type u) [Field F] [Field E] [Field E'] [Field K] [Algebra F E] [Algebra F E']
    [Algebra F K] [Algebra E E'] [Algebra E K] [Algebra E' K] [IsScalarTower F E E']
    [IsScalarTower F E K] [IsScalarTower F E' K] [IsScalarTower E E' K] [Normal F E]
    [Normal F E'] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    (∀ α, characterExtension F E' K T (characterExtension F E E' T α) =
      characterExtension F E K T α) ∧
    (∀ ν, cocharacterLattice.towerExtension F E' K T (cocharacterLattice.towerExtension F E E' T ν) =
      cocharacterLattice.towerExtension F E K T ν) ∧
    (∀ χ, chiRestriction F E E' T (chiRestriction F E' K T χ) = chiRestriction F E K T χ) ∧
    ∀ (W : Type w) [Group W] (q : W →* (K ≃ₐ[F] K)),
      finiteWeilMap F E E' (finiteWeilMap F E' K q) = finiteWeilMap F E K q

/-- The Weil action on a finite normal quotient is continuous for the Krull topologies when `q`
is, and onto when moreover `q` has dense range: `Gal(E/F)` is discrete, the restriction
`Aut(K/F) → Gal(E/F)` is continuous with open fibres, and it is onto for `K/F` normal. -/
def FiniteWeilMapStatement : Prop :=
  ∀ (F E K : Type u) [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] [FiniteDimensional F E] [Normal F E] [Normal F K]
    (W : Type w) [Group W] [TopologicalSpace W] (q : W →* (K ≃ₐ[F] K)),
    Continuous q →
      Continuous (finiteWeilMap F E K q) ∧
        (DenseRange q → Function.Surjective (finiteWeilMap F E K q))

/-- Two tori over `F` have a common finite Galois splitting field inside a separable closure `K`
of `F`, and a splitting field stays one after enlargement inside `K`. -/
def CommonSplittingFieldStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T T' : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → IsTorus T'.toGrp →
    (∃ E : IntermediateField F K, FiniteDimensional F E ∧ IsGalois F E ∧
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp ∧
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T').toGrp) ∧
    ∀ E E' : IntermediateField F K, E ≤ E' →
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj T).toGrp

/-- Finite Galois descent of the quasi-split choices of LS §3 (`QuasiSplitChoice`, over a
separable closure `K`): for admissible choices `c` and a finite Galois extension `E ⊆ K` of `F`
splitting the torus `T` of `c`, the root data of `G` and `H` (the latter on the lattices of `T`)
come from root data over `E` with bases of the same support, the root datum over `E` is that of
`(G_E, T_E)`, the χ-data and `a`-data restrict to χ-data and `a`-data over `E`, and a function
`a : W → T̂` is the cocycle of `Δ_III₂` (LS §3.5) for `c` exactly when its transport is the
cocycle for the data over `E`: the action of `W` through `Gal(E/F)`, the same Weil-form χ-data at
the roots, the dual torus embedding `j ∘ dualTransport eY`, and the same root homomorphisms and
sections. -/
def QuasiSplitChoiceDescentStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    IsConnectedReductive G →
    ∀ (E : IntermediateField F K) [FiniteDimensional F E] [IsGalois F E],
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj c.torus).toGrp →
    ∃ (eX : splitCharacters F E c.torus ≃+ splitCharacters F K c.torus)
      (eY : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj c.torus) ≃+
        cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))
      (P : SplitPairing F E c.torus (rootFinset K c.inclusion)) (b : P.Base)
      (PH : SplitPairing F E c.torus (rootFinsetFrom K c.inclusion c.inclusionH c.embedding))
      (bH : PH.Base),
      ⇑eX = characterExtension F E K c.torus ∧
      ⇑eY = cocharacterLattice.towerExtension F E K c.torus ∧
      IsPairingTransport (finiteWeilMap F E K q) q
        (characterLattice.galoisRepresentation F E c.torus)
        (cocharacterLattice.galoisRepresentation F E c.torus)
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) P c.rootDatum eX eY ∧
      IsPairingTransport (finiteWeilMap F E K q) q
        (characterLattice.galoisRepresentation F E c.torus)
        (cocharacterLattice.galoisRepresentation F E c.torus)
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) PH c.rootDatumH eX eY ∧
      b.support = c.base.support ∧ bH.support = c.baseH.support ∧
      IsSplitPairingOf c.inclusion P ∧
      IsChiDatum (characterLattice.galoisRepresentation F E c.torus) (rootFinset E c.inclusion)
        (chiRestriction F E K c.torus c.chi) ∧
      (∃ aE : splitCharacters F E c.torus → Eˣ,
        IsADatum (characterLattice.galoisRepresentation F E c.torus) (rootFinset E c.inclusion)
          aE ∧
        ∀ α ∈ rootFinset E c.inclusion, algebraMap E K (aE α : E) = (c.aData (eX α) : K)) ∧
      ∀ a : W → Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ,
        IsDeltaIIITwoCocycle D P b PH bH (characterLattice.galoisRepresentation F E c.torus)
            (cocharacterLattice.galoisRepresentation F E c.torus) (finiteWeilMap F E K q)
            (fun α => c.weilChi (eX α)) (c.dualTorus.comp (dualTransport eY)) c.rootHom
            c.rootHomH s₀ sH (fun w => dualTransport eY.symm (a w)) ↔
          IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
            (characterLattice.galoisRepresentation F K c.torus)
            (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
            c.rootHom c.rootHomH s₀ sH a

end Langlands.Endoscopy.Cover
