import Langlands.Endoscopy.TransferFactor.InvariantQuotient
import Langlands.Endoscopy.TransferFactor.Relative

/-! # The relative transfer factor for an inner form (Langlands–Shelstad §3.4, §3.7)

Let `G'` be an inner form of the quasi-split group `G`, with inner twist `ψ : G' → G` given on
`K`-points, and let `u(σ) ∈ G_sc(K)` satisfy `ψ σ(ψ)⁻¹ = Int u(σ)`. For two pairs
`(γ_H, γ_G)`, `(γ̄_H, γ̄_G)` with `γ_G, γ̄_G ∈ G'(F)`, Langlands–Shelstad (3.4) attach to
`h ψ(γ_G) h⁻¹ = γ`, `h̄ ψ(γ̄_G) h̄⁻¹ = γ̄` (`h, h̄ ∈ G_sc(K)`) the cochains `v(σ) = h u(σ) σ(h)⁻¹`
in `T_sc` and `v̄(σ) = h̄ u(σ) σ(h̄)⁻¹` in `T̄_sc`, and the class `inv(γ_H, γ_G; γ̄_H, γ̄_G)` of
`σ ↦ (v(σ)⁻¹, v̄(σ))` in `H¹(F, U)`, where `U = (T_sc × T̄_sc)/{(z⁻¹, z) : z ∈ Z_sc}`
(`IsInvariantQuotient`). Its pairing with the element `s_U` of the dual of `U` is
`Δ_III₁(γ_H, γ_G; γ̄_H, γ̄_G)`, and the relative factor is (3.7)
`Δ(γ_H, γ_G; γ̄_H, γ̄_G) = (Δ_I Δ_II Δ_III₂ Δ_IV)(γ_H, γ) / (Δ_I Δ_II Δ_III₂ Δ_IV)(γ̄_H, γ̄) ·
Δ_III₁(γ_H, γ_G; γ̄_H, γ̄_G)`, the first four terms computed in `G`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Invariant

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G G' : GroupScheme (Spec (CommRingCat.of F))} (a₀ : AlgebraicFundamentalGroup.Choice F G)

/-- `u : Aut(K/F) → G_sc(K)` realizes the inner twist `ψ : G'(K) ≃ G(K)` (Langlands–Shelstad
§3.4): `ψ σ(ψ)⁻¹ = Int u(σ)` on `G(K)`, where `σ(ψ) = σ ∘ ψ ∘ σ⁻¹` and `u(σ)` acts through
`G_sc(K) → G(K)`. -/
def IsInnerTwistCochain
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (x : affinePoints G (CommAlgCat.of F K)),
    ψ (σ • ψ.symm (σ⁻¹ • x)) = coverPoints F K a₀ (u σ) * x * (coverPoints F K a₀ (u σ))⁻¹

variable {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
  (left : (choiceWithTorus a₀ i hi).scTorus ⟶ U) (right : (choiceWithTorus a₀ i' hi').scTorus ⟶ U)

/-- A cocycle `z` of `Aut(K/F)` in `U(K)` represents `inv(γ_H, γ_G; γ̄_H, γ̄_G)` of
Langlands–Shelstad (3.4), for `γ_G, γ̄_G ∈ G'(F)` and the points `γ ∈ T(F)`, `γ̄ ∈ T̄(F)` (the
images of `γ_H`, `γ̄_H`): there are `h, h̄ ∈ G_sc(K)` with `h ψ(γ_G) h⁻¹ = γ` and
`h̄ ψ(γ̄_G) h̄⁻¹ = γ̄` in `G(K)`, and `z(σ)` is the image of `(v(σ)⁻¹, v̄(σ))` under
`left × right`, where `v(σ) = h u(σ) σ(h)⁻¹ ∈ T_sc(K)` and `v̄(σ) = h̄ u(σ) σ(h̄)⁻¹ ∈ T̄_sc(K)`. -/
def IsRelativeInvariantCocycle
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
    (γG γG' : affinePoints G' (CommAlgCat.of F F))
    (γT : affinePoints T.toGrp (CommAlgCat.of F F)) (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K))) :
    Prop :=
  ∃ (h h' : affinePoints a₀.cover (CommAlgCat.of F K))
    (x : (K ≃ₐ[F] K) →
      affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K))
    (x' : (K ≃ₐ[F] K) →
      affinePoints (choiceWithTorus a₀ i' hi').scTorus.toGrp (CommAlgCat.of F K)),
    coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ h)⁻¹ =
        affinePointsTarget T.toGrp i (CommAlgCat.of F K) (GaloisPoint.extend F K T.toGrp γT) ∧
      coverPoints F K a₀ h' * ψ (GaloisPoint.extend F K G' γG') * (coverPoints F K a₀ h')⁻¹ =
        affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) (GaloisPoint.extend F K T'.toGrp γT') ∧
      ∀ σ : K ≃ₐ[F] K,
        scTorusPoints F K (choiceWithTorus a₀ i hi) (x σ) = h * u σ * (σ • h)⁻¹ ∧
        scTorusPoints F K (choiceWithTorus a₀ i' hi') (x' σ) = h' * u σ * (σ • h')⁻¹ ∧
        z.val σ =
          (affinePointsTarget _ (CommGroupScheme.groupHom left) (CommAlgCat.of F K) (x σ))⁻¹ *
            affinePointsTarget _ (CommGroupScheme.groupHom right) (CommAlgCat.of F K) (x' σ)

/-- `c ∈ H¹(F, U)` is `inv(γ_H, γ_G; γ̄_H, γ̄_G)` of Langlands–Shelstad (3.4): the class of a
locally constant cocycle satisfying `IsRelativeInvariantCocycle`. -/
def IsRelativeInvariantClass
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
    (γG γG' : affinePoints G' (CommAlgCat.of F F))
    (γT : affinePoints T.toGrp (CommAlgCat.of F F)) (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (c : TorusH1 F K U) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val),
    IsRelativeInvariantCocycle F K a₀ i hi i' hi' left right ψ u γG γG' γT γT' z ∧
      lcClass z hz = c

end Invariant

section DualElement

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  {T T' TH TH' U : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
  (iH : TH.toGrp ⟶ H) (iH' : TH'.toGrp ⟶ H) (f : TH ⟶ T) (f' : TH' ⟶ T')
  (left : (choiceWithTorus a₀ i hi).scTorus ⟶ U) (right : (choiceWithTorus a₀ i' hi').scTorus ⟶ U)

/-- `κ ∈ Û = Hom(X_*(U_K), ℂ^×)` is the element `s_U` of Langlands–Shelstad (3.4) attached to
`s_T ∈ T̂` and `s̄_T ∈ \hat{T̄}`, the images of `s` under the admissible embeddings
`f : T_H → T`, `f̄ : T̄_H → T̄`. There are conjugating isomorphisms `e`, `ē` of the torus of the
splitting `dG` onto `T_K`, `T̄_K` (and `e_H`, `ē_H` for `H`) exhibiting `f`, `f̄` as admissible;
`φ = ē ∘ e⁻¹ : T_K → T̄_K` restricts to `φ_sc` on `T_sc`; and
* `κ` restricts along `left : T_sc → U` to the image of `s_T` in the dual of `T_sc`, and along
  `right : T̄_sc → U` to the image of `s̄_T`;
* `κ` is trivial on the cocharacters of the subtorus `{left(t)⁻¹ right(φ_sc(t))}` of `U`, the
  image of `T_sc / Z_sc`: on every `m` with `n m = right(φ_sc ν) - left(ν)` for some `n ≠ 0`.

The second condition expresses that `s_U` is the image of a pair `(s̃_T, s̃_T̄)` coming from one
element `s̃` of the simply connected cover, which the first condition alone does not fix. -/
def IsSUElement (sT : Multiplicative ((choiceWithTorus a₀ i hi).lattice K) →* ℂˣ)
    (sT' : Multiplicative ((choiceWithTorus a₀ i' hi').lattice K) →* ℂˣ)
    (κ : Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
      →* ℂˣ) : Prop :=
  ∃ (h h' : affinePoints G (CommAlgCat.of F K))
    (e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (hH hH' : affinePoints H (CommAlgCat.of F K))
    (eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH)
    (eH' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH')
    (φ : (choiceWithTorus a₀ i hi).scLattice K →+ (choiceWithTorus a₀ i' hi').scLattice K),
    IsConjugatingIso dG i h e ∧ IsConjugatingIso dG i' h' e' ∧
      IsConjugatingIso dH iH hH eH ∧ IsConjugatingIso dH iH' hH' eH' ∧
      (∀ y : cocharacterLattice dH.toSplitPinning.torus,
        y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = ℓ y ≫ e.hom) ∧
      (∀ y : cocharacterLattice dH.toSplitPinning.torus,
        y ≫ eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f' = ℓ y ≫ e'.hom) ∧
      (∀ ν, (choiceWithTorus a₀ i' hi').corootMap K (φ ν) =
        (choiceWithTorus a₀ i hi).corootMap K ν ≫ e.inv ≫ e'.hom) ∧
      (∀ ν, κ (Multiplicative.ofAdd
          (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map left)) =
        sT (Multiplicative.ofAdd ((choiceWithTorus a₀ i hi).corootMap K ν))) ∧
      (∀ ν', κ (Multiplicative.ofAdd
          (ν' ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right)) =
        sT' (Multiplicative.ofAdd ((choiceWithTorus a₀ i' hi').corootMap K ν'))) ∧
      ∀ (m : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
        (ν : (choiceWithTorus a₀ i hi).scLattice K) (n : ℤ), n ≠ 0 →
        n • m = φ ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right -
          ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map left →
        κ (Multiplicative.ofAdd m) = 1

end DualElement

section Pairing

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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

/-- `v = Δ_III₁(γ_H, γ_G; γ̄_H, γ̄_G) = ⟨inv(γ_H, γ_G; γ̄_H, γ̄_G), s_U⟩` (Langlands–Shelstad
(3.4)): the Tate–Nakayama pairing (`HasTorusValue`) of a class `inv ∈ H¹(F, U)`
(`IsRelativeInvariantClass`) with an `Aut(K/F)`-fixed `s_U ∈ Û` (`IsSUElement`). -/
def IsDeltaIIIOneRelValue (v : ℂˣ) : Prop :=
  ∃ (c : TorusH1 F K U) (κ : fixedDual (torusAction F K U)),
    IsRelativeInvariantClass F K a₀ i hi i' hi' left right ψ u γG γG' γT γT' c ∧
      IsSUElement a₀ dG dH ℓ i hi i' hi' iH iH' f f' left right sT sT' κ.val ∧
      HasTorusValue F K U κ c v

/-- `Δ_III₁(γ_H, γ_G; γ̄_H, γ̄_G)`: the value of `IsDeltaIIIOneRelValue` when one exists, and `1`
otherwise. -/
def deltaIIIOneRel : ℂˣ :=
  open Classical in
  if h : ∃ v, IsDeltaIIIOneRelValue a₀ dG dH ℓ i hi i' hi' iH iH' f f' left right ψ u γG γG' γT γT'
      sT sT' v then h.choose
  else 1

end Pairing

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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

/-- The image `γ ∈ G(F)` of the point `γ = f(δ_H) ∈ T(F)` of the choices `c`. -/
def QuasiSplitChoice.imageInG (c : QuasiSplitChoice F K L G H) :
    affinePoints G (CommAlgCat.of F F) :=
  affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F F) c.image

/-- The product `Δ_I Δ_II Δ_III₂ Δ_IV` (Langlands–Shelstad (3.7)) of the terms computed in the
quasi-split group `G` for the choices `c`; for an inner form these terms depend only on `γ_H`
and the choices, not on `γ_G`. -/
def deltaQuasiSplitPart (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ) *
    deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
    (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) *
    (deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point : ℂ)

/-- The choices `c`, `c'` for the pairs `(γ_H, γ_G)`, `(γ̄_H, γ̄_G)` with `γ_G, γ̄_G` in the inner
form `G'`, together with the torus `U` and its maps `left`, `right`, are admissible
(Langlands–Shelstad §3.4, §3.7): `u` realizes the inner twist `ψ`; `U` is the quotient
`(T_sc × T̄_sc)/Z_sc` (`IsInvariantQuotient`); `c` and `c'` are admissible choices in `G` for
`γ_H` and `γ̄_H` at the points `γ = f(δ_H)`, `γ̄ = f̄(δ̄_H)` of `G(F)`; and
`Δ_III₁(γ_H, γ_G; γ̄_H, γ̄_G)` has a value (which includes that `ψ(γ_G)`, `ψ(γ̄_G)` are
`G_sc(K)`-conjugate to `γ`, `γ̄`). -/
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

/-- `r` is the relative factor `Δ(γ_H, γ_G; γ̄_H, γ̄_G)` of Langlands–Shelstad (3.7) for `γ_G`,
`γ̄_G` in the inner form `G'`, for some admissible choices: the ratio of the products
`Δ_I Δ_II Δ_III₂ Δ_IV` for the two pairs, times `Δ_III₁(γ_H, γ_G; γ̄_H, γ̄_G)`. -/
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

end Langlands.Endoscopy.TransferFactor
