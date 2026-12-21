import Langlands.Endoscopy.TransferFactor.TitsSection
import Langlands.Endoscopy.TransferFactor.Invariant
import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Torus.WeilCocharacterTransfer
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.GroupScheme.Torus.CocharacterSplitting

/-! # The splitting invariant `λ(T)` and the factor `Δ_I` of Langlands–Shelstad (2.3), (3.2)

For a quasi-split `G` over `F` with an `F`-splitting `(B̄, T̄, {X_α})`, a maximal `F`-torus `T`,
`a`-data `{a_α}` for the roots of `T` and `h ∈ G(K)` with `h⁻¹ T h = T̄`, the cocycle
`σ ↦ h m(σ_T) σ(h)⁻¹` in `T(K)`, where `m(σ_T) = x(σ_T) n(ω_T(σ))`, `n` is the Tits section of
the splitting, `ω_T(σ)` is the Weyl element of `h⁻¹ σ(h)` and
`x(σ_T) = ∏_{α > 0, σ_T⁻¹ α < 0} α^∨(a_α)`; its class `λ(T) ∈ H¹(F, T)`; and
`Δ_I = ⟨λ(T_sc), s_T⟩`, computed in the simply connected cover of the derived group.
Here `K` is a separable closure of `F`, so `Aut(K/F)` is the absolute Galois group.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

local instance splittingBaseChangeAffine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The `K`-points of the base change `G_K` are the `K`-valued points of `G`. -/
def basePoints (G : GroupScheme (Spec (CommRingCat.of F))) :
    (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
        ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) ≃*
      affinePoints G (CommAlgCat.of F K) :=
  (CocharacterSplitting.precompEquiv
      (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K)).trans
    (Lie.affineBaseChangeEquiv F K G K)

variable {F K} {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)

/-- The pinning data `d` (a torus `T̄` over `F`, a base of the roots of `T̄_K` and simple root
vectors `X_a`) is an `F`-splitting: the Galois action on the roots preserves the base (the Borel
subgroup `B̄` is defined over `F`), and `σ(x_a(c)) = x_{σa}(σ c)` for the root homomorphisms
normalized by the simple root vectors (the family `{X_a}` is Galois stable). -/
def IsRationalSplitting : Prop :=
  (∀ σ : K ≃ₐ[F] K, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) ∧
    ∀ (σ : K ≃ₐ[F] K) (a b : d.toSplitPinning.base.support)
      (x y : AdditiveGroup K ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G),
      (d.galoisAction σ).indexEquiv a = b →
      IsNormalizedRootHom d.toSplitPinning.inclusion (d.toSplitPinning.rootDatum.root a)
        (pinnedRootVector d.toSplitPinning a) x →
      IsNormalizedRootHom d.toSplitPinning.inclusion (d.toSplitPinning.rootDatum.root b)
        (pinnedRootVector d.toSplitPinning b) y →
      ∀ c : K, σ • basePoints F K G (rootPoint x c) = basePoints F K G (rootPoint y (σ c))

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)

/-- `e : T̄_K ≅ T_K` is conjugation by `h ∈ G(K)`: `e(t̄) = h t̄ h⁻¹` on `K`-points. In
particular `h⁻¹ T h = T̄`. -/
def IsConjugatingIso (h : affinePoints G (CommAlgCat.of F K))
    (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :
    Prop :=
  ∀ t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ d.toSplitPinning.torus.toGrp.X,
    basePoints F K G (t ≫ (CommGroupScheme.groupHom e.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
      h * basePoints F K G (t ≫ d.toSplitPinning.inclusion.hom.hom) * h⁻¹

/-- The root `β_j = α_j ∘ e⁻¹` of `T_K` corresponding to the root `α_j` of `T̄_K` under
`e : T̄_K ≅ T_K`. -/
def transportedRoot (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (j : d.rootIndex) : splitCharacters F K T :=
  e.inv ≫ d.toSplitPinning.rootDatum.root j

/-- The element `h x(σ_T) h⁻¹ = ∏ β_j^∨(a_{β_j})` of `T(K)`, the product over the roots `α_j` of
`T̄` that are positive for the base while `σ_T⁻¹ α_j` is negative; here `β_j` is the root of `T`
corresponding to `α_j` under `e = Int(h)`, `β_j^∨ = α_j^∨ ∘ e` its coroot, and `σ_T⁻¹ α_j`
corresponds to `σ⁻¹ β_j`. -/
def splittingTorusPart (aData : splitCharacters F K T → Kˣ)
    (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (σ : K ≃ₐ[F] K) : affinePoints T.toGrp (CommAlgCat.of F K) :=
  ∏ᶠ (j : d.rootIndex) (_ : d.toSplitPinning.base.IsPos j ∧
      ∀ j' : d.rootIndex, transportedRoot d e j' =
        characterLattice.galoisRepresentation F K T σ⁻¹ (transportedRoot d e j) →
          ¬ d.toSplitPinning.base.IsPos j'),
    WeilGm.cocharacterValue F K T
      (CommGroupScheme.groupHom (d.toSplitPinning.rootDatum.coroot j ≫ e.hom)) K
      (aData (transportedRoot d e j))

/-- `z` is the cocycle of Langlands–Shelstad (2.3) defining `λ(T)`: for some `h ∈ G(K)` and
`e = Int(h) : T̄_K ≅ T_K`, and every `σ`, `z(σ) = h x(σ_T) n(ω_T(σ)) σ(h)⁻¹` in `G(K)`, where
`n(ω_T(σ))` is the Tits element of the Weyl element `ω_T(σ)` and `h⁻¹ σ(h) ∈ n(ω_T(σ)) T̄(K)`. -/
def IsSplittingCocycle (aData : splitCharacters F K T → Kˣ)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K))) :
    Prop :=
  ∃ (h : affinePoints G (CommAlgCat.of F K))
    (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
    IsConjugatingIso d i h e ∧ ∀ σ : K ≃ₐ[F] K,
      ∃ (w : d.toSplitPinning.rootDatum.weylGroup)
        (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
          ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X)
        (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ d.toSplitPinning.torus.toGrp.X),
        IsTitsElement d.toSplitPinning w n ∧
        h⁻¹ * (σ • h) = basePoints F K G n *
          basePoints F K G (t ≫ d.toSplitPinning.inclusion.hom.hom) ∧
        affinePointsTarget T.toGrp i (CommAlgCat.of F K) (z.val σ) =
          affinePointsTarget T.toGrp i (CommAlgCat.of F K) (splittingTorusPart d aData e σ) *
            h * basePoints F K G n * (σ • h)⁻¹

/-- `c ∈ H¹(F, T)` is the splitting invariant `λ(T)` of Langlands–Shelstad (2.3) for the
splitting `d` and the `a`-data `aData`: the class of a locally constant cocycle satisfying
`IsSplittingCocycle`. -/
def IsSplittingInvariant (aData : splitCharacters F K T → Kˣ) (c : TorusH1 F K T) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val), IsSplittingCocycle d i aData z ∧ lcClass z hz = c

section DeltaI

variable (F K) [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsSepClosure F K]

/-- `v = Δ_I(γ_H, γ_G) = ⟨λ(T_sc), s_T⟩` (Langlands–Shelstad (3.2), quasi-split `G`), for the
maximal torus `T` of the choice `a` (the torus containing the image `γ_T` of `γ_H`): `d` is an
`F`-splitting of the simply connected cover `G_sc` of the derived group, `aData` are `a`-data for
the roots of `T`, transported to `T_sc` along `T_sc → T` (`aSc`), `c = λ(T_sc)` is the splitting
invariant of `T_sc` for `d` and `aSc`, and `v` is the Tate–Nakayama pairing (`HasTorusValue`) of
`c` with the `Aut(K/F)`-fixed restriction of `s_T` to `X_*(T_sc)`. -/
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
      HasTorusValue F K a.scTorus κ c v

/-- Given an `F`-splitting, `a`-data, their transport to `T_sc`, a splitting invariant and an
`Aut(K/F)`-fixed restriction of `s_T` to `X_*(T_sc)`, `Δ_I` has a value. -/
theorem exists_isDeltaIValue {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (hd : IsRationalSplitting d)
    (ha : IsADatum (characterLattice.galoisRepresentation F K a.torus) (rootFinset K a.inclusion)
      aData)
    (aSc : splitCharacters F K a.scTorus → Kˣ)
    (haSc : ∀ α ∈ rootFinset K a.inclusion, aSc (characterLattice.precompose
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) α) = aData α)
    (c : TorusH1 F K a.scTorus) (hc : IsSplittingInvariant d a.scInclusion aSc c)
    (κ : fixedDual (torusAction F K a.scTorus)) (hκ : κ.val = scRestriction F K a sT) :
    ∃ v, IsDeltaIValue F K a d aData sT v := by
  obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K a.scTorus a.scPreimage_isTorus κ c
  exact ⟨w, hd, ha, aSc, c, κ, haSc, hc, hκ, hw⟩

open Classical in
/-- `Δ_I(γ_H, γ_G)` of Langlands–Shelstad (3.2) for quasi-split `G`, as a total function: a
value satisfying `IsDeltaIValue`, and `1` when there is none. -/
def deltaI {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ) : ℂˣ :=
  if h : ∃ v, IsDeltaIValue F K a d aData sT v then h.choose else 1

/-- When `Δ_I` has a value, `deltaI` is one. -/
theorem isDeltaIValue_deltaI {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (h : ∃ v, IsDeltaIValue F K a d aData sT v) :
    IsDeltaIValue F K a d aData sT (deltaI F K a d aData sT) := by
  classical
  unfold deltaI
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

end DeltaI

end Langlands.Endoscopy.TransferFactor
