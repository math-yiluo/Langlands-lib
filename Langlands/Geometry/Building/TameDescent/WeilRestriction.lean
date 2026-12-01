import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.GroupScheme.Rational.AffineWeilPoints
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.AffineWeilEvaluation

/-!
# The building of a Weil restriction (KP Proposition 9.11.1(1))

Let `l/k` be a finite Galois extension of nonarchimedean local fields, the valuation of `l`
extending that of `k`, with ramification index `e`, and let `G` be a connected reductive group
over `l`. The Weil restriction `H = R_{l/k}(G)` is connected reductive over `k`, with
`H(k) = G(l)`. In a valid KP building assignment there is an isomorphism of buildings
`B(H) ≃ B(G)`, equivariant for `H(k) = G(l)`, which in charts is affine with linear part `e`
times the identification of the cocharacters of a maximal `k`-split torus of `H` with those of a
maximal `l`-split torus of `G`.

* `weilRestriction k l G`: the group `R_{l/k}(G)` (`AffineWeil.groupScheme`).
* `isConnectedReductive_weilRestriction`: it is connected reductive.
* `KPBuildingAssignment.weilBuildingData`, `KPBuildingAssignment.weilBuilding`: its building
  data and reduced building over `k`.
* `KPBuildingAssignment.HasWeilApartmentComparison`: the apartment clause.
* `WeilRestrictionBuildingStatement`: KP Proposition 9.11.1(1) in this normalization.
* `IsFixedPointRepresentation θ c`: `c : C → H` represents the fixed points `H^Θ` of an action
  `θ : Θ → Aut H` by automorphisms of group schemes.
* `WeilRestrictionGaloisFixedPointsStatement`: for `l/k` finite Galois, `Gal(l/k)` acts on
  `R_{l/k}(G_l)` by `k`-automorphisms, conjugating coefficients on `R_{l/k}(G_l)(k) = G(l)`, and
  `G → R_{l/k}(G_l)` represents the fixed points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

section WeilRestriction

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]

/-- The Weil restriction `R_{l/k}(G)` of an affine group `G` of finite type over `l`
(`AffineWeil.groupScheme`). -/
abbrev weilRestriction [LocallyOfFiniteType G.X.hom] : GroupScheme (Spec (CommRingCat.of k)) :=
  haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  AffineWeil.groupScheme k l G

/-- The identification `R_{l/k}(G)(k) = G(l)` (`AffineWeil.rationalPointsEquiv`). -/
abbrev weilRationalPointsEquiv [LocallyOfFiniteType G.X.hom] :
    rationalPoints (weilRestriction k l G) ≃* rationalPoints G :=
  haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  AffineWeil.rationalPointsEquiv k l G

/-- The evaluation `R_{l/k}(G)_l → G` (`AffineWeil.evaluation`), the counit of the adjunction
between base change and Weil restriction. -/
abbrev weilEvaluation [LocallyOfFiniteType G.X.hom] :
    (GroupScheme.baseChange (baseMap k l)).obj (weilRestriction k l G) ⟶ G :=
  haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  AffineWeil.evaluation k l G

/-- `R_{l/k}(G)` is connected reductive when `G` is and `l/k` is separable
(`AffineWeil.isConnectedReductive_restriction`). -/
theorem isConnectedReductive_weilRestriction [Algebra.IsSeparable k l]
    (hG : IsConnectedReductive G) :
    haveI := hG.smooth
    IsConnectedReductive (weilRestriction k l G) :=
  AffineWeil.isConnectedReductive_restriction k l G hG

end WeilRestriction

namespace KPBuildingAssignment

variable (𝔅 : KPBuildingAssignment.{u})
  (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra k l] [FiniteDimensional k l] [Algebra.IsSeparable k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)

/-- The building data that `𝔅` assigns to `R_{l/k}(G)` over `k`. -/
abbrev weilBuildingData :
    haveI := hG.smooth
    ValuationBuildingData (weilRestriction k l G) :=
  haveI := hG.smooth
  𝔅.buildingData k (weilRestriction k l G) (isConnectedReductive_weilRestriction k l G hG)

/-- The reduced building `B(R_{l/k}(G))` that `𝔅` assigns to `R_{l/k}(G)` over `k`. -/
abbrev weilBuilding : Type u :=
  (𝔅.weilBuildingData k l G hG).ReducedBuilding

/-- **Apartments under Weil restriction (KP Proposition 9.11.1(1), normalized).** Write `B` for
the building data of `H = R_{l/k}(G)` over `k` and `C` for those of `G` over `l`, with maximal
split tori `S → H` and `C.S → G`. For every chart `g · A(S)` of `B(H)` there are `h ∈ G(l)` and a
homomorphism `f : S_l → C.S` such that `h f(s) h⁻¹` is the image of `s` under the composite
`S_l → H_l → G` of the conjugate `(g S g⁻¹)_l` with the evaluation `R_{l/k}(G)_l → G` (so the
maximal `k`-split torus `g S g⁻¹` of `H` corresponds to the maximal `l`-split torus
`h C.S h⁻¹` of `G`), and an affine map `a : A(S) → A(C.S)` with `Φ(g · x) = h · a(x)`, whose
linear part is `e` times the map on real cocharacters induced by `f` (on the quotients by the
central directions). The factor `e` compares the normalized valuations `ord_l = e · ord_k` on
`k` used by the two buildings. -/
def HasWeilApartmentComparison (e : ℕ) (Φ : 𝔅.weilBuilding k l G hG → 𝔅.building l G hG) :
    Prop :=
  haveI := hG.smooth
  let B := 𝔅.weilBuildingData k l G hG
  let C := 𝔅.buildingData l G hG
  ∀ g : rationalPoints (weilRestriction k l G),
    ∃ (h : rationalPoints G)
      (f : (CommGroupScheme.baseChange (baseMap k l)).obj B.S ⟶ C.S)
      (a : B.Apartment →ᵃ[ℝ] C.Apartment),
      CommGroupScheme.groupHom f ≫ C.i ≫ (G.innerIso h).hom =
          (GroupScheme.baseChange (baseMap k l)).map
            (B.i ≫ ((weilRestriction k l G).innerIso g).hom) ≫ weilEvaluation k l G ∧
        (∀ x, Φ (B.translatedApartmentMap g x) = C.translatedApartmentMap h (a x)) ∧
        a.linear.comp (rootAnnihilator B.i).mkQ =
          (e : ℝ) • (rootAnnihilator C.i).mkQ.comp ((cocharacterMapReal f).comp
            (splitCocharacterBaseChange (K := l) B.S
              B.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap)

end KPBuildingAssignment

/-- **The building of a Weil restriction (KP Proposition 9.11.1(1)).** Let `𝔅` be a valid KP
building assignment whose data satisfy unramified descent, `l/k` a finite Galois extension of
nonarchimedean local fields whose valuation extends that of `k`, with ramification index `e`,
and `G` a connected reductive group over `l`. There is an isomorphism of buildings
`Φ : B(R_{l/k}(G)) ≃ B(G)` with `Φ(h · y) = h · Φ(y)` for `h ∈ R_{l/k}(G)(k) = G(l)`, affine in
charts with linear part `e` times the identification of cocharacters. -/
def WeilRestrictionBuildingStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra k l] [FiniteDimensional k l] [IsGalois k l],
      IsValuationExtension k l → ∀ e : ℕ, IsRamificationIndex k l e →
      ∀ (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G),
        haveI := hG.smooth
        ∃ Φ : 𝔅.weilBuilding k l G hG ≃ 𝔅.building l G hG,
          ValuationBuildingData.IsEquivariantBuildingIso (𝔅.weilBuildingData k l G hG)
              (𝔅.buildingData l G hG) (weilRationalPointsEquiv k l G).toMonoidHom Φ ∧
            𝔅.HasWeilApartmentComparison k l G hG e Φ

/-! ### Fixed points of a group of automorphisms -/

/-- `c : C → H` represents the fixed points `H^Θ` of an action `θ : Θ → Aut H` of a group `Θ` by
automorphisms of the group scheme `H`: `c` is a monomorphism, and a point `h ∈ H(T)` with values
in any scheme `T` over the base factors through `c` exactly when `θ(t) ∘ h = h` for every
`t ∈ Θ`. -/
def IsFixedPointRepresentation {S : Scheme.{u}} {Θ : Type u} [Group Θ] {H C : GroupScheme S}
    (θ : Θ →* Aut H) (c : C ⟶ H) : Prop :=
  Mono c.hom.hom ∧ ∀ (T : Over S) (h : T ⟶ H.X),
    (∃ y : T ⟶ C.X, y ≫ c.hom.hom = h) ↔ ∀ t : Θ, h ≫ (θ t).asIso.hom.hom.hom = h

/-- The base change of a group scheme locally of finite type is locally of finite type. -/
instance locallyOfFiniteType_baseChanged (k l : Type u) [Field k] [Field l] [Algebra k l]
    (G : GroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType (baseChanged k l G).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k l))
  infer_instance

/-- **Galois fixed points of `R_{l/k}(G_l)`.** Let `l/k` be a finite Galois extension of fields
and `G` an affine group scheme locally of finite type over `k`. There are an action
`θ : Gal(l/k) → Aut R_{l/k}(G_l)` by automorphisms of `k`-group schemes and a homomorphism
`c : G → R_{l/k}(G_l)` such that `c` represents the fixed points of `θ`, `θ(σ)` is the
conjugation `σ` of coefficients on `R_{l/k}(G_l)(k) = G(l)`, and `c` is the inclusion
`G(k) → G(l)` on `k`-points. -/
def WeilRestrictionGaloisFixedPointsStatement : Prop :=
  ∀ (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l] [IsGalois k l]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    ∃ (θ : (l ≃ₐ[k] l) →* Aut (weilRestriction k l (baseChanged k l G)))
      (c : G ⟶ weilRestriction k l (baseChanged k l G)),
      IsFixedPointRepresentation θ c ∧
        (∀ (σ : l ≃ₐ[k] l) (h : rationalPoints (weilRestriction k l (baseChanged k l G))),
          weilRationalPointsEquiv k l (baseChanged k l G) (rationalPoints.map (θ σ).asIso.hom h) =
            rationalConjugate k l G σ (weilRationalPointsEquiv k l (baseChanged k l G) h)) ∧
        ∀ g : rationalPoints G,
          weilRationalPointsEquiv k l (baseChanged k l G) (rationalPoints.map c g) =
            rationalExtend k l G g

end Langlands.Geometry.Building
