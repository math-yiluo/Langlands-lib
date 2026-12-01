import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.Geometry.Building.ValuationBuildingChartIso
import Langlands.Geometry.Building.KPZeroSubgroups
import Langlands.Geometry.Building.IntegerBuildingFacetClosure

/-!
# Buildings and finite groups of automorphisms (KP Theorem 12.7.1)

Let `K` be the maximal unramified extension of a nonarchimedean local field `F`, `H` a connected
reductive group over `K` and `Θ` a finite group of `K`-automorphisms of `H` of order prime to
the residue characteristic, acting on the reduced building `B(H)`. For `G = (H^Θ)^0`, under the
reduction of KP 12.3.2 (every split central torus of `G` is central in `H`), there is a unique
`G(K)`-equivariant injection `B(G) → B(H)` onto `B(H)^Θ` that is affine on apartments, and it
matches the parahoric subgroups. The module also states the interaction of `Θ` with unramified
descent and the resulting theorem over a nonarchimedean local field (Prasad–Yu).

* `IsCentralSplitToriCentral j`: every split central torus of `G` stays central along `j`.
* `MaximalUnramified.IsThetaBuildingAction`: an action of `Θ` on `B(H)` over `K` by chart
  isomorphisms along `θ`.
* `MaximalUnramified.HasFixedPointApartmentComparison`,
  `MaximalUnramified.IsFixedPointEmbedding`, `MaximalUnramified.HasZeroParahoricComparison`:
  the clauses of Theorem 12.7.1(1) and (3).
* `FiniteGroupBuildingStatement`: KP Theorem 12.7.1(1), (3) and uniqueness, over `K`.
* `ThetaUnramifiedDescentStatement`: `Θ` acts on `B(H_K)` compatibly with unramified descent.
* `KPBuildingAssignment.HasFixedPointApartmentComparison`,
  `KPBuildingAssignment.IsFixedPointEmbedding`: the clauses over a local field.
* `FiniteGroupLocalBuildingStatement`: the theorem over a nonarchimedean local field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- Every split central torus of `G` remains central in `H` along `j : G → H`. For `j` the
inclusion of `G = (H^Θ)^0` this is the reduction of KP 12.3.2: the maximal split central torus
of `G` is central in `H`. -/
def IsCentralSplitToriCentral {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    (j : G ⟶ H) : Prop :=
  ∀ (Z : CommGroupScheme (Spec (CommRingCat.of k))) (iZ : Z.toGrp ⟶ G),
    IsSplitSubtorus iZ → IsCentral iZ → IsCentral (iZ ≫ j)

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **The action of `Θ` on `B(H)` over `K`.** `ρ` is a homomorphism from `Θ` to the
permutations of the reduced building of `H` over `K = F^ur` such that each `ρ(t)` is a chart
isomorphism along the automorphism `θ(t)` of `H(K)`: there are `c ∈ H(K)` and an affine
automorphism `e` of the apartment carrying affine roots onto affine roots with
`ρ(t)(g · x) = θ(t)(g) c · e(x)` for `g ∈ H(K)` and apartment points `x`. -/
def IsThetaBuildingAction {Θ : Type u} [Group Θ]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    (θ : Θ →* Aut H) (BH : BuildingData F H) (ρ : Θ →* Equiv.Perm BH.ReducedBuilding) : Prop :=
  ∀ t : Θ, ∃ (c : rationalPoints H) (e : BH.Apartment ≃ᵃ[ℝ] BH.Apartment),
    KPApartmentData.IsChartIso BH.apartment BH.apartment
      (rationalPoints.map (θ t).asIso.hom) c e (ρ t)

variable {F}
variable {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- **Apartments of the fixed-point map (KP Theorem 12.7.1(1)).** For every chart `g · A(S)` of
`B(G)` there are `h ∈ H(K)` and a homomorphism `f : S → S_H` of the maximal split tori with
`h f(s) h⁻¹ = φ(g s g⁻¹)`, so that `φ(g S g⁻¹)` lies in the maximal split torus `h S_H h⁻¹` of
`H`, and an affine map `a : A(S) → A(S_H)` with `ι(g · x) = h · a(x)` whose linear part is the
map on real cocharacters induced by `f` (on the quotients by the central directions). Both
buildings use the valuation of `K`, so no normalization factor occurs. -/
def HasFixedPointApartmentComparison (BG : BuildingData F G) (BH : BuildingData F H)
    (φ : G ⟶ H) (emb : BG.ReducedBuilding → BH.ReducedBuilding) : Prop :=
  ∀ g : rationalPoints G,
    ∃ (h : rationalPoints H) (f : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
      CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom =
          BG.i ≫ (G.innerIso g).hom ≫ φ ∧
        (∀ x, emb (BG.translatedApartmentMap g x) = BH.translatedApartmentMap h (a x)) ∧
        a.linear.comp (rootAnnihilator BG.i).mkQ =
          (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f)

/-- **The fixed-point map (KP Theorem 12.7.1(1)).** `ι : B(G) → B(H)` is injective, satisfies
`ι(g · x) = φ(g) · ι(x)` for `g ∈ G(K)`, has image exactly the set of points fixed by every
`ρ(t)`, and satisfies the apartment clause. -/
structure IsFixedPointEmbedding {Θ : Type u} [Group Θ] (BG : BuildingData F G)
    (BH : BuildingData F H) (φ : G ⟶ H) (ρ : Θ →* Equiv.Perm BH.ReducedBuilding)
    (emb : BG.ReducedBuilding → BH.ReducedBuilding) : Prop where
  /-- `ι` is injective. -/
  injective : Function.Injective emb
  /-- `ι` is equivariant along `φ : G(K) → H(K)`. -/
  equivariant : ∀ (g : rationalPoints G) (x : BG.ReducedBuilding),
    emb (g • x) = rationalPoints.map φ g • emb x
  /-- The image of `ι` is the set of `Θ`-fixed points. -/
  range_eq : Set.range emb = {y | ∀ t : Θ, ρ t y = y}
  /-- The apartment clause. -/
  apartments : HasFixedPointApartmentComparison BG BH φ emb

/-- **Parahoric subgroups (KP Theorem 12.7.1(3), pointwise).** For all data `E_G`, `E_H` of KP
Definition 2.6.23(1) and every `x ∈ B(G)`:
`G(K)^0 ∩ G(K)_x = φ⁻¹(H(K)^0 ∩ H(K)_{ι(x)}) ∩ G(K)^0`, where `G(K)_x` is the fixer of `x` and
`G(K)^0`, `H(K)^0` are the groups `UnramifiedZeroDatum.zeroPoints`. -/
def HasZeroParahoricComparison (BG : BuildingData F G) (BH : BuildingData F H) (φ : G ⟶ H)
    (emb : BG.ReducedBuilding → BH.ReducedBuilding) : Prop :=
  ∀ (EG : UnramifiedZeroDatum F G) (EH : UnramifiedZeroDatum F H) (x : BG.ReducedBuilding),
    EG.zeroPoints ⊓ BG.fixer x =
      (EH.zeroPoints ⊓ BH.fixer (emb x)).comap (rationalPoints.map φ) ⊓ EG.zeroPoints

end MaximalUnramified

/-- **Buildings and finite groups of automorphisms (KP Theorem 12.7.1(1), (3)).** Let `F` be a
nonarchimedean local field, `K = F^ur`, `H` a connected reductive group over `K`, and `Θ` a
finite group of order prime to the residue characteristic acting on `H` by `θ`. Let
`c : C → H` represent the fixed points `H^Θ`, `j : G → C` an open immersion from a connected
reductive group `G` (so `G = (H^Θ)^0`), and assume that every split central torus of `G` is
central in `H` (KP 12.3.2). For all building data of `H` and `G` over `K` and every action `ρ`
of `Θ` on `B(H)` by chart isomorphisms along `θ`, there is a unique map `ι : B(G) → B(H)` that
is injective, `G(K)`-equivariant, onto `B(H)^Θ` and affine on apartments as in
`HasFixedPointApartmentComparison`; it also satisfies `HasZeroParahoricComparison`. -/
def FiniteGroupBuildingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom],
    IsConnectedReductive H →
    ∀ (Θ : Type u) [Group Θ] [Finite Θ], ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (C : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (c : C ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
      (j : G ⟶ C), IsOpenImmersion j.hom.hom.left → IsConnectedReductive G →
      IsCentralSplitToriCentral (j ≫ c) →
    ∀ (BH : MaximalUnramified.BuildingData F H) (BG : MaximalUnramified.BuildingData F G)
      (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
      ∃ emb : BG.ReducedBuilding → BH.ReducedBuilding,
        MaximalUnramified.IsFixedPointEmbedding BG BH (j ≫ c) ρ emb ∧
          MaximalUnramified.HasZeroParahoricComparison BG BH (j ≫ c) emb ∧
          ∀ emb' : BG.ReducedBuilding → BH.ReducedBuilding,
            MaximalUnramified.IsFixedPointEmbedding BG BH (j ≫ c) ρ emb' → emb' = emb

/-- **`Θ` and unramified descent.** Let `𝔅` be a valid KP building assignment, `k` a
nonarchimedean local field, `H` a connected reductive group over `k` with a group `Θ` acting
by `θ`, and `ρ` an action of `Θ` on `B(H)` by isomorphisms of buildings equivariant along
`θ(t)`. For all data `(C, Γ, e)` of unramified descent for `H` (UR 1 and UR 2 of KP Axiom
4.1.27: building data `C` of `H_K` over `K = k^ur`, its semilinear `Gal(K/k)`-action `Γ`, and an
injective `H(k)`-equivariant map `e : B(H) → B(H_K)` onto the `Γ`-fixed points satisfying the
apartment clause), where each `Γ(σ)` is a chart isomorphism along the coefficient conjugation
`σ` of `H(K)` (affine on the apartment and carrying affine roots onto affine roots, as the
coefficient action of KP §9.2.1 is), there is an action `ρ_K` of `Θ` on `B(H_K)` by chart
isomorphisms along the base change of `θ` that commutes with `Γ` and satisfies
`e ∘ ρ(t) = ρ_K(t) ∘ e`. -/
def ThetaUnramifiedDescentStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k]
      (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
      (hH : IsConnectedReductive H) (Θ : Type u) [Group Θ] (θ : Θ →* Aut H)
      (ρ : Θ →* Equiv.Perm (𝔅.building k H hH)),
      (∀ t : Θ, ValuationBuildingData.IsEquivariantBuildingIso (𝔅.buildingData k H hH)
        (𝔅.buildingData k H hH) (rationalPoints.map (θ t).asIso.hom) (ρ t)) →
      ∀ (C : MaximalUnramified.BuildingData k (baseChanged k (inertiaFixedField k) H))
        (Γ : MaximalUnramified.SemilinearApartmentData (G := H) C),
        (∀ σ : inertiaFixedField k ≃ₐ[k] inertiaFixedField k,
          ∃ (c : rationalPoints (baseChanged k (inertiaFixedField k) H))
            (a : C.Apartment ≃ᵃ[ℝ] C.Apartment),
            KPApartmentData.IsChartIso C.apartment C.apartment
              (rationalConjugate k (inertiaFixedField k) H σ).toMonoidHom c a (Γ.action σ)) →
      ∀ (e : 𝔅.building k H hH → C.ReducedBuilding),
        Function.Injective e →
        (∀ (g : rationalPoints H) (y : 𝔅.building k H hH),
          e (g • y) = rationalExtend k (inertiaFixedField k) H g • e y) →
        Set.range e = {y | ∀ σ : inertiaFixedField k ≃ₐ[k] inertiaFixedField k,
          Γ.action σ y = y} →
        (𝔅.datum k H hH).HasUnramifiedApartmentComparison C Γ e →
        ∃ ρK : Θ →* Equiv.Perm C.ReducedBuilding,
          MaximalUnramified.IsThetaBuildingAction k
            (((GroupScheme.baseChange (baseMap k (inertiaFixedField k))).mapAut H).comp θ) C ρK ∧
          (∀ (t : Θ) (σ : inertiaFixedField k ≃ₐ[k] inertiaFixedField k)
            (y : C.ReducedBuilding), ρK t (Γ.action σ y) = Γ.action σ (ρK t y)) ∧
          ∀ (t : Θ) (y : 𝔅.building k H hH), e (ρ t y) = ρK t (e y)

namespace KPBuildingAssignment

variable (𝔅 : KPBuildingAssignment.{u})
  (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)

/-- **Apartments of the fixed-point map over a local field.** The clause of
`MaximalUnramified.HasFixedPointApartmentComparison` for the building data that `𝔅` assigns to
`G` and `H` over `k`. -/
def HasFixedPointApartmentComparison (φ : G ⟶ H)
    (emb : 𝔅.building k G hG → 𝔅.building k H hH) : Prop :=
  let BG := 𝔅.buildingData k G hG
  let BH := 𝔅.buildingData k H hH
  ∀ g : rationalPoints G,
    ∃ (h : rationalPoints H) (f : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
      CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom =
          BG.i ≫ (G.innerIso g).hom ≫ φ ∧
        (∀ x, emb (BG.translatedApartmentMap g x) = BH.translatedApartmentMap h (a x)) ∧
        a.linear.comp (rootAnnihilator BG.i).mkQ =
          (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f)

/-- **The fixed-point map over a local field.** `ι : B(G) → B(H)` is injective, equivariant
along `φ : G(k) → H(k)`, has image the `ρ`-fixed points, and satisfies the apartment clause. -/
structure IsFixedPointEmbedding {Θ : Type u} [Group Θ] (φ : G ⟶ H)
    (ρ : Θ →* Equiv.Perm (𝔅.building k H hH)) (emb : 𝔅.building k G hG → 𝔅.building k H hH) :
    Prop where
  /-- `ι` is injective. -/
  injective : Function.Injective emb
  /-- `ι` is equivariant along `φ : G(k) → H(k)`. -/
  equivariant : ∀ (g : rationalPoints G) (x : 𝔅.building k G hG),
    emb (g • x) = rationalPoints.map φ g • emb x
  /-- The image of `ι` is the set of `Θ`-fixed points. -/
  range_eq : Set.range emb = {y | ∀ t : Θ, ρ t y = y}
  /-- The apartment clause. -/
  apartments : 𝔅.HasFixedPointApartmentComparison k hG hH φ emb

end KPBuildingAssignment

/-- **Finite groups of automorphisms over a local field (Prasad–Yu; KP Theorem 12.7.1 with
unramified descent).** Let `𝔅` be a valid KP building assignment whose data satisfy unramified
descent, `k` a nonarchimedean local field, `H` connected reductive over `k`, `Θ` a finite group
of order prime to the residue characteristic acting on `H` by `θ`, `c : C → H` representing
`H^Θ`, `j : G → C` an open immersion from a connected reductive `G`, and assume that after
base change to `K = k^ur` every split central torus of `G_K` is central in `H_K`. For every
action `ρ` of `Θ` on `B(H)` by isomorphisms of buildings equivariant along `θ(t)`, there is an
injective `G(k)`-equivariant map `B(G) → B(H)` onto `B(H)^Θ`, affine on apartments with linear
part the map on cocharacters. -/
def FiniteGroupLocalBuildingStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k]
      (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
      (hH : IsConnectedReductive H)
      (Θ : Type u) [Group Θ] [Finite Θ], ¬ ringChar 𝓀[k] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (C : GroupScheme (Spec (CommRingCat.of k))) (c : C ⟶ H),
      IsFixedPointRepresentation θ c →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] (j : G ⟶ C),
      IsOpenImmersion j.hom.hom.left → ∀ hG : IsConnectedReductive G,
      IsCentralSplitToriCentral
        ((GroupScheme.baseChange (baseMap k (inertiaFixedField k))).map (j ≫ c)) →
    ∀ ρ : Θ →* Equiv.Perm (𝔅.building k H hH),
      (∀ t : Θ, ValuationBuildingData.IsEquivariantBuildingIso (𝔅.buildingData k H hH)
        (𝔅.buildingData k H hH) (rationalPoints.map (θ t).asIso.hom) (ρ t)) →
      ∃ emb : 𝔅.building k G hG → 𝔅.building k H hH,
        𝔅.IsFixedPointEmbedding k hG hH (j ≫ c) ρ emb

end Langlands.Geometry.Building
