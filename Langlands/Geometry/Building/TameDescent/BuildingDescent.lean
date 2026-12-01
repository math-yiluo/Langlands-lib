import Langlands.Geometry.Building.TameDescent.GaloisAction
import Langlands.Geometry.Building.FullValidity.UnramifiedDescent
import Langlands.Geometry.Building.MetricRealizationStatement
import Langlands.Geometry.Building.ValuationBuildingApartmentCharts

/-!
# Tamely ramified descent of the building (KP Theorem 12.9.2)

Let `𝔅` be a valid KP building assignment whose data satisfy unramified descent, `F` a
nonarchimedean local field, `l/F` a finite Galois extension whose valuation extends that of `F`
and whose ramification index `e` is prime to the residue characteristic, and `G` a connected
reductive group over `F`. For every action `ρ` of `Gal(l/F)` on `B(G_l)` in the sense of
`KPBuildingAssignment.IsGaloisBuildingAction`, there is an injective `G(F)`-equivariant map
`ι : B(G) → B(G_l)` onto the `ρ`-fixed points, affine on apartments with linear part `e` times
the map on cocharacters, and compatible with metric realizations.

* `KPBuildingAssignment.HasTameApartmentComparison`: the apartment clause (a).
* `KPBuildingAssignment.HasTameMetricComparison`: the metric clause (b) (KP Remark 12.7.2).
* `KPBuildingAssignment.IsTameDescentEmbedding`: all clauses for one map `ι`.
* `TameBuildingDescentStatement`: KP Theorem 12.9.2.
* `UnramifiedFiniteBuildingDescentStatement`: the case `e = 1`.
* `TotallyRamifiedTameBuildingDescentStatement`: the case `e = [l : F]`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

namespace KPBuildingAssignment

variable (𝔅 : KPBuildingAssignment.{u})
  (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra F l]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)

/-- **Apartments of the descent map (KP Theorem 12.9.2, normalized).** Write `B` for the building
data of `G` over `F` and `C` for that of `G_l` over `l` in `𝔅`, with maximal split tori `S → G`
and `C.S → G_l`. For every chart `g · A(S)` of `B(G)` (the apartment of the maximal `F`-split
torus `g S g⁻¹`) there are `h ∈ G_l(l)` and a homomorphism `f : S_l → C.S` with
`h f(s) h⁻¹ = g s g⁻¹` on `S_l`, so that `S_l` lies in the maximal `l`-split torus
`h C.S h⁻¹` through `f`, and an affine map `a : A(S) → A(C.S)` with
`ι(g · x) = h · a(x)`, whose linear part is `e` times the map on real cocharacters induced by `f`
(on the quotients by the central directions). The factor `e` compares the normalized valuations
`ord_l = e · ord_F` on `F` used by the two buildings. -/
def HasTameApartmentComparison (e : ℕ)
    (emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG) : Prop :=
  let B := 𝔅.buildingData F G hG
  let C := 𝔅.baseChangeBuildingData F l G hG
  ∀ g : rationalPoints G,
    ∃ (h : rationalPoints (baseChanged F l G))
      (f : (CommGroupScheme.baseChange (baseMap F l)).obj B.S ⟶ C.S)
      (a : B.Apartment →ᵃ[ℝ] C.Apartment),
      CommGroupScheme.groupHom f ≫ C.i ≫ ((baseChanged F l G).innerIso h).hom =
          (GroupScheme.baseChange (baseMap F l)).map B.i ≫
            ((baseChanged F l G).innerIso (rationalExtend F l G g)).hom ∧
        (∀ x, emb (B.translatedApartmentMap g x) = C.translatedApartmentMap h (a x)) ∧
        a.linear.comp (rootAnnihilator B.i).mkQ =
          (e : ℝ) • (rootAnnihilator C.i).mkQ.comp ((cocharacterMapReal f).comp
            (splitCocharacterBaseChange (K := l) B.S
              B.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap)

/-- **Metrics of the descent map (KP Theorem 12.9.2 and Remark 12.7.2).** `B(G_l)` has a metric
realization (`ValuationBuildingData.MetricRealization`) for which every `ρ(σ)` is an isometry,
and for every such realization the metric pulled back along `ι` is the metric of a metric
realization of `B(G)`. -/
def HasTameMetricComparison
    (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG))
    (emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG) : Prop :=
  let B := 𝔅.buildingData F G hG
  let C := 𝔅.baseChangeBuildingData F l G hG
  (∃ R : C.MetricRealization, ∀ σ : l ≃ₐ[F] l, letI := R.metric; Isometry (ρ σ)) ∧
    ∀ R : C.MetricRealization, (∀ σ : l ≃ₐ[F] l, letI := R.metric; Isometry (ρ σ)) →
      ∃ R' : B.MetricRealization, ∀ x y : 𝔅.building F G hG,
        (letI := R'.metric; dist x y) = (letI := R.metric; dist (emb x) (emb y))

/-- **The descent map (KP Theorem 12.9.2).** `ι : B(G) → B(G_l)` is injective, satisfies
`ι(g · x) = g · ι(x)` for `g ∈ G(F) ⊆ G(l)`, has image exactly the set of points fixed by every
`ρ(σ)`, and satisfies the apartment clause with factor `e` and the metric clause. -/
structure IsTameDescentEmbedding (e : ℕ)
    (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG))
    (emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG) : Prop where
  /-- `ι` is injective. -/
  injective : Function.Injective emb
  /-- `ι` is equivariant along `G(F) → G(l)`. -/
  equivariant : ∀ (g : rationalPoints G) (x : 𝔅.building F G hG),
    emb (g • x) = rationalExtend F l G g • emb x
  /-- The image of `ι` is the set of `Gal(l/F)`-fixed points. -/
  range_eq : Set.range emb = {y | ∀ σ : l ≃ₐ[F] l, ρ σ y = y}
  /-- Clause (a): apartments, with the normalization factor `e`. -/
  apartments : 𝔅.HasTameApartmentComparison F l G hG e emb
  /-- Clause (b): metric realizations. -/
  metric : 𝔅.HasTameMetricComparison F l G hG ρ emb

end KPBuildingAssignment

/-- Every datum of the assignment `𝔅` satisfies unramified descent
(`KPBuildingDatum.SatisfiesUnramifiedDescent`). -/
def KPBuildingAssignment.SatisfiesUnramifiedDescent (𝔅 : KPBuildingAssignment.{u}) : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G), (𝔅.datum F G hG).SatisfiesUnramifiedDescent

/-- `e` is the ramification index of `l/F`: the normalized valuations satisfy
`ord_l(t) = e · ord_F(t)` for every `t ∈ F^×`. -/
def IsRamificationIndex (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] (e : ℕ) : Prop :=
  ∀ t : Fˣ, localFieldOrder l (Units.map (algebraMap F l).toMonoidHom t) =
    (e : ℝ) * localFieldOrder F t

/-- **Tamely ramified descent of the building (KP Theorem 12.9.2).** Let `𝔅` be a valid KP
building assignment whose data satisfy unramified descent, `F` a nonarchimedean local field,
`l/F` a finite Galois extension whose valuation extends that of `F`, with ramification index `e`
not divisible by the residue characteristic of `F`, and `G` a connected reductive group over
`F`. For every action `ρ` of `Gal(l/F)` on `B(G_l)` by isomorphisms of buildings with
`ρ(σ)(g · y) = σ(g) · ρ(σ)(y)`, there is a map `ι : B(G) → B(G_l)` that is injective,
`G(F)`-equivariant, onto the `ρ`-fixed points, affine on apartments with linear part `e` times
the map on cocharacters, and compatible with metric realizations. -/
def TameBuildingDescentStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ e : ℕ, IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
          ∃ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
            𝔅.IsTameDescentEmbedding F l G hG e ρ emb

/-- **Descent along a finite unramified Galois extension (the case `e = 1` of KP Theorem
12.9.2; KP §9.2.1 and Axiom 4.1.27 for finite unramified extensions).** The hypotheses of
`TameBuildingDescentStatement` with `ord_l = ord_F` on `F^×`. -/
def UnramifiedFiniteBuildingDescentStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l → IsRamificationIndex F l 1 →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
          ∃ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
            𝔅.IsTameDescentEmbedding F l G hG 1 ρ emb

/-- **Descent along a totally and tamely ramified Galois extension (the case `e = [l : F]` of KP
Theorem 12.9.2).** The hypotheses of `TameBuildingDescentStatement` with `e` equal to the degree
`[l : F]`. -/
def TotallyRamifiedTameBuildingDescentStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      IsRamificationIndex F l (Module.finrank F l) → ¬ ringChar 𝓀[F] ∣ Module.finrank F l →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
          ∃ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
            𝔅.IsTameDescentEmbedding F l G hG (Module.finrank F l) ρ emb

end Langlands.Geometry.Building
