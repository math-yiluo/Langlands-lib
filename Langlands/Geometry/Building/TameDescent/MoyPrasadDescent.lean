import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedModelStatements
import Langlands.Geometry.Building.KPRealDepthSubgroups
import Langlands.Geometry.Building.KPRootFixerPlus
import Langlands.Geometry.Building.DepthIndex
import Langlands.Geometry.Building.KPWeaklyInducedTorus

/-!
# Tamely ramified descent of Moy–Prasad groups (KP Propositions 12.8.5 and 12.9.4)

Let `K` be the maximal unramified extension of a nonarchimedean local field `F`, `H` a connected
reductive group over `K` and `Θ` a finite cyclic group of automorphisms of `H` of order prime to
the residue characteristic, with fixed points `G = H^Θ` connected reductive. For a concave function
`f` with values in `ℝ̃ = ℝ ⊔ ℝ+ ⊔ {∞}` and `f(0) > 0`, and a point `x` of an apartment of `B(G)`,
the Moy–Prasad group `H(K)_{x,F}` of the pulled-back function is `Θ`-stable and its `Θ`-fixed
points are `G(K)_{x,f}`; when `f` is finite, `H(K)_{x,F}` has a smooth model, and the
fixed-point scheme of any such model is a smooth model of `G(K)_{x,f}` (KP Proposition 12.8.5,
under its hypotheses on roots and on the torus). For `H = R_{L/K}(G_L)` with `L/K` finite tamely
ramified Galois and `Θ = Gal(L/K)`, where `H(K) = G(L)`, this is KP Proposition 12.9.4.

* `KPApartmentData.IsDepthConcave`: concave functions with values in `ℝ̃` (KP Definition 7.3.1).
* `KPApartmentData.depthFiltration`: the root filtration `U_{a,x,d}` at `d ∈ ℝ̃`.
* `MaximalUnramified.BuildingData.depthTorusFiltration`: the minimal congruent torus filtration
  `T(K)_d` at `d ∈ ℝ̃`.
* `MaximalUnramified.BuildingData.depthMoyPrasad`: KP's `G(K)_{x,f}` (Definition 7.3.3).
* `MaximalUnramified.BuildingData.depthMoyPrasad_ord`: at a constant ordinary depth `r` it is
  `minimalCongruentMoyPrasad`.
* `MaximalUnramified.HasFixedPointModel`, `MaximalUnramified.IsFixedPointDescent`: the
  conclusions of Propositions 12.8.5 and 12.9.4 for subgroups `P ⊆ G(K)` and `Y ⊆ H(K)`.
* `FixedPointMoyPrasadStatement`: KP Proposition 12.8.5.
* `tameWeilGroup F L G`: the group `R_{L/K}(G_L)` over `K`.
* `MoyPrasadTameDescentStatement`: KP Proposition 12.9.4.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] [IsAffineHom G.X.hom]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω)

/-- **Concave functions with values in `ℝ̃` (KP Definition 7.3.1).** `f(a + b) ≤ f(a) + f(b)`
in the ordered monoid `ℝ̃ = DepthIndex` whenever `a`, `b` and `a + b` lie in `Φ ∪ {0}`. Only the
values of `f` on `Φ ∪ {0}` are tested. -/
def IsDepthConcave (f : characterLattice S → DepthIndex) : Prop :=
  ∀ a ∈ relativeRoots i ∪ {0}, ∀ b ∈ relativeRoots i ∪ {0},
    a + b ∈ relativeRoots i ∪ {0} → f (a + b) ≤ f a + f b

/-- **The filtration `U_{a,x,d}` at a depth `d ∈ ℝ̃`** (KP §1.6 and Definition 6.1.2): `U_{a,x,r}`
(`filtration`) at an ordinary depth `r`, `U_{a,x,r+} = ⋃_{s>r} U_{a,x,s}` (`filtrationPlus`) at
a strict depth `r+`, and the trivial group at `∞`. -/
def depthFiltration (x : D.Apartment) (a : characterLattice S) (d : DepthIndex) :
    Subgroup (rationalPoints G) :=
  if h : d = ⊤ then ⊥ else
    if (WithTop.untop d h).strict then D.filtrationPlus x a (WithTop.untop d h).re
    else D.filtration x a (WithTop.untop d h).re

theorem depthFiltration_ord (x : D.Apartment) (a : characterLattice S) (r : ℝ) :
    D.depthFiltration x a (DepthIndex.ord r) = D.filtration x a r := by
  rw [depthFiltration, dite_eq_right (DepthIndex.ord_ne_top r)]
  rfl

theorem depthFiltration_strict (x : D.Apartment) (a : characterLattice S) (r : ℝ) :
    D.depthFiltration x a (DepthIndex.strict r) = D.filtrationPlus x a r := by
  rw [depthFiltration, dite_eq_right (DepthIndex.strict_ne_top r)]
  rfl

theorem depthFiltration_top (x : D.Apartment) (a : characterLattice S) :
    D.depthFiltration x a ⊤ = ⊥ := by
  rw [depthFiltration, dite_eq_left rfl]

end KPApartmentData

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-- **The torus filtration `T(K)_d` at a depth `d ∈ ℝ̃`**, for the minimal congruent filtration of
the centralizer torus `T = Z_H(S)` (`minimalCongruentTorusFiltration`, KP Definition B.10.8):
`T(K)_r` at an ordinary depth `r` (read as `0` if `r < 0`), `T(K)_{r+} = ⋃_{s>r} T(K)_s` at a
strict depth `r+` (KP §1.6), and the trivial group at `∞`, the intersection of the separated
filtration. Concave functions have `f(0) ≥ 0` (KP Lemma 7.3.2(1)), so negative depths are not
used. -/
def depthTorusFiltration (d : DepthIndex) : Subgroup (rationalPoints B.centralizer.Z) :=
  if h : d = ⊤ then ⊥ else
    if (WithTop.untop d h).strict then
      ⨆ (s : ℝ≥0) (_ : (WithTop.untop d h).re < s), B.minimalCongruentTorusFiltration hT s
    else B.minimalCongruentTorusFiltration hT (WithTop.untop d h).re.toNNReal

theorem depthTorusFiltration_ord (r : ℝ≥0) :
    B.depthTorusFiltration hT (DepthIndex.ord r) = B.minimalCongruentTorusFiltration hT r := by
  rw [depthTorusFiltration, dite_eq_right (DepthIndex.ord_ne_top _)]
  change B.minimalCongruentTorusFiltration hT (r : ℝ).toNNReal = _
  rw [Real.toNNReal_coe]

theorem depthTorusFiltration_strict (r : ℝ) :
    B.depthTorusFiltration hT (DepthIndex.strict r) =
      ⨆ (s : ℝ≥0) (_ : r < s), B.minimalCongruentTorusFiltration hT s := by
  rw [depthTorusFiltration, dite_eq_right (DepthIndex.strict_ne_top r)]
  rfl

theorem depthTorusFiltration_top : B.depthTorusFiltration hT ⊤ = ⊥ := by
  rw [depthTorusFiltration, dite_eq_left rfl]

/-- **KP's `G(K)_{x,f}` (Definition 7.3.3) for a function `f` with values in `ℝ̃`.** The subgroup
of `H(K)` generated by the image of the torus filtration `T(K)_{f(0)}` (`depthTorusFiltration`)
and the groups `U_{a,x,f(a)}` (`KPApartmentData.depthFiltration`) of all relative roots `a`. Since
`2a` is itself indexed when it is a root, these generate the same group as KP's blocks
`U_{a,x,f(a)} · U_{2a,x,f(2a)}`. Only the values of `f` on `Φ ∪ {0}` enter. -/
def depthMoyPrasad (x : B.Apartment) (f : characterLattice B.S → DepthIndex) :
    Subgroup (rationalPoints H) :=
  (B.depthTorusFiltration hT (f 0)).map (rationalPoints.map B.centralizer.j) ⊔
    ⨆ a : relativeRoots B.i, B.apartment.depthFiltration x a (f a)

/-- At a constant ordinary depth `r ≥ 0` the group `G(K)_{x,f}` is `minimalCongruentMoyPrasad`. -/
theorem depthMoyPrasad_ord (x : B.Apartment) (r : ℝ≥0) :
    B.depthMoyPrasad hT x (fun _ => DepthIndex.ord r) = B.minimalCongruentMoyPrasad hT x r := by
  simp only [depthMoyPrasad, depthTorusFiltration_ord, KPApartmentData.depthFiltration_ord]
  rw [minimalCongruentMoyPrasad, moyPrasadWith, KPApartmentData.sharpFiltration_eq_iSup]

end MaximalUnramified.BuildingData

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {Θ : Type u} [Group Θ] {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}

/-- **The model clause of KP Propositions 12.8.5 and 12.9.4.** There is a smooth model of `H`
over `𝒪_K` with group of integral points `Y`, and for every such model `ℋ` the action `θ` of `Θ`
extends to an action `θ_ℋ` on `ℋ`, and there are a smooth model `𝒢` of `G` with
`𝒢(𝒪_K) = P` and a homomorphism `𝒢 → ℋ` extending `c : G → H` that represents the fixed
points `ℋ^Θ`. -/
def HasFixedPointModel (θ : Θ →* Aut H) (c : G ⟶ H) (P : Subgroup (rationalPoints G))
    (Y : Subgroup (rationalPoints H)) : Prop :=
  (∃ ℋ : IntegralModel (fixedFieldIntegers F) (UnramifiedClosure F) H,
      ℋ.IsSmooth ∧ ℋ.integralPoints = Y) ∧
  ∀ ℋ : IntegralModel (fixedFieldIntegers F) (UnramifiedClosure F) H,
    ℋ.IsSmooth → ℋ.integralPoints = Y →
    ∃ θℋ : Θ →* Aut ℋ.group,
      (∀ t : Θ,
        (GroupScheme.baseChange
            (Spec.algebraMap (fixedFieldIntegers F) (UnramifiedClosure F))).map
            (θℋ t).asIso.hom ≫ ℋ.genericIso.hom =
          ℋ.genericIso.hom ≫ (θ t).asIso.hom) ∧
      ∃ (𝒢 : IntegralModel (fixedFieldIntegers F) (UnramifiedClosure F) G) (m : 𝒢.Hom ℋ c),
        𝒢.IsSmooth ∧ 𝒢.integralPoints = P ∧ IsFixedPointRepresentation θℋ m.hom

/-- **The group clauses of KP Propositions 12.8.5 and 12.9.4** for subgroups `P ⊆ G(K)` and
`Y ⊆ H(K)`, where `c : G → H` represents the fixed points `H^Θ`: `Y` is `Θ`-stable, and
`P = c⁻¹(Y)`, which `c` identifies with `Y^Θ`. -/
structure IsFixedPointDescent (θ : Θ →* Aut H) (c : G ⟶ H) (P : Subgroup (rationalPoints G))
    (Y : Subgroup (rationalPoints H)) : Prop where
  /-- `Y` is stable under every `θ(t)`. -/
  stable : ∀ t : Θ, Y.map (rationalPoints.map (θ t).asIso.hom) = Y
  /-- `P` is the preimage of `Y` under `c`. -/
  eq_comap : P = Y.comap (rationalPoints.map c)

end MaximalUnramified

/-- **Moy–Prasad groups of the fixed-point group (KP Proposition 12.8.5).** Let `F` be a
nonarchimedean local field, `K = F^ur`, `H` a connected reductive group over `K`, `Θ` a finite
cyclic group of order prime to the residue characteristic acting on `H` by `θ`, and `c : G → H`
representing the fixed points `G = H^Θ`, with `G` connected reductive and every split central
torus of `G` central in `H` (KP 12.3.2). Let `B_G`, `B_H` be building data over `K` whose
centralizers of maximal split tori are tori, `ρ` the action of `Θ` on `B(H)` and
`ι : B(G) → B(H)` the fixed-point map of Theorem 12.7.1. Let `h ∈ H(K)` and `f₀ : S → S_H` with
`h f₀(s) h⁻¹ = c(s)`, so that `T = h S_H h⁻¹` is a maximal split torus of `H` containing `c(S)`,
and `a : A(S) → A(S_H)` with `ι(y) = h · a(y)`. Assume that `T` is `Θ`-stable, `θ(t)` acting on
it through `u(t) : S_H → S_H`, that the restriction `b ↦ b ∘ f₀` maps `Φ(T, H)` onto `Φ(S, G)`
with fibres the `Θ`-orbits. Let `f : X^*(S) → ℝ̃` be concave with `f(0) > 0`, and assume
`(Z_H(T)(K)_{f(0)})^Θ = Z_G(S)(K)_{f(0)}`. Let `F_f(b) = f(b ∘ f₀)`, `x ∈ A(S)` and
`Y = h H(K)_{a(x),F_f} h⁻¹`. Then `Y` is `Θ`-stable and `G(K)_{x,f} = c⁻¹(Y)`
(`MaximalUnramified.IsFixedPointDescent`). If moreover `f` takes no value `∞` on `Φ ∪ {0}`,
then `Y` is the group of integral points of a smooth model of `H`, and for every such model `ℋ`
the action of `Θ` extends to `ℋ` and the fixed points `ℋ^Θ` are a smooth model of `G` with
integral points `G(K)_{x,f}` (`MaximalUnramified.HasFixedPointModel`). -/
def FixedPointMoyPrasadStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom H.X.hom],
    IsConnectedReductive H →
    ∀ (Θ : Type u) [Group Θ] [Finite Θ], IsCyclic Θ → ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
      [IsAffineHom G.X.hom] (c : G ⟶ H),
      IsFixedPointRepresentation θ c → IsConnectedReductive G → IsCentralSplitToriCentral c →
    ∀ (BG : MaximalUnramified.BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
      (BH : MaximalUnramified.BuildingData F H) (hZH : IsTorus BH.centralizer.Z)
      (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
    ∀ emb : BG.ReducedBuilding → BH.ReducedBuilding,
      MaximalUnramified.IsFixedPointEmbedding BG BH c ρ emb →
    ∀ (h : rationalPoints H) (f₀ : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
      CommGroupScheme.groupHom f₀ ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c →
      (∀ y : BG.Apartment, emb (BG.apartmentMap y) = h • BH.apartmentMap (a y)) →
    ∀ u : Θ → (BH.S ⟶ BH.S),
      (∀ t : Θ, CommGroupScheme.groupHom (u t) ≫ BH.i ≫ (H.innerIso h).hom =
        BH.i ≫ (H.innerIso h).hom ≫ (θ t).asIso.hom) →
      (∀ b ∈ relativeRoots BH.i, f₀ ≫ b ∈ relativeRoots BG.i) →
      (∀ a₀ ∈ relativeRoots BG.i, ∃ b ∈ relativeRoots BH.i, f₀ ≫ b = a₀) →
      (∀ b ∈ relativeRoots BH.i, ∀ b' ∈ relativeRoots BH.i, f₀ ≫ b = f₀ ≫ b' →
        ∃ t : Θ, b' = u t ≫ b) →
    ∀ f : characterLattice BG.S → DepthIndex, KPApartmentData.IsDepthConcave (i := BG.i) f →
      0 < f 0 →
      Subgroup.comap (rationalPoints.map c)
          (((BH.depthTorusFiltration hZH (f 0)).map
            (rationalPoints.map BH.centralizer.j)).map (MulAut.conj h).toMonoidHom) =
        (BG.depthTorusFiltration hZG (f 0)).map (rationalPoints.map BG.centralizer.j) →
    ∀ x : BG.Apartment,
      let Y := (BH.depthMoyPrasad hZH (a x) (fun b => f (f₀ ≫ b))).map
        (MulAut.conj h).toMonoidHom
      MaximalUnramified.IsFixedPointDescent F θ c (BG.depthMoyPrasad hZG x f) Y ∧
        ((∀ b ∈ relativeRoots BG.i ∪ {0}, f b ≠ ⊤) →
          MaximalUnramified.HasFixedPointModel F θ c (BG.depthMoyPrasad hZG x f) Y)

/-- The group `H = R_{L/K}(G_L)` over `K = F^ur`, for an intermediate field `L` of `F^sep/K`
finite over `K`. -/
abbrev tameWeilGroup (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
    [FiniteDimensional (UnramifiedClosure F) L]
    (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))) :=
  weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G)

/-- **Tamely ramified descent of Moy–Prasad groups and their models (KP Proposition 12.9.4).**
Let `F` be a nonarchimedean local field, `K = F^ur`, `L ⊆ F^sep` a finite tamely ramified Galois
extension of `K`, `Θ = Gal(L/K)`, `G` a connected reductive group over `K` and
`H = R_{L/K}(G_L)`. Let `θ` be the action of `Θ` on `H` and `c : G → H` the homomorphism
representing `H^Θ`, given on `K`-points by Galois conjugation on `H(K) = G(L)` and by the
inclusion `G(K) ⊆ G(L)`. Let `B_G`, `B_H` be building data over `K` whose centralizers of
maximal split tori are tori, `ρ` the action of `Θ` on `B(H)`, and `ι : B(G) → B(H)` the
fixed-point map of KP Theorem 12.7.1. Let `h ∈ H(K)` and `f₀ : S → S_H` satisfy
`h f₀(s) h⁻¹ = c(s)`, so that `h S_H h⁻¹` is the maximal split torus of `H` containing `c(S)`
(it corresponds to the maximal `L`-split torus `T_L` of `G_L` containing `S`), and let
`a : A(S) → A(S_H)` satisfy `ι(y) = h · a(y)`. Let `f : X^*(S) → ℝ̃` be concave with
`f(0) > 0`, `F_f(b) = f(b ∘ f₀)` its pullback along the restriction of characters, `x ∈ A(S)`,
and `Y = h H(K)_{a(x),F_f} h⁻¹`, which is `G(L)_{x,F_f}`. Then `Y` is `Θ`-stable and
`G(K)_{x,f} = c⁻¹(Y)`. If moreover `f` takes no value `∞` on `Φ ∪ {0}`, then there is a smooth
model of `H` over `𝒪_K` with integral points `Y`, and for every smooth model `ℋ` of `H` with
`ℋ(𝒪_K) = Y`, the action of `Θ` extends to `ℋ`, and there are a smooth model `𝒢` of `G` with
`𝒢(𝒪_K) = G(K)_{x,f}` and a homomorphism `𝒢 → ℋ` extending `c` that represents the fixed
points `ℋ^Θ`. -/
def MoyPrasadTameDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
    [FiniteDimensional (UnramifiedClosure F) L] [IsGalois (UnramifiedClosure F) L],
    IsTamelyRamifiedOverUnramifiedClosure F L →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom G.X.hom]
      (hG : IsConnectedReductive G),
      haveI := hG.smooth
      ∀ (θ : (L ≃ₐ[UnramifiedClosure F] L) →* Aut (tameWeilGroup F L G))
        (c : G ⟶ tameWeilGroup F L G),
        IsFixedPointRepresentation θ c →
        (∀ (σ : L ≃ₐ[UnramifiedClosure F] L) (y : rationalPoints (tameWeilGroup F L G)),
          weilRationalPointsEquiv (UnramifiedClosure F) L
              (baseChanged (UnramifiedClosure F) L G)
              (rationalPoints.map (θ σ).asIso.hom y) =
            rationalConjugate (UnramifiedClosure F) L G σ
              (weilRationalPointsEquiv (UnramifiedClosure F) L
                (baseChanged (UnramifiedClosure F) L G) y)) →
        (∀ g : rationalPoints G,
          weilRationalPointsEquiv (UnramifiedClosure F) L
              (baseChanged (UnramifiedClosure F) L G) (rationalPoints.map c g) =
            rationalExtend (UnramifiedClosure F) L G g) →
      ∀ (BG : MaximalUnramified.BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
        (BH : MaximalUnramified.BuildingData F (tameWeilGroup F L G))
        (hZH : IsTorus BH.centralizer.Z)
        (ρ : (L ≃ₐ[UnramifiedClosure F] L) →* Equiv.Perm BH.ReducedBuilding),
        MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
      ∀ emb : BG.ReducedBuilding → BH.ReducedBuilding,
        MaximalUnramified.IsFixedPointEmbedding BG BH c ρ emb →
      ∀ (h : rationalPoints (tameWeilGroup F L G)) (f₀ : BG.S ⟶ BH.S)
        (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
        CommGroupScheme.groupHom f₀ ≫ BH.i ≫ ((tameWeilGroup F L G).innerIso h).hom =
          BG.i ≫ c →
        (∀ y : BG.Apartment, emb (BG.apartmentMap y) = h • BH.apartmentMap (a y)) →
      ∀ f : characterLattice BG.S → DepthIndex, KPApartmentData.IsDepthConcave (i := BG.i) f →
        0 < f 0 →
      ∀ x : BG.Apartment,
        let Y := (BH.depthMoyPrasad hZH (a x) (fun b => f (f₀ ≫ b))).map
          (MulAut.conj h).toMonoidHom
        MaximalUnramified.IsFixedPointDescent F θ c (BG.depthMoyPrasad hZG x f) Y ∧
          ((∀ b ∈ relativeRoots BG.i ∪ {0}, f b ≠ ⊤) →
            MaximalUnramified.HasFixedPointModel F θ c (BG.depthMoyPrasad hZG x f) Y)

end Langlands.Geometry.Building
