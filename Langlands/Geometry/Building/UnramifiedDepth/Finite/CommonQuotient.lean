import Langlands.Geometry.Building.UnramifiedDepth.Finite.UnramifiedQuotientDescent
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LiftedSquares
import Langlands.GroupScheme.Dynamic.BaseSmoothConnectedProof

/-! # A common upper comparison descends over a finite extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option quotPrecheck false
variable {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]

local notation "Kₗ" => inertiaFixedField l
local notation "Oₗ" => fixedFieldIntegers l
local notation "G_L" => baseChanged l Kₗ G

private local instance : IsAffineHom (G_L).X.hom :=
  DynamicBaseSmoothConnected.isAffineHom_baseChange (G := G) (baseMap l Kₗ)

variable (Q : ParahoricBuildingData G)
  (hG : MoyPrasadModelStatement.{u}) (hQ : Q.SatisfiesApartmentAxioms)
  (h₂ : Q.MinimalCongruentCentralizerOrder) (y : Q.Apartment)

local notation "B" => Q.unramifiedApartmentLift.2
local notation "Jₗ" =>
  (B).buildingData.minimalCongruentMoyPrasad (B).centralizer_isTorus ((B).e y)
local notation "Vₗ" => (B).buildingData.moyPrasadDepthLie (B).centralizer_isTorus ((B).e y)

/-- The finite-field comparison at a specified point, with the point and Lie
maps expressed in the chosen coordinates. -/
def HasFiniteMoyPrasadComparisonAt
    {Γ W : Type u} [Group Γ] [AddCommGroup W]
    (J : ℝ≥0 → Subgroup Γ) (V : ℝ≥0 → AddSubgroup W)
    {r s : ℝ≥0} (φ : MoyPrasadHom (J r) (V r) (V s))
    (f : Γ →* rationalPoints G) (d : W →+ GenericLie ↥𝒪[l] G) : Prop :=
  MoyPrasadHom.IdentifiesDepthMembership f d J (Q.minimalCongruentMoyPrasad h₂ y)
    V (fun v => (Q.moyPrasadLie hG hQ h₂ y v).toAddSubgroup) ∧
    ∃ ψ : Q.BaseMoyPrasadHom hG hQ h₂ y r s,
      Function.Surjective ψ ∧
      ψ.ker = (Q.minimalCongruentMoyPrasad h₂ y s).subgroupOf (Q.minimalCongruentMoyPrasad h₂ y r) ∧
      MoyPrasadHom.Commutes f d φ ψ

/-- A comparison over the finite field that induces the prescribed upper
homomorphism after scalar extension. -/
def HasFiniteMoyPrasadRestriction
    {Γ W : Type u} [Group Γ] [AddCommGroup W]
    {J : Subgroup Γ} {R S : AddSubgroup W}
    (θ : rationalPoints G_L →* Γ) (δ : GenericLie Oₗ G_L →+ W)
    {r s : ℝ≥0} (φK : MoyPrasadHom J R S) : Prop :=
  ∃ ψ : Q.BaseMoyPrasadHom hG hQ h₂ y r s,
    Function.Surjective ψ ∧
    ψ.ker = (Q.minimalCongruentMoyPrasad h₂ y s).subgroupOf (Q.minimalCongruentMoyPrasad h₂ y r) ∧
    MoyPrasadHom.Commutes (θ.comp (rationalExtend l Kₗ G))
      (δ.comp (GenericLie.baseChangeMap ↥𝒪[l] Oₗ Kₗ G)) ψ φK

/-- Compatible coefficient actions on both sides of the upper comparison. -/
def HasEquivariantUpperMaps {Γ W : Type u} [Group Γ] [AddCommGroup W]
    {J : Subgroup Γ} {R S : AddSubgroup W}
    (θ : rationalPoints G_L →* Γ) (δ : GenericLie Oₗ G_L →+ W)
    (φK : MoyPrasadHom J R S) : Prop :=
  ∃ (σPoint : (Kₗ ≃ₐ[l] Kₗ) → Γ ≃* Γ) (σLie : (Kₗ ≃ₐ[l] Kₗ) → W →+ W)
    (aLie : (Kₗ ≃ₐ[l] Kₗ) → GenericLie Oₗ G_L →+ GenericLie Oₗ G_L)
    (bLie : (Kₗ ≃ₐ[l] Kₗ) → W →+ W),
    (∀ σ, Function.Semiconj id (aLie σ) (genericLieGaloisMap G σ)) ∧
    (∀ σ, Function.Semiconj id (bLie σ) (σLie σ)) ∧
    (∀ σ, Function.Semiconj θ (rationalConjugate l Kₗ G σ) (σPoint σ)) ∧
    (∀ σ, Function.Semiconj δ (aLie σ) (bLie σ)) ∧
    (∀ σ, MoyPrasadHom.Commutes (σPoint σ).toMonoidHom (σLie σ) φK φK)

/-- Filtered and equivariant upper data for descending a quotient
homomorphism at a finite-field point. -/
def HasFiniteMoyPrasadRestrictionData {Γ W : Type u} [Group Γ] [AddCommGroup W]
    {J : ℝ≥0 → Subgroup Γ} {V : ℝ≥0 → AddSubgroup W}
    (θ : rationalPoints G_L →* Γ) (δ : GenericLie Oₗ G_L →+ W)
    {r s : ℝ≥0} (φK : MoyPrasadHom (J r) (V r) (V s)) : Prop :=
  Function.Bijective θ ∧ Function.Bijective δ ∧
    MoyPrasadHom.IdentifiesDepthMembership θ δ Jₗ J (fun v => (Vₗ v).toAddSubgroup) V ∧
    Function.Surjective φK ∧ φK.ker = (J s).subgroupOf (J r) ∧
    HasEquivariantUpperMaps (l := l) (G := G) θ δ φK

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pull back a common upper comparison and descend it at the finite-field
point. -/
theorem finiteMoyPrasadRestriction_of_upper {r s : ℝ≥0} (hrs : r ≤ s)
    {Γ W : Type u} [Group Γ] [AddCommGroup W]
    {J : ℝ≥0 → Subgroup Γ} {V : ℝ≥0 → AddSubgroup W}
    (θ : rationalPoints G_L →* Γ) (δ : GenericLie Oₗ G_L →+ W)
    (hθ : Function.Bijective θ) (hδ : Function.Bijective δ)
    (hTop : MoyPrasadHom.IdentifiesDepthMembership θ δ Jₗ J (fun v => (Vₗ v).toAddSubgroup) V)
    (φK : MoyPrasadHom (J r) (V r) (V s))
    (hsurj : Function.Surjective φK) (hker : φK.ker = (J s).subgroupOf (J r))
    (hEquiv : HasEquivariantUpperMaps (l := l) (G := G) θ δ φK) :
    HasFiniteMoyPrasadRestriction Q hG hQ h₂ y θ δ (r := r) (s := s) φK := by
  obtain ⟨hJ, hV⟩ := hTop
  obtain ⟨σPoint, σLie, aLie, bLie, haLie, hbLie, hGalPoint, hGalLie, hGal⟩ := hEquiv
  obtain ⟨ψL, hψLs, hψLk, hψL⟩ := MoyPrasadHom.exists_commutes_of_bijective
    hθ hδ (hJ r) (hJ s) (hV r) (hV s) φK hsurj hker
  have hpoint g hg := (hJ r g).2 hg
  have hlie X hX := (hV r X).2 hX
  have hreflect X (_ : X ∈ (Vₗ r).toAddSubgroup) (hX : δ X ∈ V s) :=
    (hV s X).1 hX
  have hσ (σ : Kₗ ≃ₐ[l] Kₗ) :
      MoyPrasadHom.Commutes (rationalConjugate l Kₗ G σ).toMonoidHom
        (genericLieGaloisMap G σ) ψL ψL := by
    have hlieσ X := (congrArg δ (haLie σ X).symm).trans ((hGalLie σ X).trans (hbLie σ (δ X)))
    exact MoyPrasadHom.commutes_of_lifted_square
      (f' := (σPoint σ).toMonoidHom) (d' := σLie σ) hpoint hlie hpoint hlie hreflect
      (fun g => hGalPoint σ g) hlieσ hψL hψL (hGal σ)
  obtain ⟨ψ, hψs, hψk, hψ⟩ := Q.exists_baseMoyPrasadHom_of_galois hG hQ h₂ y hrs ψL hψLs hψLk hσ
  have hExtendPoints g hg :=
    (Q.rationalExtend_mem_moyPrasad_inLift_iff hG hQ h₂ y moyPrasadUnramifiedLiftTransport
      (B) r g).2 hg
  have hExtendLie X hX :=
    (Q.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hQ h₂ y moyPrasadUnramifiedLiftTransport
      (B) r X).2 hX
  exact ⟨ψ, hψs, hψk, MoyPrasadHom.commutes_comp hExtendPoints hExtendLie hψ hψL⟩

/-- Descend the filtered upper comparison supplied by the restriction data. -/
theorem finiteMoyPrasadRestriction_of_data {r s : ℝ≥0} (hrs : r ≤ s)
    {Γ W : Type u} [Group Γ] [AddCommGroup W]
    {J : ℝ≥0 → Subgroup Γ} {V : ℝ≥0 → AddSubgroup W}
    (θ : rationalPoints G_L →* Γ) (δ : GenericLie Oₗ G_L →+ W)
    (φK : MoyPrasadHom (J r) (V r) (V s))
    (hData : HasFiniteMoyPrasadRestrictionData (l := l) (G := G) Q y
      (J := J) (V := V) θ δ (r := r) (s := s) φK) :
    HasFiniteMoyPrasadRestriction Q hG hQ h₂ y θ δ (r := r) (s := s) φK := by
  obtain ⟨hθ, hδ, hTop, hsurj, hker, hEquiv⟩ := hData
  exact finiteMoyPrasadRestriction_of_upper Q hG hQ h₂ y hrs (J := J) (V := V)
    θ δ hθ hδ hTop φK hsurj hker hEquiv

/-- A finite-field restriction and a base-field restriction of the same
upper homomorphism give the required lower square. -/
theorem finiteMoyPrasadComparison_of_restriction {r s : ℝ≥0}
    {Γ₀ Γ W₀ W : Type u} [Group Γ₀] [Group Γ] [AddCommGroup W₀] [AddCommGroup W]
    {J₀ : ℝ≥0 → Subgroup Γ₀} {J : ℝ≥0 → Subgroup Γ}
    {V₀ : ℝ≥0 → AddSubgroup W₀} {V : ℝ≥0 → AddSubgroup W}
    {θ : rationalPoints G_L →* Γ} {δ : GenericLie Oₗ G_L →+ W}
    {φK : MoyPrasadHom (J r) (V r) (V s)}
    (hRestriction : HasFiniteMoyPrasadRestriction Q hG hQ h₂ y θ δ (r := r) (s := s) φK)
    {a : Γ₀ →* Γ} {c : W₀ →+ W}
    {φ : MoyPrasadHom (J₀ r) (V₀ r) (V₀ s)}
    {f : Γ₀ →* rationalPoints G} {d : W₀ →+ GenericLie ↥𝒪[l] G}
    (t : rationalPoints G ≃* rationalPoints G)
    (z : GenericLie ↥𝒪[l] G →ₗ[↥𝒪[l]] GenericLie ↥𝒪[l] G)
    {fLower : Γ₀ →* rationalPoints G} {dLower : W₀ →+ GenericLie ↥𝒪[l] G}
    (ht : t.toMonoidHom.comp f = fLower) (hz : z.toAddMonoidHom.comp d = dLower)
    (hF : MoyPrasadHom.IdentifiesDepthMembership a c J₀ J V₀ V)
    (hL : MoyPrasadHom.IdentifiesDepthMembership (θ.comp (rationalExtend l Kₗ G))
      (δ.comp (GenericLie.baseChangeMap ↥𝒪[l] Oₗ Kₗ G))
      (Q.minimalCongruentMoyPrasad h₂ y) J (fun v => (Q.moyPrasadLie hG hQ h₂ y v).toAddSubgroup) V)
    (hp : MoyPrasadHom.TowerTriangle f t (rationalExtend l Kₗ G) θ a)
    (hl : MoyPrasadHom.TowerTriangle d z (GenericLie.baseChangeMap ↥𝒪[l] Oₗ Kₗ G) δ c)
    (hBase : MoyPrasadHom.Commutes a c φ φK) :
    HasFiniteMoyPrasadComparisonAt Q hG hQ h₂ y J₀ V₀ φ fLower dLower := by
  obtain ⟨ψ, hψs, hψk, hLift⟩ := hRestriction
  obtain ⟨hDepth, hSquare⟩ :=
    MoyPrasadHom.comparison_of_common_upper t z ht hz hF hL hp hl hBase hLift
  exact ⟨hDepth, ψ, hψs, hψk, hSquare⟩

/-- Scalar extension in the two towers and the two restrictions of the
common upper comparison. -/
def HasFiniteMoyPrasadSquareData {r s : ℝ≥0}
    {Γ₀ Γ W₀ W : Type u} [Group Γ₀] [Group Γ] [AddCommGroup W₀] [AddCommGroup W]
    {J₀ : ℝ≥0 → Subgroup Γ₀} {J : ℝ≥0 → Subgroup Γ}
    {V₀ : ℝ≥0 → AddSubgroup W₀} {V : ℝ≥0 → AddSubgroup W}
    (θ : rationalPoints G_L →* Γ) (δ : GenericLie Oₗ G_L →+ W)
    (a : Γ₀ →* Γ) (c : W₀ →+ W)
    (φ : MoyPrasadHom (J₀ r) (V₀ r) (V₀ s)) (φK : MoyPrasadHom (J r) (V r) (V s))
    (f : Γ₀ →* rationalPoints G) (d : W₀ →+ GenericLie ↥𝒪[l] G)
    (t : rationalPoints G ≃* rationalPoints G)
    (z : GenericLie ↥𝒪[l] G →ₗ[↥𝒪[l]] GenericLie ↥𝒪[l] G)
    (fLower : Γ₀ →* rationalPoints G) (dLower : W₀ →+ GenericLie ↥𝒪[l] G) : Prop :=
  HasFiniteMoyPrasadRestriction Q hG hQ h₂ y θ δ (r := r) (s := s) φK ∧
    t.toMonoidHom.comp f = fLower ∧ z.toAddMonoidHom.comp d = dLower ∧
    MoyPrasadHom.IdentifiesDepthMembership a c J₀ J V₀ V ∧
    MoyPrasadHom.IdentifiesDepthMembership (θ.comp (rationalExtend l Kₗ G))
      (δ.comp (GenericLie.baseChangeMap ↥𝒪[l] Oₗ Kₗ G))
      (Q.minimalCongruentMoyPrasad h₂ y) J (fun v => (Q.moyPrasadLie hG hQ h₂ y v).toAddSubgroup) V ∧
    MoyPrasadHom.TowerTriangle f t (rationalExtend l Kₗ G) θ a ∧
    MoyPrasadHom.TowerTriangle d z (GenericLie.baseChangeMap ↥𝒪[l] Oₗ Kₗ G) δ c ∧
    MoyPrasadHom.Commutes a c φ φK

set_option maxHeartbeats 950000 in
/-- Form the comparison at the finite-field point from its square data. -/
theorem finiteMoyPrasadComparison_of_square_data {r s : ℝ≥0}
    {Γ₀ Γ W₀ W : Type u} [Group Γ₀] [Group Γ] [AddCommGroup W₀] [AddCommGroup W]
    {J₀ : ℝ≥0 → Subgroup Γ₀} {J : ℝ≥0 → Subgroup Γ}
    {V₀ : ℝ≥0 → AddSubgroup W₀} {V : ℝ≥0 → AddSubgroup W}
    {θ : rationalPoints G_L →* Γ} {δ : GenericLie Oₗ G_L →+ W}
    {a : Γ₀ →* Γ} {c : W₀ →+ W}
    {φ : MoyPrasadHom (J₀ r) (V₀ r) (V₀ s)} {φK : MoyPrasadHom (J r) (V r) (V s)}
    {f : Γ₀ →* rationalPoints G} {d : W₀ →+ GenericLie ↥𝒪[l] G}
    {t : rationalPoints G ≃* rationalPoints G}
    {z : GenericLie ↥𝒪[l] G →ₗ[↥𝒪[l]] GenericLie ↥𝒪[l] G}
    {fLower : Γ₀ →* rationalPoints G} {dLower : W₀ →+ GenericLie ↥𝒪[l] G}
    (hData : HasFiniteMoyPrasadSquareData Q hG hQ h₂ y θ δ a c φ φK f d t z fLower dLower) :
    HasFiniteMoyPrasadComparisonAt Q hG hQ h₂ y J₀ V₀ φ fLower dLower := by
  obtain ⟨hRestriction, ht, hz, hF, hL, hp, hl, hBase⟩ := hData
  exact finiteMoyPrasadComparison_of_restriction Q hG hQ h₂ y hRestriction t z ht hz hF hL hp hl hBase

end Langlands.Geometry.Building
