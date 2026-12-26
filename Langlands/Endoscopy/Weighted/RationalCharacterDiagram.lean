import Langlands.Endoscopy.Weighted.OrbitExpansion
import Langlands.Endoscopy.Weighted.HyperspecialClassSupport

/-! # Change of rational group in the absolute factor comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

variable {Γ S Y A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y] {x : MulAction.fixedPoints Γ Y}
  [CommGroup A] [MulDistribMulAction Γ A]
  {U V H J X' : Type*} [CommGroup U] [CommGroup V] [Group H] [Group J]
  [MulDistribMulAction Γ H] [MulAction Γ X'] {C : TorusComplex Γ U V}
  {B' : TwistedSpace J X'} {π : H →* J}
  {d : LieOrbitFactor S x A} {T : PinnedTorus C B' π} {i : OrbitEmbedding d T}
  {Uₐ Vₐ G Gbar X I : Type*} [CommGroup Uₐ] [CommGroup Vₐ] [Group G] [Group Gbar]
  {Cₐ : TorusComplex Γ Uₐ Vₐ} {πₐ : H →* Gbar} {F : TorusAbelianization Cₐ G πₐ}
  {G' : Type*} [Group G']

namespace TorusAbelianization

/-- Precompose only the map of rational points into the geometric group. -/
def along (F : TorusAbelianization Cₐ G πₐ) (u : G' →* G) : TorusAbelianization Cₐ G' πₐ :=
  { F with rat := F.rat.comp u }

variable {W D₀ D₁ : Type*} [Group W] [CommGroup D₀] [CommGroup D₁]
  {D : TorusComplex W D₀ D₁} {P : TorusComplex.Pairing Cₐ D} {y : (W → D₀) × D₁}
  {ω : G →* ℂˣ}

omit [TopologicalSpace Γ] in
theorem HasParameter.along (h : F.HasParameter ω P y) (u : G' →* G) :
    (F.along u).HasParameter (ω.comp u) P y := ⟨h.1, fun g => h.2 (u g)⟩

end TorusAbelianization

namespace OrbitExpansion

variable {z : I → Y} {e : I → G} {e₀ : G}

/-- Transfer an expansion to an isomorphic rational group without changing
    the central shift, the stabilizer element, or the transporters. -/
def alongEquiv (m : OrbitExpansion i F z e e₀) (v : G ≃* G') :
    OrbitExpansion i (F.along v.symm.toMonoidHom) z (v ∘ e) (v e₀) where
  b := m.b
  fixed := m.fixed
  shift := m.shift
  base := (congrArg F.rat (v.symm_apply_apply e₀)).trans m.base
  point k := by
    obtain ⟨g, hg, he⟩ := m.point k
    exact ⟨g, hg, (congrArg F.rat (v.symm_apply_apply (e k))).trans he⟩

variable {W U' V' L M G₁ X₁ : Type*} [Group W] [TopologicalSpace W] [CommGroup U'] [CommGroup V']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [Group G₁] {B₁ : TwistedSpace G₁ X₁} {D : TorusComplex W U' V'} {ρ : L →* M}
  {R S₀ V₀ Y₀ : Type*} [Group R] [Group S₀] [MulAction R V₀] [MulAction R Y₀]
  {l : RationalLifts Γ S R} {j : R →* G}
  {Vᵣ Rbar : Type*} [CommGroup Vᵣ] [Group Rbar] [MulDistribMulAction Γ Rbar]
  {Cᵣ : TorusComplex Γ A Vᵣ} {N : AbelianLift d l Cᵣ Rbar}
  {Bₐ Nₐ Bᵣ Nᵣ : Type*} [CommGroup Bₐ] [CommGroup Nₐ] [CommGroup Bᵣ] [CommGroup Nᵣ]
  {Dₐ : TorusComplex W Bₐ Nₐ} {Dᵣ : TorusComplex W Bᵣ Nᵣ}
  {Pₐ : TorusComplex.Pairing Cₐ Dₐ} {Q : TorusComplex.Pairing Cᵣ Dᵣ}
  {P : TorusComplex.Pairing C D} {ω : G →* ℂˣ}
  {Z : WeilTorus D ρ}

/-- The three duality squares are unchanged if the inclusion and parameter
    are expressed via a compatible map from another rational group. -/
def CharacterDiagram.along (b : CharacterDiagram i F N j P Pₐ Q Z ω) (u : G' →* G)
    (j' : R →* G') (hj : ∀ a, u (j' a) = j a)
    (ω' : G' →* ℂˣ) (hω : ω' = ω.comp u) :
    CharacterDiagram i (F.along u) N j' P Pₐ Q Z ω' where
  inc := { b.inc with rational := fun a => (congrArg F.rat (hj a)).trans (b.inc.rational a) }
  q := b.q
  ambient := b.ambient
  lc := b.lc
  r := b.r
  eqv := b.eqv
  killed := b.killed
  regular := b.regular
  twisted := b.twisted
  fixedDual := b.fixedDual
  fixed := b.fixed
  β := b.β
  lie := b.lie
  α := b.α
  parameter := hω.symm ▸ b.parameter.along u
  s := b.s
  θ := b.θ
  projection := b.projection
  t := b.t
  twist := b.twist
  relation := b.relation
  weyl := b.weyl
  adjoint := b.adjoint
  lie_character := b.lie_character

end OrbitExpansion
end Langlands.Endoscopy.Weighted

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

open GroupScheme CharZeroLocalField

universe u v w t e l a b

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type a} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {P : InducedRegular.{u,v,w,t,e,l} F} {T : HyperspecialTwistData M B} (L : RationalLevi P T)

namespace RationalLevi

/-- Identify the actual rational points with their image in the ambient group. -/
def equiv : rationalPoints G ≃* P.M :=
  MulEquiv.ofBijective (L.f.codRestrict P.M (fun x => by rw [← L.image]; exact ⟨x, rfl⟩))
    ⟨fun _ _ h => L.injective (congrArg Subtype.val h), by
      intro a
      obtain ⟨x, hx⟩ := show a.val ∈ L.f.range from L.image.symm ▸ a.property
      exact ⟨x, Subtype.ext hx⟩⟩

theorem equiv_val (x : rationalPoints G) : (L.equiv x).val = L.f x := rfl

theorem symm_apply {x : rationalPoints G} {a : P.M} (h : a.val = L.f x) :
    L.equiv.symm a = x := L.equiv.symm_apply_eq.mpr (Subtype.ext h)

end RationalLevi
end Langlands.Endoscopy.Weighted.Unramified
