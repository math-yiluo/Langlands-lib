import Langlands.Endoscopy.Rigid.Cohomology
import Langlands.Endoscopy.Rigid.GerbeStatement

/-! # Basic properties of `H¹(u → W, Z → G)` (Kaletha 2016, §3.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u v

/-- The inflation–restriction sequence (3.5) at its first two terms, for any extension `W` of
`Γ` by `u`, any Galois group `G` (the `K`-points of an algebraic group) and any central,
Galois-stable subgroup `Z`: inflation `H¹(Γ, G) → H¹(u → W, Z → G)` is injective, and its image
is the set of classes whose restriction to `u` is trivial. -/
def InflationRestrictionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K] (W : UExtension F K)
    (G : Type v) [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) (hZσ : ∀ (σ : K ≃ₐ[F] K) (g : G), g ∈ Z → σ • g ∈ Z),
    Function.Injective (inflation (Z := Z) W : LocallyConstantH1 (K ≃ₐ[F] K) G → RigidH1 W G Z) ∧
    ∀ x : RigidH1 W G Z, (restriction W hZ hZσ x).val = 1 ↔ x ∈ Set.range (inflation W)

/-- Lemma 3.3: for commutative `G`, the sequence (3.5) is exact at `Hom(u, Z)^Γ`, the next map
being `φ ↦ φ(ξ)` followed by `H²(Γ, Z) → H²(Γ, G)`. An invariant algebraic `φ` is the
restriction of a class exactly when `φ ∘ ξ_s` is a coboundary with values in `G`, for the
cocycle `ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹` of a continuous section `s`. -/
def TransgressionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K] (W : UExtension F K)
    (s : (K ≃ₐ[F] K) → W.carrier) (ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K),
    Continuous s → (∀ σ, W.proj (s σ) = σ) →
    (∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) →
    ∀ (G : Type v) [CommGroup G] [MulDistribMulAction (K ≃ₐ[F] K) G],
      (∀ g : G, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g) →
    ∀ (Z : Subgroup G) (hZσ : ∀ (σ : K ≃ₐ[F] K) (g : G), g ∈ Z → σ • g ∈ Z)
      (φ : InvariantHom F K Z),
      φ ∈ Set.range (restriction W (fun g _ => Subgroup.mem_center_iff.mpr fun h => mul_comm h g)
        hZσ) ↔
        IsTwoCoboundary fun σ τ => φ.val (ξ σ τ)

/-- Lemma 3.4: `H¹(u → W, Z → G)` is finite for an affine algebraic group `G` over a local field
of characteristic `0` and a finite central subgroup `Z`. -/
def RigidH1FiniteStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K) (G Z : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G) [Mono z.hom.hom],
      IsCentral z → IsFinite Z.X.hom → Finite (SchemeRigidH1 W z)

/-- Proposition 3.5: `H¹(u → W, Z → S) = 0` for a split torus `S` and a finite subgroup `Z`, for
the canonical extension `W`. -/
def SplitTorusVanishingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (Z : GroupScheme (Spec (CommRingCat.of F)))
      (z : Z ⟶ S.toGrp) [Mono z.hom.hom],
      IsSplitTorus S.toGrp → IsFinite Z.X.hom → Subsingleton (SchemeRigidH1 W z)

/-- Proposition 3.6, middle column and surjectivity of `a`, with the published proof completed
in the author's errata: for the canonical extension, an affine algebraic group `G`, a finite
central subgroup `Z` and a homomorphism `q : G → Ḡ` inducing `G(K)/Z(K) ≅ Ḡ(K)` (as the quotient
`Ḡ = G/Z` does over the separably closed field `K` of characteristic `0`), the map
`a : H¹(u → W, Z → G) → H¹(Γ, Ḡ)` is surjective onto the classes with a locally constant
representative, and its fibre over the neutral class is the image of `H¹(u → W, Z → Z)`. -/
def QuotientMapStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ (G Z Q : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G) [Mono z.hom.hom], IsCentral z →
      IsFinite Z.X.hom → ∀ (q : G ⟶ Q),
      Function.Surjective (G.affinePointsTarget q (CommAlgCat.of F K)) →
      ∀ (hker : ∀ g : G.affinePoints (CommAlgCat.of F K),
          G.affinePointsTarget q (CommAlgCat.of F K) g = 1 ↔ g ∈ pointSubgroup K z),
      (∀ y : LocallyConstantH1 (K ≃ₐ[F] K) (Q.affinePoints (CommAlgCat.of F K)),
        ∃ x : SchemeRigidH1 W z,
          schemeToQuotient W z q (fun x => (hker _).mpr ⟨x, rfl⟩) x = y.val) ∧
      ∀ x : SchemeRigidH1 W z,
        schemeToQuotient W z q (fun x => (hker _).mpr ⟨x, rfl⟩) x = neutral _ _ ↔
          x ∈ Set.range (schemeMap W (𝟙 Z) z z (𝟙 Z) (by simp))

end Langlands.Endoscopy.Rigid
