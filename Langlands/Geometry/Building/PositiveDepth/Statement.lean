import Langlands.Geometry.Building.PositiveDepth.Definitions

/-!
# The positive-depth consumer for parahoric-building data

`PositiveDepthConsumerStatement` states, for parahoric-building data satisfying the apartment
axioms of a connected reductive group over a nonarchimedean local field, every point `x` of the
apartment and strictly positive depths:

* (a) under each alternative of KP §13.5, `P_{x,s}` is normal in `P_{x,r}`, the quotient
  `P_{x,r}/P_{x,s}` is finite and commutative, and a surjective homomorphism
  `φ : P_{x,r} → 𝔤_{x,r}/𝔤_{x,s}` with kernel `P_{x,s}` (KP Theorem 13.5.1 (1)) induces an
  isomorphism between the two quotients;
* (c) composition with `φ` is an isomorphism from the additive characters of
  `𝔤_{x,r}/𝔤_{x,s}` onto the characters of `P_{x,r}` trivial on `P_{x,s}`;
* (b) at every depth `r > 0`, `P_{x,r}/P_{x,r+} ≅ 𝔤_{x,r}/𝔤_{x,r+}` through a homomorphism
  `φ_r`, and `𝔤_{x,r}/𝔤_{x,r+}` is a finite-dimensional vector space over the residue field
  (KP §13.6);
* (d) for a nontrivial additive character `ψ` of the residue field, `Y ↦ (g ↦ ψ⟨Y, φ_r(g)⟩)`,
  with the Library's residue pairing, induces a bijection from `𝔤*_{x,-r}/𝔤*_{x,(-r)+}` onto the
  characters of `P_{x,r}` trivial on `P_{x,r+}`.

`MoyPrasadLieLeftContinuityStatement` states that `r ↦ 𝔤_{x,r}` is constant on an interval
`(s, r]` to the left of every `r > 0`. `PositiveDepthConsumerReductionStatement` says that
`MinimalCongruentMoyPrasadIsomorphismStatement`, `MoyPrasadLieSpanStatement`,
`MoyPrasadLiePeriodicStatement` and `MoyPrasadLieLeftContinuityStatement` imply the consumer
statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- **The positive-depth consumer.** Let `F` be a nonarchimedean local field, `G` an affine
group over `F`, `P` parahoric-building data for `G` satisfying the apartment axioms (so `G` is
connected reductive) and `x` a point of its apartment. Let `P_{x,r}` be the Moy–Prasad groups of
the minimal congruent filtration, `𝔤_{x,r} = Lie(𝒢_{x,r})` the lattices of the models chosen from
`hG`, and `L` the `LieFiltrationData` of KP 13.3.3 built from the models chosen from `hZ` and `hU`.

(a), (c) For `0 < r ≤ s` satisfying one of the three alternatives of KP §13.5, `P_{x,s}` is normal
in `P_{x,r}`, `P_{x,r}/P_{x,s}` is commutative, both `P_{x,r}/P_{x,s}` and `𝔤_{x,r}/𝔤_{x,s}` are finite
of the same cardinality, and some surjective homomorphism `φ : P_{x,r} → 𝔤_{x,r}/𝔤_{x,s}` with
kernel `P_{x,s}` induces an isomorphism `P_{x,r}/P_{x,s} ≃ 𝔤_{x,r}/𝔤_{x,s}`, under which `χ ↦ χ ∘ φ`
is a group isomorphism from the additive characters of `𝔤_{x,r}/𝔤_{x,s}` onto the characters
`P_{x,r} → ℂˣ` trivial on `P_{x,s}`.

(b), (d) `L` is periodic, and for every `r > 0`: `P_{x,r+}` is normal in `P_{x,r}`; some surjective
homomorphism `φ_r : P_{x,r} → 𝔤_{x,r}/𝔤_{x,r+}` with kernel `P_{x,r+}` induces an isomorphism of
the quotients; `𝔤_{x,r}/𝔤_{x,r+}` is additively isomorphic to `𝔣ⁿ` for some `n`, the action of
`𝒪` becoming the action through the residue map; `𝔤_{x,r}` is the real-depth lattice of `L` at
`r = -(-r)`, and the identity on representatives is an isomorphism `κ` from
`𝔤_{x,r}/𝔤_{x,r+}` onto the graded piece `L.gradedLie x (-(-r))`. For every nontrivial additive
character `ψ` of the residue field, put `χ_Y(g) = ψ⟨Y, κ(φ_r(g))⟩` for `Y ∈ 𝔤*_{x,-r}`, with the
residue pairing `L.gradedLieDualPairing`. Then `Y ↦ χ_Y` induces a bijection from
`𝔤*_{x,-r}/𝔤*_{x,(-r)+}` (`L.dualGradedLie x (-r)`, the class of `Y` being
`L.dualGradedLieProjection x (-r) Y`) onto the characters of `P_{x,r}` trivial
on `P_{x,r+}`. -/
def PositiveDepthConsumerStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (hG : MoyPrasadModelStatement.{u}) (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u})
    (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment),
    (∀ r s : ℝ≥0, 0 < r → r ≤ s → MoyPrasadAlternative F G r s →
      let H := P.positiveDepthGroup x r
      let N := (P.positiveDepthGroup x s).subgroupOf H
      let Q := P.positiveDepthLieQuotient hG hP x r s
      ∃ hN : N.Normal,
        letI : N.Normal := hN
        (∀ a b : H ⧸ N, a * b = b * a) ∧ Finite (H ⧸ N) ∧ Finite Q ∧
        Nat.card (H ⧸ N) = Nat.card Q ∧
        ∃ φ : H →* Multiplicative Q,
          Function.Surjective φ ∧ φ.ker = N ∧
          (∃ e : H ⧸ N ≃* Multiplicative Q, ∀ g : H, e (g : H ⧸ N) = φ g) ∧
          ∃ T : AddChar Q ℂ ≃* HarishChandraSchwartz.characterAnnihilator N,
            ∀ (ψ : AddChar Q ℂ) (g : H),
              (((T ψ : H →* ℂˣ) g : ℂˣ) : ℂ) = ψ (Multiplicative.toAdd (φ g))) ∧
    let L := P.positiveDepthLieData hZ hU hP
    ∃ hL : L.IsPeriodic, ∀ r : ℝ≥0, 0 < r →
      let H := P.positiveDepthGroup x r
      let N := (P.positiveDepthGroupPlus x r).subgroupOf H
      let V := P.positiveDepthGradedLie hG hP x r
      let 𝔤r := (P.positiveDepthLie hG hP x r).toAddSubgroup
      ∃ hN : N.Normal, ∃ φ : H →* Multiplicative V,
        Function.Surjective φ ∧ φ.ker = N ∧
        (letI : N.Normal := hN
          ∃ e : H ⧸ N ≃* Multiplicative V, ∀ g : H, e (g : H ⧸ N) = φ g) ∧
        (∃ (n : ℕ) (E : V ≃+ (Fin n → 𝓀[F])), ∀ (a : 𝒪[F]) (X Y : 𝔤r),
          (Y : GenericLie 𝒪[F] G) = a • (X : GenericLie 𝒪[F] G) →
            E (QuotientAddGroup.mk Y) = IsLocalRing.residue 𝒪[F] a • E (QuotientAddGroup.mk X)) ∧
        (∀ X : GenericLie 𝒪[F] G,
          X ∈ P.positiveDepthLie hG hP x r ↔ X ∈ L.lieFiltrationReal x (-(-(r : ℝ)))) ∧
        ∃ κ : V ≃+ L.gradedLie x (-(-(r : ℝ))),
          (∀ (X : 𝔤r) (X' : L.lieFiltrationReal x (-(-(r : ℝ)))),
            (X : GenericLie 𝒪[F] G) = X' →
              κ (QuotientAddGroup.mk X) = Submodule.Quotient.mk X') ∧
          ∀ ψ : AddChar 𝓀[F] ℂ, ψ ≠ 1 →
            ∃ e : L.dualGradedLie x (-(r : ℝ)) ≃ HarishChandraSchwartz.characterAnnihilator N,
              ∀ (Y : L.dualLieFiltration x (-(r : ℝ))) (g : H),
                (((e (L.dualGradedLieProjection x (-(r : ℝ)) Y) : H →* ℂˣ) g : ℂˣ) : ℂ) =
                  ψ (L.gradedLieDualPairing hL x (-(r : ℝ)) Y (κ (Multiplicative.toAdd (φ g))))

/-- **Left continuity of the lattices `𝔤_{x,r}` (KP §13.3.1 with the corrected §1.6).** For
parahoric-building data `P` satisfying the apartment axioms, every point `x` and every `r > 0`,
the lattices `𝔤_{x,u} = Lie(𝒢_{x,u})` of the models chosen from `hG` are constant on an interval
to the left of `r`: there is `s < r` with `𝔤_{x,u} = 𝔤_{x,r}` for all `s < u ≤ r`. Equivalently,
the filtration `r ↦ 𝔤_{x,r}` has `𝔤_{x,r} = ⋂_{u<r} 𝔤_{x,u}` and no jumps accumulating to `r` from
the left. -/
def MoyPrasadLieLeftContinuityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r : ℝ≥0), 0 < r →
      ∃ s : ℝ≥0, s < r ∧ ∀ u : ℝ≥0, s < u → u ≤ r →
        P.moyPrasadLie hG hP h x u = P.moyPrasadLie hG hP h x r

/-- **Reduction of the positive-depth consumer.** KP Theorem 13.5.1 (1) for the constructed
groups and lattices (`MinimalCongruentMoyPrasadIsomorphismStatement`), the description of
`𝔤_{x,r}` in KP 13.3.3 (`MoyPrasadLieSpanStatement`), the periodicity of KP 13.3.1
(`MoyPrasadLiePeriodicStatement`) and the left continuity of `r ↦ 𝔤_{x,r}`
(`MoyPrasadLieLeftContinuityStatement`) imply `PositiveDepthConsumerStatement`. -/
def PositiveDepthConsumerReductionStatement : Prop :=
  MinimalCongruentMoyPrasadIsomorphismStatement.{u} → MoyPrasadLieSpanStatement.{u} →
    MoyPrasadLiePeriodicStatement.{u} → MoyPrasadLieLeftContinuityStatement.{u} →
      PositiveDepthConsumerStatement.{u}

end Langlands.Geometry.Building
