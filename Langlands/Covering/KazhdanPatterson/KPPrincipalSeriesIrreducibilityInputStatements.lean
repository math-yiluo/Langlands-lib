import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.Covering.KazhdanPatterson.TorusWeylTwist
import Langlands.GroupTheory.MaximalCommutativeSubgroup
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # Inputs to the root-character irreducibility criterion for genuine principal series -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- The inverse of the Hilbert pairing, or of its inverse, is antisymmetric. -/
theorem inverseHilbertPairing_mul_swap {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (x y : Fˣ) :
    H⁻¹ x y * H⁻¹ y x = 1 := by
  rcases hH with h | h <;> rw [h]
  · change (KTheory.hilbertNormResidue hζ x y)⁻¹ * (KTheory.hilbertNormResidue hζ y x)⁻¹ = 1
    rw [← mul_inv_rev, KTheory.hilbertNormResidue_mul_swap, inv_one]
  · simpa only [inv_inv, KTheory.hilbertNormResiduePairing_apply] using
      KTheory.hilbertNormResidue_mul_swap hζ x y

/-- Consequence of Kazhdan–Patterson, Theorem I.2.6, used in the proof of Corollary I.2.8.
For the parameter `c` cover with the normalized diagonal section, let `ω₁'`, `ω₂'` be
continuous genuine characters of a maximal abelian subgroup `Ω` of the covered torus, with
restrictions `ω₁`, `ω₂` to the centre of the covered torus. If every positive-root character of
`ω₁` differs from the residue-normalized absolute value and from its inverse, and `ω₂` is the
twist of `ω₁` by a Weyl element, the genuine principal series induced from `ω₁'` and from `ω₂'`
are isomorphic. -/
def KPPrincipalSeriesWeylTranslateStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y),
    0 < r →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    let hσ (t v : Fin r → Fˣ) : σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H c (fun i => hψ (TypeARoot.simple i))
        (inverseHilbertPairing_mul_swap hζ H hH) t v
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ))
      (hΩ : GroupTheory.IsMaximalCommutative Ω) (ω₁' ω₂' : Ω →* ℂˣ),
    letI : TopologicalSpace σ.Extension := D.topology
    let hΩι := fun a =>
      hΩ.center_le (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
    let ω₁ := ω₁'.comp (Subgroup.inclusion hΩ.center_le)
    let ω₂ := ω₂'.comp (Subgroup.inclusion hΩ.center_le)
    Continuous ω₁' → Continuous ω₂' →
    ∀ (hω₁ : ∀ a, ω₁' ⟨_, hΩι a⟩ = ε.val a) (hω₂ : ∀ a, ω₂' ⟨_, hΩι a⟩ = ε.val a),
      (∀ i j : Fin r, i < j →
        let χα := kpRootPowerCharacter σ H c n hA hσ ω₁ i j
        χα ≠ kpAbsoluteValueCharacter F ∧ χα ≠ (kpAbsoluteValueCharacter F)⁻¹) →
      ∀ (w : Equiv.Perm (Fin r)) (g : σ.Extension)
        (hg : projection σ g = GeneralLinear.permutation r F w),
        kpWeylTwist σ hg ω₁ = ω₂ →
        Nonempty ((kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₁' hω₁).obj ≅
          (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₂' hω₂).obj)

/-- For the parameter `c` cover with the normalized diagonal section, the genuine principal
series induced from a continuous genuine character `ω'` of a maximal abelian subgroup of the
covered torus has a one-dimensional space of endomorphisms when every positive-root character
of the restriction of `ω'` to the centre of the covered torus differs from the
residue-normalized absolute value and from its inverse. -/
def KPPrincipalSeriesEndomorphismStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y),
    0 < r →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    let hσ (t v : Fin r → Fˣ) : σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H c (fun i => hψ (TypeARoot.simple i))
        (inverseHilbertPairing_mul_swap hζ H hH) t v
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ))
      (hΩ : GroupTheory.IsMaximalCommutative Ω) (ω' : Ω →* ℂˣ),
    letI : TopologicalSpace σ.Extension := D.topology
    let hΩι := fun a =>
      hΩ.center_le (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
    let ω := ω'.comp (Subgroup.inclusion hΩ.center_le)
    Continuous ω' →
    ∀ (hω : ∀ a, ω' ⟨_, hΩι a⟩ = ε.val a),
      (∀ i j : Fin r, i < j →
        let χα := kpRootPowerCharacter σ H c n hA hσ ω i j
        χα ≠ kpAbsoluteValueCharacter F ∧ χα ≠ (kpAbsoluteValueCharacter F)⁻¹) →
      Module.rank ℂ ((kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω' hω).obj ⟶
        (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω' hω).obj) = 1

/-- Kazhdan–Patterson's use of Bernstein–Zelevinsky 2.4 in the proof of Corollary I.2.8, for a
cover of `GL_r` by the `n`-th roots of unity given by any central cocycle with a local splitting
topology. A genuine smooth quotient of the genuine principal series induced from a continuous
genuine character of a maximal abelian subgroup of the covered torus is zero if its normalized
Jacquet module for the covered Borel subgroup is zero. -/
def KPPrincipalSeriesQuotientJacquetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ))
    (hΩ : GroupTheory.IsMaximalCommutative Ω) (ω' : Ω →* ℂˣ),
    letI : TopologicalSpace σ.Extension := D.topology
    let hΩι := fun a =>
      hΩ.center_le (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
    Continuous ω' →
    ∀ (hω : ∀ a, ω' ⟨_, hΩι a⟩ = ε.val a)
      (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε)
      (f : kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω' hω ⟶ Y),
      Function.Surjective (SmoothRep.hom f.hom) →
      Subsingleton ((kpNormalizedJacquet.{u, u} σ D hn ε (BlockShape.singletons r)).obj Y).obj →
      Subsingleton Y.obj

end Langlands.KazhdanPatterson
