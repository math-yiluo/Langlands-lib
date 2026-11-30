import Langlands.Global.AdelicIntertwiningInvertedRootExpansionStatement
import Langlands.Global.AdelicIntertwiningInvertedElementaryChain
import Langlands.Global.AdelicIntertwiningRootFactorizationAssembly

/-! # Inverted-root expansion of intertwining operators from continuation and cocycle inputs

Bernstein–Lapid §8.6, number field case: `IntertwiningInvertedRootExpansionStatement` follows
from the meromorphic continuation of intertwining operators
(`IntertwiningMeromorphicContinuationStatement`) and their cocycle relation
(`IntertwiningCocycleStatement`). The Weyl element is decomposed into elementary steps whose
roots pull back to roots inverted by it (`intertwiningInvertedElementaryChain`), and the
continued expansions of the steps are composed by the cocycle relation; the coefficients of
each step are invariant under the kernel of one root form, which pulls back to the kernel of
the root form of an inverted root. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

section Poles

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {κ : Type*} {L : κ → X →ₗ[ℂ] ℂ}
  {R : Set κ} {D : Set X} {f : X → ℂ}

/-- A root factor has poles along the hyperplanes of the allowed root forms: an entire factor
has none, and an invariant factor has them by the one-variable criterion. -/
theorem IsRootFactorOn.hasRootHyperplanePoles (hf : IsRootFactorOn L R D f) :
    HasRootHyperplanePoles L R f D := by
  rcases hf with hent | ⟨hm, β, hβ, hinv⟩
  · exact hasRootHyperplanePoles_of_differentiable hent
  · exact hasRootHyperplanePoles_of_kernel_invariant hm hβ hinv

/-- A function with a root factorization on `D` has poles along the hyperplanes of the allowed
root forms on `D`. -/
theorem HasRootFactorizationOn.hasRootHyperplanePoles (hf : HasRootFactorizationOn L R D f) :
    HasRootHyperplanePoles L R f D := by
  obtain ⟨J, n, fac, hfac, hsum⟩ := hf
  exact (HasRootHyperplanePoles.finset_sum Finset.univ fun j _ =>
    HasRootHyperplanePoles.finset_prod Finset.univ fun t _ =>
      (hfac j t).hasRootHyperplanePoles).congr fun x hx => (hsum x hx).symm

end Poles

end Langlands.Analysis.Meromorphic

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The inputs of the inverted-root expansion: meromorphic continuation and cocycle relation
of intertwining operators. -/
def IntertwiningInvertedRootExpansionAssemblyStatement : Prop :=
  IntertwiningMeromorphicContinuationStatement.{u} → IntertwiningCocycleStatement.{u} →
    IntertwiningInvertedRootExpansionStatement.{u}

/-- **Inverted-root expansion of intertwining operators from its inputs** (Bernstein–Lapid
§8.6). Decompose the Weyl element of `n` into elementary steps whose roots pull back to roots
inverted by `n`, and compose the continued expansions of the steps by the cocycle relation. -/
theorem intertwiningInvertedRootExpansion_of_inputs :
    IntertwiningInvertedRootExpansionAssemblyStatement.{u} := by
  intro hIC hCO F _ _ G _ _ _ fam _ _ K h₀ hKmax hLevi N d rho hsmooth hrho I' J n c π hW hπ
    φ' hφ'
  have hK : ∀ J₀ : StandardIndex F G fam.i fam.ν, IsIwasawaCompact (fam.p J₀) K :=
    fam.isIwasawaCompact_of_minimal h₀
  have hG := fam.connectedReductive
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  obtain ⟨m, Js, ws, cs, W, C, πs, hlast, hW0, hC0, hrec, hπs, hmuls, hws, hsteps, Rid, hid⟩ :=
    intertwiningInvertedElementaryChain F G fam K hK I' J n c π hKmax hW hπ
  -- finite dimensionality of the parameter spaces
  have hfdJ : ∀ J₀ : StandardIndex F G fam.i fam.ν,
      FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P J₀)) := fun J₀ => by
    have := ((fam.rootPresentation J₀).rationalCharacters_free_finite hG).2
    exact Module.Finite.base_change ℤ ℂ _
  -- the partial composites present elements of `W(P_{I'}, P_{J' t})`
  have hWC : ∀ t : Fin (m + 1), IsWeylConjugation (fam.p I') (fam.l I')
      (fam.p ((Fin.cons I' Js : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
      (fam.l ((Fin.cons I' Js : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)) (W t)
      (C t) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      rw [hW0, hC0]
      exact isWeylConjugation_one_id
    | succ t ih =>
      rw [(hrec t).1, (hrec t).2]
      exact ih.comp (hws t)
  -- induction along the chain
  have key : ∀ t : Fin (m + 1), ∀ ψ : AdelicGroupPoints F G → ℂ,
      IsAutomorphicFunctionOn F G hsmooth hcalc
          (parabolicQuotientSubgroup F (fam.p I') (fam.iU I') (fam.l I'))
          (K.comap (ofInfinite F G).toMonoidHom) rho ψ →
      HasRootFactorizedExpansion
        ((fam.rootPresentation I').rootFunctional
          (fam.isCompatible I').splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1)
        (fam.invertedRoots I' n)
        (fun R₀ mu => (fam.rootPresentation I').IsRegularParameter
          (fam.isCompatible I').splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 R₀ mu)
        (IsAutomorphicFunctionOn F G hsmooth hcalc
          (parabolicQuotientSubgroup F
            (fam.p ((Fin.cons I' Js : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
            (fam.iU ((Fin.cons I' Js : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
            (fam.l ((Fin.cons I' Js : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)))
          (K.comap (ofInfinite F G).toMonoidHom) rho)
        (fun mu g => (hK I').intertwiningOperator (hK _) (fam.iU I') (fam.l I') (fam.iU _)
          (C t) (πs t) (W t) ψ mu g) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro ψ hψ
      have hinvU : IsLeftInvariantUnder F G
          (parabolicUnipotentImage F (fam.p I') (fam.iU I')) ψ :=
        fun x hx g => hψ.1 x (Subgroup.mem_sup_left hx) g
      refine hasRootFactorizedExpansion_of_eq hψ fun mu g => ?_
      rw [hW0, hC0]
      exact (hK I').intertwiningOperator_one_self (fam.iU I') (fam.rootPresentation I')
        (πs 0) (hπs 0) (fam.isUnipotentRadical I') ψ hinvU mu g
    | succ t ih =>
      intro ψ hψ
      have hWCt := hWC t.castSucc
      have := hWCt.isIso
      obtain ⟨We, hWe⟩ := exists_weylParameter_linearEquiv (F := F) (fam.l I')
        (fam.l ((Fin.cons I' Js : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc))
        (fam.isCompatible I').levi (fam.isCompatible _).levi (C t.castSucc) (πs t.castSucc)
        (hπs t.castSucc)
      have hWe' : ∀ x, We x = weylParameter (fam.l I') (C t.castSucc) (πs t.castSucc) x :=
        fun x => LinearMap.congr_fun hWe x
      obtain ⟨α, -, ⟨Rinv, hinvS⟩, β, hβ, hβα⟩ := hsteps t
      refine HasRootFactorizedExpansion.step We
        ((fam.rootPresentation _).rootFunctional
          (fam.isCompatible _).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 α)
        (RegY := fun R₀ mu => (fam.rootPresentation
          ((Fin.cons I' Js : Fin (m + 1) → StandardIndex F G fam.i fam.ν)
            t.castSucc)).IsRegularParameter
          (fam.isCompatible _).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 R₀ mu)
        (S := fun mu χ g => (hK _).intertwiningOperator (hK _) (fam.iU _) (fam.l _)
          (fam.iU _) (cs t) (πs t.succ) (ws t) χ mu g)
        (fun hle h α hα => hle.trans_lt (h α hα))
        (fun R₀ ν => exists_isOpen_regular_and_translate _ _ _ R₀ ν)
        ⟨β, hβ, fun ν hν => by rw [hWe']; exact hβα ν hν⟩ (ih ψ hψ)
        (fun χ hχ => hIC F G _ _ _ _ _ _ _ (fam.p _) (fam.iU _) (fam.l _) (fam.a _)
          (fam.rootPresentation _) _ _ (fam.p _) (fam.iU _) (fam.l _) (πs t.succ) (ws t)
          (cs t) hG (fam.isUnipotentRadical _) (fam.isCompatible _).parabolic
          (fam.isUnipotentRadical _) (fam.isCompatible _).levi (hmuls t.succ) (hπs t.succ)
          (hws t) K (hK _) (hK _) rho hsmooth hcalc χ hKmax hrho hχ)
        (fun χ _ => ⟨Rinv, fun mu nu h1 h2 h3 g => hinvS mu nu h1 h2 h3 χ g⟩)
        (hIC F G _ _ _ _ _ _ _ (fam.p I') (fam.iU I') (fam.l I') (fam.a I')
          (fam.rootPresentation I') _ _ (fam.p _) (fam.iU _) (fam.l _) (πs t.succ) (W t.succ)
          (C t.succ) hG (fam.isUnipotentRadical I') (fam.isCompatible _).parabolic
          (fam.isUnipotentRadical _) (fam.isCompatible _).levi (hmuls t.succ) (hπs t.succ)
          (hWC t.succ) K (hK _) (hK _) rho hsmooth hcalc ψ hKmax hrho hψ) ?_
      intro k χ a D hχ ha hag₀ k' ξ b D' hb hagS k'' ζ cc D'' hc hag₁ x hx hxD' g
      have hag₁' := hag₁
      simp only [(hrec t).1, (hrec t).2] at hag₁'
      have hrel := hCO F G _ _ _ _ _ _ _ _ _ _ _ (fam.p I') (fam.iU I') (fam.l I') (fam.a I')
        (fam.rootPresentation I') _ _ (fam.p _) (fam.iU _) (fam.l _) (fam.a _)
        (fam.rootPresentation _) _ _ (πs t.castSucc) (fam.p _) (fam.iU _) (fam.l _)
        (πs t.succ) (W t.castSucc) (ws t) (C t.castSucc) (cs t) hG (fam.isUnipotentRadical I')
        (fam.isUnipotentRadical _) (fam.isCompatible _).parabolic (fam.isUnipotentRadical _)
        (fam.isCompatible _).levi (hmuls t.succ) (hπs t.castSucc) (hπs t.succ) hWCt (hws t) K
        (hK _) (hK _) (hK _) rho hsmooth hcalc ψ hKmax hrho hψ k χ a D hχ ha hag₀ k' ξ b D'
        hb hagS k'' ζ cc D'' hc hag₁' x hx (by rw [← hWe']; exact hxD') g
      rw [hWe']
      exact hrel
  -- the expansion of the composite of the chain applied to `φ'`
  obtain ⟨k, Φ, coeff, D, -, hΦ, hmer, ⟨R₀, hag⟩, hfac⟩ := key (Fin.last m) φ' hφ'
  rw [hlast] at hΦ
  refine ⟨k, Φ, coeff, D, hΦ, hmer, fun i => HasRootFactorizationOn.hasRootHyperplanePoles (hfac i),
    max R₀ Rid, fun mu hmu g => ?_⟩
  rw [hid mu (fun α hα => (le_max_right _ _).trans_lt (hmu α hα)) φ' hφ'.1 g]
  exact hag mu (fun α hα => (le_max_left _ _).trans_lt (hmu α hα)) g

end Langlands.Global
