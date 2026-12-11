import Langlands.Covering.CentralCoverIntertwiningCocycle
import Langlands.Covering.CentralCoverIntertwiningElementaryStep
import Langlands.Global.AdelicIntertwiningInvertedElementaryChain
import Langlands.Global.AdelicIntertwiningRootFactorizationAssembly

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  [∀ J, IsClosedImmersion (fam.p J).hom.hom.left]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (j : ∀ J, parabolicUnipotentImage F (fam.p J) (fam.iU J) →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Root" J => (fam.rootPresentation J).rootFunctional
  (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
local notation "Reg" J => (fam.rootPresentation J).IsRegularParameter
  (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
local notation "Aut" J => IsCoverAutomorphicFunctionOn hsmooth hcalc π
  (parabolicCoverSubgroup σ (fam.iU J) (fam.l J) (j J)) (K.comap (ofInfinite F G).toMonoidHom) rho

/-- On a standard family, a covering intertwiner whose representative
normalizes the maximal split torus has a finite meromorphic expansion with
coefficients factorized in the directions of the roots it inverts. -/
def CoverIntertwiningInvertedRootExpansionStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π → IsRationalLift π σ → (∀ J, IsUnipotentLift π σ _ (j J)) →
  IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
  ∀ (I J : StandardIndex F G fam.i fam.ν) (n : normalizerPoints fam.i)
      (c : fam.M J ⟶ fam.M I) (proj : fam.P J ⟶ fam.M J),
    IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c →
    fam.l J ≫ proj = 𝟙 _ → ∀ φ : E → ℂ, (Aut I) φ →
    HasRootFactorizedExpansion (Root I) (fam.invertedRoots I n) (Reg I) (Aut J)
      (fun lam g => intertwiningOperator (hK I) (hK J) π σ (fam.iU I) (fam.l I)
        (fam.iU J) (j J) c proj n.val φ lam g)

set_option maxHeartbeats 8500000 in
theorem coverIntertwiningInvertedRootExpansion :
    CoverIntertwiningInvertedRootExpansionStatement.{u, v} fam hK π σ j rho hsmooth hcalc := by
  intro hπ hσ hj hKmax hN hrho I J n c proj hw hproj φ hφ
  classical
  have hG := fam.connectedReductive
  obtain ⟨m, Js, ws, cs, W, C, projs, hlast, hW0, hC0, hrec, hret, hmuls, hws, hsteps, z, hz⟩ :=
    intertwiningInvertedElementaryChainGeometry F G fam I J n c hw
  let L : Fin (m + 1) → StandardIndex F G fam.i fam.ν := Fin.cons I Js
  let hfd (J₀ : StandardIndex F G fam.i fam.ν) :
      FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P J₀)) := by
    have := ((fam.rootPresentation J₀).rationalCharacters_free_finite hG).2
    exact Module.Finite.base_change ℤ ℂ _
  have hWC (t : Fin (m + 1)) : IsWeylConjugation (fam.p I) (fam.l I)
      (fam.p (L t)) (fam.l (L t)) (W t) (C t) := by
    induction t using Fin.induction with
    | zero =>
      rw [hW0, hC0]
      exact isWeylConjugation_one_id
    | succ t ih =>
      rw [(hrec t).1, (hrec t).2]
      exact ih.comp (hws t)
  have chain (t : Fin (m + 1)) :
      HasRootFactorizedExpansion (Root I) (fam.invertedRoots I n) (Reg I) (Aut (L t))
        (fun lam g => intertwiningOperator (hK I) (hK (L t)) π σ (fam.iU I) (fam.l I)
          (fam.iU (L t)) (j (L t)) (C t) (projs t) (W t) φ lam g) := by
    induction t using Fin.induction with
    | zero =>
      let := hfd I
      refine hasRootFactorizedExpansion_of_eq hφ fun lam g => ?_
      rw [hW0, hC0]
      exact coverIntertwiningOperator_one_self (hK I) (fam.rootPresentation I) (projs 0) (hret 0)
        (fam.isUnipotentRadical I) (hj I) (fun u x => hφ.1 _ (Subgroup.mem_sup_left ⟨u, rfl⟩) x) lam g
    | succ t ih =>
      let := hfd I
      let := hfd (L t.castSucc)
      have : IsIso (C t.castSucc) := (hWC t.castSucc).isIso
      obtain ⟨We, hWe⟩ := exists_weylParameter_linearEquiv (fam.l I) (fam.l (L t.castSucc))
        (fam.isCompatible I).levi (fam.isCompatible _).levi (C t.castSucc) (projs t.castSucc) (hret t.castSucc)
      have hWe' (x : ComplexCharacterParameter F (fam.P I)) :
          We x = weylParameter (fam.l I) (C t.castSucc) (projs t.castSucc) x := LinearMap.congr_fun hWe x
      obtain ⟨a, S, ha, _, hS, hL'S, hwS, β, hβ, hβα⟩ := hsteps t
      refine HasRootFactorizedExpansion.step We ((Root (L t.castSucc)) (fam.f (L t.castSucc) ≫ a))
        (RegY := Reg (L t.castSucc))
        (S := fun mu ψ g => intertwiningOperator (hK _) (hK _) π σ (fam.iU _) (fam.l _) (fam.iU _)
          (j _) (cs t) (projs t.succ) (ws t) ψ mu g)
        (fun hle h α hα => hle.trans_lt (h α hα))
        (fun R ν => exists_isOpen_regular_and_translate _ _ _ R ν)
        ⟨β, hβ, fun ν hν => by rw [hWe']; exact hβα ν hν⟩ ih
        (fun ψ hψ => coverIntertwiningMeromorphicContinuation F G _ _ _ _ _ _ _ (fam.p _) (fam.iU _) (fam.l _)
          (fam.a _) (fam.rootPresentation _) _ _ (fam.p _) (fam.iU _) (fam.l _) (projs t.succ) (ws t)
          (cs t) hG (fam.isUnipotentRadical _) (fam.isCompatible _).parabolic (fam.isUnipotentRadical _)
          (fam.isCompatible _).levi (hmuls t.succ) (hret t.succ) (hws t)
          E π σ (j _) (j _) hπ hσ (hj _) (hj _) K (hK _) (hK _) rho hsmooth hcalc ψ hKmax hrho hψ)
        (fun ψ _ => ⟨0, fun mu nu _ _ hnu g =>
          coverIntertwiningElementaryStep fam hK j hσ hj ha hS hL'S hwS (hws t) (hret t.succ) ψ mu nu hnu g⟩)
        (coverIntertwiningMeromorphicContinuation F G _ _ _ _ _ _ _ (fam.p I) (fam.iU I) (fam.l I)
          (fam.a I) (fam.rootPresentation I) _ _ (fam.p _) (fam.iU _) (fam.l _) (projs t.succ)
          (W t.succ) (C t.succ) hG (fam.isUnipotentRadical I) (fam.isCompatible _).parabolic
          (fam.isUnipotentRadical _) (fam.isCompatible _).levi (hmuls t.succ) (hret t.succ) (hWC t.succ)
          E π σ (j I) (j _) hπ hσ (hj I) (hj _) K (hK I) (hK _) rho hsmooth hcalc φ hKmax hrho hφ) ?_
      intro k ψ a₀ D hψ ha₀ hag₀ k' ξ b D' hb hagS k'' ζ cc D'' hc hag₁ x hx hxD' g
      have hag := hag₁
      simp only [(hrec t).1, (hrec t).2] at hag
      have hrel := coverIntertwiningCocycle F G _ _ _ _ _ _ _ _ _ _ _ (fam.p I) (fam.iU I) (fam.l I)
        (fam.a I) (fam.rootPresentation I) _ _ (fam.p _) (fam.iU _) (fam.l _) (fam.a _)
        (fam.rootPresentation _) _ _ (projs t.castSucc) (fam.p _) (fam.iU _) (fam.l _) (projs t.succ)
        (W t.castSucc) (ws t) (C t.castSucc) (cs t) hG (fam.isUnipotentRadical I)
        (fam.isUnipotentRadical _) (fam.isCompatible _).parabolic (fam.isUnipotentRadical _)
        (fam.isCompatible _).levi (hmuls t.succ) (hret t.castSucc) (hret t.succ) (hWC t.castSucc) (hws t)
        E π σ (j I) (j _) (j _) hπ hσ (hj I) (hj _) (hj _) K (hK I) (hK _) (hK _)
        rho hsmooth hcalc φ hKmax hN hrho hφ k ψ a₀ D hψ ha₀ hag₀ k' ξ b D' hb hagS
        k'' ζ cc D'' hc hag x hx (by rw [← hWe']; exact hxD') g
      rw [hWe']
      exact hrel
  obtain ⟨k, ψ, coeff, D, hD, hψ, hmer, ⟨R, hag⟩, hfac⟩ := chain (Fin.last m)
  have hlast' : L (Fin.last m) = J := hlast
  rw [hlast'] at hψ
  refine ⟨k, ψ, coeff, D, hD, hψ, hmer, ⟨R, fun lam hlam g => ?_⟩, hfac⟩
  exact (coverIntertwiningOperator_eq_of_eq_mul_levi fam hK j hlast'.symm hw (hWC (Fin.last m))
    hproj (hret (Fin.last m)) z hz hσ (hj I) hφ.1 lam g).trans (hag lam hlam g)

end Langlands.Covering.CentralCover
