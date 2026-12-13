import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalParameters
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalKernelStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesEndomorphismReduction

/-! # The common exceptional head and socle for the two orders in rank two -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Classification (IsIrreducibleSocle IsIrreducibleHead)
open _root_.CategoryTheory KTheory MeasureTheory

attribute [local instance] trivialCoefficientAction

/-- The irreducible head in the first order is the socle in the second, and its
normalized Borel Jacquet module realizes the second inducing representation. -/
def IsRankTwoExceptionalSocle {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)} {D : LocalSplitData (projection σ)}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (P Q : KPPrincipalSeriesCharacter σ D ε)
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε) : Prop :=
  letI := D.topology
  IsIrreducibleSocle (Q.principalSeries hn).obj.representation L.obj.representation ∧
  IsIrreducibleHead (P.principalSeries hn).obj.representation L.obj.representation ∧
  Nonempty ((kpNormalizedJacquet σ D hn ε (singletons 2)).obj L ≅ Q.torusRepresentation)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)

namespace KPPrincipalSeriesCharacter

/-- The long Weyl element interchanges the two parameter characters. -/
theorem rankTwoParameter_reverse {g : σ.Extension} (hg : projection σ g = permutation 2 F Fin.revPerm)
    (i : Fin 2) : (P.weylTwist hg).rankTwoParameter H hσ hA i =
      P.rankTwoParameter H hσ hA (Fin.rev i) := by
  exact kpCoordinatePowerCharacter_kpWeylTwist σ H 0 hA hσ hg P.centralCharacter i

/-- The decreasing order of the half powers gives the exceptional root character. -/
theorem rankTwo_exceptional_character (η : Fˣ →* ℂˣ)
    (h₀ : P.rankTwoParameter H hσ hA 0 = η * rankTwoHalfNorm F)
    (h₁ : P.rankTwoParameter H hσ hA 1 = η / rankTwoHalfNorm F) :
    IsKPExceptionalCharacter σ H 0 hA hσ P.centralCharacter := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  subst i j
  have hr : kpRootPowerCharacter σ H 0 n hA hσ P.centralCharacter 0 1 =
      P.rankTwoParameter H hσ hA 0 / P.rankTwoParameter H hσ hA 1 :=
    MonoidHom.ext fun x => kpRootPowerCharacter_apply_eq_div σ H 0 n hA hσ P.centralCharacter 0 1 x
  rw [hr, h₀, h₁, ← rankTwoHalfNorm_sq]
  have aux {A : Type} [CommGroup A] (a b : A) : a * b / (a / b) = b ^ 2 := by
    rw [div_div_eq_mul_div, mul_assoc, mul_div_cancel_left, sq]
  exact aux η _

private theorem double_reverse {g : σ.Extension} (hg : projection σ g = permutation 2 F Fin.revPerm)
    (hg' : projection σ g⁻¹ = permutation 2 F Fin.revPerm) :
    (P.weylTwist hg).weylTwist hg' = P := by
  have h : projection σ (g⁻¹ * g) = permutation 2 F (Fin.revPerm * Fin.revPerm) := by
    rw [map_mul, hg', hg, map_mul]
  rw [P.weylTwist_mul hg' hg h]
  have he (k : σ.Extension) (v : Equiv.Perm (Fin 2)) (hk : k = 1) (hv : v = 1)
      (hk' : projection σ k = permutation 2 F v) : P.weylTwist hk' = P := by
    subst k v
    exact P.weylTwist_one hk'
  exact he _ _ (inv_mul_cancel g) (by ext i; fin_cases i <;> rfl) h

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
  (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
  (he : σ = steinbergKPCocycle hc ψ n hn hA H 0)

include he hH hψ

/-- For the decreasing order the exceptional image gives the head and the reversed socle. -/
theorem rankTwo_exceptional_head (η : Fˣ →* ℂˣ)
    (h₀ : P.rankTwoParameter H hσ hA 0 = η * rankTwoHalfNorm F)
    (h₁ : P.rankTwoParameter H hσ hA 1 = η / rankTwoHalfNorm F)
    {g : σ.Extension} (hg : projection σ g = permutation 2 F Fin.revPerm) :
    ∃ L, IsRankTwoExceptionalSocle hn P (P.weylTwist hg) L := by
  have hI : KPExceptionalImageAtCover σ H 0 hn hA hσ := by
    subst σ
    exact kpExceptionalImage F 2 n hζ hn H hH 0 hc ψ hψ (by decide) hσ
  let := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn Measure.addHaar
    inferInstance Fin.revPerm g
  have h := hI D ε P (P.rankTwo_exceptional_character H hA hσ η h₀ h₁) g hg μ hμ.1
  obtain ⟨I, hI⟩ := h.1
  exact ⟨kpPrincipalSeriesIntertwinerImage hn I, h.2 I hI⟩

/-- For increasing parameters, applying the head construction in reverse gives the
irreducible socle with the original inducing representation as its Jacquet module. -/
theorem rankTwo_exceptional_socle (η : Fˣ →* ℂˣ)
    (h₁ : P.rankTwoParameter H hσ hA 1 = η * rankTwoHalfNorm F)
    (h₀ : P.rankTwoParameter H hσ hA 0 = η / rankTwoHalfNorm F) :
    ∃ Q : KPPrincipalSeriesCharacter σ D ε, ∃ L,
      Q.rankTwoParameter H hσ hA 0 = η * rankTwoHalfNorm F ∧
      Q.rankTwoParameter H hσ hA 1 = η / rankTwoHalfNorm F ∧ IsRankTwoExceptionalSocle hn Q P L := by
  obtain ⟨g, hg⟩ := projection_surjective σ (permutation 2 F Fin.revPerm)
  have hg' : projection σ g⁻¹ = permutation 2 F Fin.revPerm := by
    rw [map_inv, hg, ← map_inv, show (Fin.revPerm (n := 2))⁻¹ = Fin.revPerm by rfl]
  have h₀' := (P.rankTwoParameter_reverse H hA hσ hg 0).trans h₁
  have h₁' := (P.rankTwoParameter_reverse H hA hσ hg 1).trans h₀
  obtain ⟨L, hL⟩ := (P.weylTwist hg).rankTwo_exceptional_head hn H hA hσ hζ hH hc ψ hψ he η h₀' h₁' hg'
  rw [P.double_reverse hg hg'] at hL
  exact ⟨_, L, h₀', h₁', hL⟩

end KPPrincipalSeriesCharacter
end Langlands.KazhdanPatterson
