import Langlands.Covering.KazhdanPatterson.KPRankTwoHilbertGram
import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviIsometry

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
open scoped Real
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))

variable (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
  (Z : CentreChart (F := F) (i := i))
  (hL : ChartL2 hG hi J hK rho hs hc (L J))
  {v v' : AdelicGroupPoints F G → ℂ} {f f' : C_c(AdelicGroupPoints F G, ℂ)}
  {B B' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
  (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B')

set_option quotPrecheck false
local notation "μJ" => inducedL2Measure K (hK J).isCompact l[J] (L J).measure (L J).e (L J).β

local notation "Gram" => weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
  (fun S => (L S).e) (fun S => (L S).β) Z.c
local notation "Vec" => weylVector hG hi D J hK rho hs hc proj er L hL

/-- Pointwise realization of a standard intertwining expansion at a single Weyl index. -/
def weylSection (t : Fin (A.size J)) (lam : Λ) (g : H) : ℂ :=
  ∑ j, A.a J t j lam * A.ψ J t j g

local notation "Sec" => weylSection hG hi D J hK rho hs hc proj
local notation "Iₛ" => fun s : ℝ => imaginaryParameter F P[J] (er (fun _ => s)).val

theorem weylVector_restriction (t : Fin (A.size J)) (s : ℝ) :
    ⇑(Vec A t s) =ᵐ[μJ] inducedRestriction K p[J] l[J] (Sec A t ((Iₛ) s)) := by
  have := (L J).haar
  exact (sum_smul_toLp_mem_inducedHilbertSpace K (hK J).isCompact rho hs hc p[J] u[J] l[J]
    (L J).measure (L J).e (L J).β (A.hψ J t) (fun j => hL.2 _ (A.hψ J t j))
    (fun j => A.a J t j ((Iₛ) s))).2

variable (hcomm : ∀ x y : AdelicGroupPoints F (Standard.leviScheme i ν J.roots), x * y = y * x)
local notation "R" => leviIsometry l[J] (hK J).isCompact (L J).measure (L J).e (L J).β
  (L J).weight.1 hcomm

/-- Translation eigenvalues pass from the pointwise sum to its restriction class. -/
theorem weylVector_eigen (t : Fin (A.size J)) (s : ℝ) (m : normOneSubgroup F M[J]) (z : ℂ)
    (he : leviShift p[J] l[J] m (Sec A t ((Iₛ) s)) = z • Sec A t ((Iₛ) s)) :
    letI := (L J).haar
    R m (Vec A t s) = z • Vec A t s := by
  have := (L J).haar
  have hr := weylVector_restriction hG hi D J hK rho hs hc proj er L hL A t s
  have hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p[J] u[J] l[J])
      (Sec A t ((Iₛ) s)) := by
    intro x hx g
    exact Finset.sum_congr rfl fun j _ => congrArg (A.a J t j ((Iₛ) s) * ·)
      ((A.hψ J t j).1.1 x hx g)
  have ht := leviIsometry_restriction p[J] u[J] l[J] (hK J).isCompact (L J).measure (L J).e
    (L J).β (L J).weight.1 hcomm m hinv hr
  rw [he] at ht
  exact Lp.ext (ht.trans ((Lp.coeFn_smul z (Vec A t s)).trans (hr.const_smul z)).symm)

include hL hcomm in
/-- A norm-one Levi element separating the two unitary characters kills the mixed term. -/
theorem weylGram_eq_zero_of_distinct (t : Fin (A.size J)) (t' : Fin (A'.size J)) (a b : ℝ)
    (m : normOneSubgroup F M[J]) (z z' : ℂ)
    (he : leviShift p[J] l[J] m (Sec A t ((Iₛ) a)) = z • Sec A t ((Iₛ) a))
    (he' : leviShift p[J] l[J] m (Sec A' t' ((Iₛ) b)) = z' • Sec A' t' ((Iₛ) b))
    (hne : conj z' * z ≠ 1) : Gram A A' (corootPath (L J).e er) t t' a b = 0 := by
  have := (L J).haar
  have h := (R m).inner_map_map (Vec A' t' b) (Vec A t a)
  rw [weylVector_eigen hG hi D J hK rho hs hc proj er L hL A' hcomm t' b m z' he',
    weylVector_eigen hG hi D J hK rho hs hc proj er L hL A hcomm t a m z he,
    inner_smul_left, inner_smul_right, ← mul_assoc] at h
  rw [weylGram_inner hG hi D J hK rho hs hc proj er L Z hL]
  have hz : ⟪Vec A' t' b, Vec A t a⟫_ℂ = 0 := by
    by_contra hn
    exact hne (mul_right_cancel₀ hn (h.trans (one_mul _).symm))
  rw [hz, mul_zero]

end Langlands.KazhdanPatterson.RankTwoMoments
