import Langlands.Endoscopy.Weighted.CentralizerFaceTrace
import Langlands.Endoscopy.Weighted.DiagonalProductTrace
import Langlands.Endoscopy.Weighted.DiagonalInducedDensity

/-! # Twisted action counts on the diagonal product of local factors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial CentralProjection
open scoped ValuativeRel Classical
open InvariantCut InvariantFrame GMFamily

universe u v a b c w x y z t s
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
open MeasureTheory
namespace InvariantCut
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T} {A : B.Cells} {S : Type s} [AddCommGroup S] [Finite S]
  {χ : AddChar S ℂ} {d : ℝ} (Y : A.ClassLabels χ d) (he : InvariantFrame σ e) (N : h.Interval)
  (Q : Finset (ambient e σ)) (c : ℂ) (q r : ℕ) (η : ambient e σ)
  {G : Type z} [CommGroup G] (C : CentralizerQuotient G) (n : ℕ)

/-- A family of rational actions at the specified truncation, together with the
character expansion of their counts and the centralizer volume comparison. -/
structure OrbitExpansion (f : AddChar S ℂ → ℂ) where
  scale : c * ZLattice.covolume (faceLattice e N) volume = C.factor
  orbits : ∀ l, FaceOrbits.{w,x,y,z,t,s} Y N Q q η C n l
  traces : ∀ l, ∑ ψ : AddChar S ℂ, ψ l * f ψ = (orbits l).table.fibres.card

namespace OrbitExpansion
variable {Y N Q c q η C n} {f : AddChar S ℂ → ℂ}
  (O : OrbitExpansion.{w,x,y,z,t,s} Y N Q c q η C n f)
include O

theorem ne_zero : c ≠ 0 := fun h => C.factor_ne_zero (by rw [← O.scale, h, zero_mul])

theorem coeff (hd : (q : ℝ) ^ (r + n) * d = 1) (ψ : AddChar S ℂ) :
    faceHitTrace Y he N Q c q r η ψ = f ψ :=
  faceHitTrace_of_orbits he c r O.orbits O.scale hd f O.traces ψ

end OrbitExpansion
end InvariantCut

namespace RootInduction.DiagonalModel
open LocalData.LocalFactor
namespace FiniteLift
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r] {B : E.DiagonalModel π r} (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
  (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
  (R : TameResultant B.k D.datum E.endoscopicDatum)
  {F₀ E₀ : Type u} [Field F₀] [Field E₀]
  [Algebra (B.twist.P.deckFixed true) F₀] [IsFractionRing (B.twist.P.deckFixed true) F₀]
  [Algebra (B.twist.P.rationalPatch true) E₀] [IsFractionRing (B.twist.P.rationalPatch true) E₀]
  [Algebra F₀ E₀] [IsScalarTower (B.twist.P.deckFixed true) F₀ E₀] [Algebra B.k F₀]
  (U : B.FiniteLift F₀ E₀ x)
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)
variable (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    {b : RegularParameter π ρ S} (hb : B.Represents x b)

local notation "H₀" => L.C.invariantCut.centers L.C.leviDirections hc he
local notation "Y₀" => U.branchProductLabels L hw hg hc he H R T ht h hi hb
local notation "Ws" => T.factors L hw hg hc he H R ht
local notation "d₀" => m / 2 * B.twist.P.projectionDegree

variable (N₀ : L.C.invariantCut.Interval) (P : Finset (ambient e σ)) (a : ℂ)
  {G : Type z} [CommGroup G] {C : CentralizerQuotient G}

/-- The complement of the Levi roots contributes the extra power in the number
of lifts to the ambient product. -/
theorem productCoefficient_of_orbits (ha : B.lowerDiscriminant true hx ≠ 0) (hm : Even m)
    (η : ambient e σ) {f : AddChar (LinearMap.ker U.globalDegree) ℂ → ℂ}
    (O : letI := U.globalDegree_finite_kernel
         OrbitExpansion.{w,u,u,z,t} (Y₀) N₀ P a (Nat.card B.k) η C
           ((d₀) * (Nat.card D.I - N₀.roots.ncard)) f)
    (z : (U.traceCenters (H₀) N₀).Twist) :
    U.productCoefficient L hw hg hc he H R T ht h hi hb N₀ P (d₀) a z η =
      f (U.coarseCharacter (H₀) N₀ z) := by
  let := U.globalDegree_finite_kernel
  apply O.coeff he ((d₀) * N₀.roots.ncard)
  rw [← Nat.mul_add, Nat.add_sub_of_le (Set.ncard_le_card _), B.card]
  exact T.original_normalization L hw hg hc he H R ht ha hb hm

variable (i : Node S) (hr : (L.C.invariantCut.cuts E).Admits N₀ i)
set_option quotPrecheck false in
local notation "I₀" => (((product he (Ws)).blocks h hi).family b).row N₀ i hr
set_option quotPrecheck false in
local notation "𝒱" => ambient ((I₀).datum.frame e) (I₀).datum.η
local notation "Yᵢ" => nodeProducts he (Ws) b N₀ i hr h hi

include hb
/-- On the induced row the face is the top of the row. The projection has
one lift per compact coset. The class invariant can take values in any finite
abelian group. -/
theorem nodeCoefficient_of_orbits (ha : B.lowerDiscriminant true hx ≠ 0) (hm : Even m)
    {K : Type s} [AddCommGroup K] [Finite K] (j : (I₀).wholeBlock.block.C → K)
    (Q : Finset (𝒱)) (η : 𝒱) {f : AddChar K ℂ → ℂ}
    (O : OrbitExpansion.{w,u,u,z,t} ((Yᵢ).withInvariant j) ⊤ Q a (Nat.card B.k) η C 0 f)
    (ψ : AddChar K ℂ) :
    faceHitTrace ((Yᵢ).withInvariant j) (I₀).invariant ⊤ Q a (Nat.card B.k)
      ((d₀) * i.val.ncard) η ψ = f ψ := by
  apply O.coeff (I₀).invariant
  rw [Nat.add_zero, B.card]
  exact T.node_normalization L hw hg hc he H R ht ha hb hm N₀ hr

end FiniteLift
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
