import Langlands.Endoscopy.Weighted.FixedRootRestriction
import Langlands.Endoscopy.Weighted.LeviSeparation
import Langlands.Endoscopy.Weighted.RootBoundsProof
import Langlands.Endoscopy.Weighted.DeformationGerms

/-! # Induction on an intermediate fixed center -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Classical Module Nonstandard GMFamily LogGerm
open scoped RealInnerProductSpace

universe x y w f g
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
open Characters Unramified OrbitalGerm Langlands.Endoscopy.SimultaneousTransfer
universe t u v
variable {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ)) {A : Tests.{u,v}}
  (P : (h.rootCoordinates e b hr).Row A)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open Langlands.CharZeroLocalField
variable [CharZero F] {K : Type} [Fintype K]

/-- The number of relative roots before restricting to a Levi is at most the
number of absolute roots. Thus the dimension bound works at every cut. -/
theorem separates (sep : LeviSeparationStatement.{w,t})
    {rank dim : ℕ} (hexp : ExponentialBound F rank dim) (hdim : Nat.card D.I ≤ dim)
    (hp : 5 < residueChar F) : SeparatesConstants F (h.rootCoordinates e b hr).characters := by
  refine (sep h.Interval I _ (h.fixedSpaces e) (h.rootCoordinates e b hr) F hp ?_).2
  let := Fintype.ofFinite D.I
  have hc : (relativeRoots e σ Set.univ).card ≤ Nat.card D.I := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans (Finset.card_le_univ _)
  exact lt_of_le_of_lt (hc.trans hdim) (lt_trans (Nat.lt_succ_self _) hexp.dim_add_one_lt)

variable (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A) (L : h.Interval)
  (c : Basis K ℤ (lattice e σ L.roots))

/-- The distribution operations at the smaller center. Induction to an
upper Levi is only required for a comparable pair. -/
structure CenterInduction where
  translate : Torus F K → Module.End ℂ (Dist (P.target L))
  commute : ∀ a, P.induce L (shift (torusMap (matrix e L b c) a) γ) =
    translate a (P.induce L γ)
  induce : ∀ R, L ≤ R → Dist (P.target L) →ₗ[ℂ] Dist (P.target R)
  transitive : ∀ R (hR : L ≤ R), (induce R hR).comp (P.induce L) = P.induce R
  n : ℕ
  η : Fin n → Dist (P.target L)
  scalar : Fin n → ℂ
  decompose : P.induce L γ = ∑ i, scalar i • η i

namespace CenterInduction
variable {e b hr P shift γ L c}
  (J : CenterInduction e b hr P shift γ L c)
  (sep : LeviSeparationStatement.{w,t}) {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
  (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)

/-- Extend induction by zero off the interval. -/
def up (R : h.Interval) : Dist (P.target L) →ₗ[ℂ] Dist (P.target R) :=
  if hR : L ≤ R then J.induce R hR else 0

/-- Use the integral restriction matrix as the map of split tori. -/
def family : WeightedDescent.InducedFamily (W := P.descent) shift γ L where
  K := K
  roots := (L.cut.rootCoordinates e c hr).characters
  separates := separates e c hr sep hexp hdim hp
  t := torusMap (matrix e L b c)
  cont := continuous_pi fun i => continuous_finsetProd _ fun k _ =>
    (continuous_apply k).zpow (matrix e L b c i k)
  translate := J.translate
  up := J.up
  transit R hR a := by
    change P.induce R (shift (torusMap (matrix e L b c) a) γ) =
      J.up R (J.translate a (P.induce L γ))
    rw [← J.commute, up, dite_eq_left hR, ← J.transitive R hR, LinearMap.comp_apply]
  n := J.n
  η := J.η
  scalar := J.scalar
  induction := J.decompose

universe s m l₁ l₂ l₃

/-- Index the second basis sum by distinct restrictions from the first. -/
def restrictedRoots (d : (K → ℤ) → ℝ) (R : h.Interval) :
    P.Images (J.family sep hexp hdim hp) R :=
  images e b hr P (J.family sep hexp hdim hp) c rfl rfl R d

/-- The two coefficient conditions in induced deformation follow from the
centralizer root calculation. The geometric and integral conditions are explicit. -/
theorem inducedOrbits (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
    (H : h.Interval) (d : (K → ℤ) → ℝ)
    (data : ∀ R, L ≤ R → R ≤ H →
      let T := J.restrictedRoots sep hexp hdim hp d R
      CentralizerRootData.{t,w,f,g} F ((h.fixedSpaces e).relative L)ᗮ T.q
        ((h.rootCoordinates e b hr).vec ∘ P.chars γ R) T.y (P.factors γ R) T.d)
    (horbit : ∀ᶠ a in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∀ R B, R ≤ H → (h.fixedSpaces e).d R L B ≠ 0 →
        (P.induce R (shift a γ), P.induce B (shift a γ)) ∈
          Submodule.span ℂ (orbitRows (h.fixedSpaces e) B H R (P.J R H) (P.J B)))
    (hslice : ∀ᶠ a in 𝓝[positions F (L.cut.rootCoordinates e c hr).characters] 1,
      ∀ R, L ≤ R → R ≤ H → SlicedFamily.{u,v,t,s,w} (P.J R H)
        (fun b => P.induce R (shift b γ)) (torusMap (matrix e L b c) a))
    (hunit : ∀ i,
      let T := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)
      let Y := fun R a => (P.J R H).r (J.up R (J.translate a (J.η i)))
      let k := fun R => (J.restrictedRoots sep hexp hdim hp d R).induced
      (fun R : T => Y R.val) ∈ Submodule.span ℂ
        (unitTerms.{t,m,w,l₁,l₂,l₃} (F := F) (L.cut.rootCoordinates e c hr).characters
          (fun R : T => (k R.val).value)) ∧
      (P.J L H).r (J.η i) = limUnder (𝓝[positions F (L.cut.rootCoordinates e c hr).characters] 1)
        (fun a => ∑ R ∈ T, (k R).value a * Y R a)) :
    P.flatData.InducedOrbits.{u,v,t,s,w,m,l₁,l₂,l₃} shift γ H L := by
  let Q := J.family sep hexp hdim hp
  let T := J.restrictedRoots sep hexp hdim hp d
  refine ⟨horbit, Q, fun R => (T R).induced, ?_, ?_, hslice, hunit⟩
  · exact fun R hR hH => ⟨(T R).restricted twist (data R hR hH)⟩
  · exact fun R _ _ B hd _ => partner_characters e b hr P Q c rfl rfl R B hd

end CenterInduction
end Langlands.Endoscopy.Weighted.InvariantCut
