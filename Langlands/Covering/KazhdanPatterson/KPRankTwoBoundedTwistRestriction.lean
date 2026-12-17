import Langlands.Covering.KazhdanPatterson.KPRankTwoSquarePairing
import Langlands.Covering.KazhdanPatterson.KPRankTwoTwistedInducingForms

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions
  Langlands.QuotientIntegration Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
local notation "H" => AdelicGroupPoints F G

section Restriction
variable [IsAffine M.X.left]
  {K : Subgroup (AdelicGroupPoints F G)} (p : P ⟶ G) (l : M ⟶ P)
  (μ₀ : Measure (K × RationalQuotient F M))

/-- Every unitary automorphic twist has an `L²` representative in the
restriction model with a bound independent of the twisting character. -/
def BoundedTwistRestriction (v : H → ℂ) : Prop :=
  ∃ C : ℝ, ∀ ω : H →* ℂˣ, IsAutomorphicTwist ω → ∃ V : Lp ℂ 2 μ₀, ‖V‖ ≤ C ∧
    ⇑V =ᵐ[μ₀] inducedRestriction K p l (characterMultiple ω v)

private theorem twist_continuous (ω : H →* ℂˣ) (hω : IsAutomorphicTwist ω) :
    Continuous (inducedRestriction K p l (fun g => (ω g : ℂ))) := by
  unfold inducedRestriction
  apply LeftCosetSpace.continuous_out_of_invariant _
    (fun (k : K) m => (ω (map F P G p (map F M P l m) * (k : H)) : ℂ))
  · exact hω.1.comp (((map F P G p).continuous.comp
      ((map F M P l).continuous.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst))
  · rintro k _ ⟨x,rfl⟩ m
    simp only [map_mul, map_rational, hω.2.2.1, one_mul]


theorem boundedTwistRestriction_of_memLp [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {u : H → ℂ}
    (hu : MemLp (inducedRestriction K p l u) 2 μ₀) {χ : H →* ℂˣ} (hχ : IsAutomorphicTwist χ) :
    BoundedTwistRestriction p l μ₀ (characterMultiple χ u) := by
  refine ⟨‖hu.toLp _‖, fun ω hω => ?_⟩
  let v := inducedRestriction K p l (characterMultiple ω (characterMultiple χ u))
  have he (x) : ‖v x‖ = ‖inducedRestriction K p l u x‖ := by
    simp only [v, inducedRestriction, hω.norm_characterMultiple, hχ.norm_characterMultiple]
  have hv : MemLp v 2 μ₀ := hu.mono
    ((twist_continuous (K := K) p l ω hω).aestronglyMeasurable.mul
      ((twist_continuous (K := K) p l χ hχ).aestronglyMeasurable.mul hu.aestronglyMeasurable))
    (Eventually.of_forall fun x => (he x).le)
  refine ⟨hv.toLp _, Lp.norm_le_norm_of_ae_le ?_, hv.coeFn_toLp⟩
  filter_upwards [hv.coeFn_toLp, hu.coeFn_toLp] with x hx hy
  rw [hx, hy, he]

omit [IsAffine G.X.left] [IsAffine M.X.left] in
/-- Transfer square estimates from sampled coordinates to a finite expansion
in a common list of forms with smooth scalar coefficients. -/
theorem squareLocal_of_twisted_sum {I : Type*} {m : ℕ} {k : Fin m → ℕ}
    {ψ : ∀ r, Fin (k r) → H → ℂ} {a : ∀ r, Fin (k r) → ℝ → ℂ}
    {b : I → Fin m → ℝ → ℂ} {ω : I → H →* ℂˣ}
    (hψ : ∀ r j, BoundedTwistRestriction p l μ₀ (ψ r j))
    (ha : ∀ r j, ContDiff ℝ 1 (a r j)) (hb : ∀ r, SquareLocal (fun i => b i r))
    (hω : ∀ i, IsAutomorphicTwist (ω i)) {U : I → ℝ → Lp ℂ 2 μ₀}
    (hU : ∀ i t, ⇑(U i t) =ᵐ[μ₀] inducedRestriction K p l (fun g =>
      (∑ r, b i r t * ∑ j, a r j t * ψ r j g) * (ω i g : ℂ))) : VectorSquareLocal U := by
  choose C hC using hψ
  choose V hV he using fun r j i => hC r j _ (hω i)
  have hu : U = (fun i t => ∑ r, ∑ j, (b i r t * a r j t) • V r j i) := by
    funext i t
    apply Lp.ext
    refine (hU i t).trans (EventuallyEq.symm ?_)
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have e (r) : ⇑(∑ j, (b i r t * a r j t) • V r j i) =ᵐ[μ₀]
        ∑ j, (b i r t * a r j t) • inducedRestriction K p l (characterMultiple (ω i) (ψ r j)) := by
      refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun j _ => ?_)
      exact (Lp.coeFn_smul _ _).trans ((he r j i).const_smul _)
    refine (eventuallyEq_sum fun r _ => e r).trans (Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inducedRestriction, characterMultiple,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hu]
  apply VectorSquareLocal.sum
  intro r
  apply VectorSquareLocal.sum
  intro j
  exact ((hb r).mul_contDiff (ha r j)).smul_bounded _ (hV r j)

end Restriction
variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
set_option quotPrecheck false
local notation "Tw" => TwistedInducedForm hG hi J hK rho hs hc

theorem TwistedInducedForm.bounded {L : LeviChart hG hi J hK}
    (hL : ChartL2 hG hi J hK rho hs hc L) {v : H → ℂ} (hv : Tw v) :
    BoundedTwistRestriction p[J] l[J] (inducedL2Measure K (hK J).isCompact l[J] L.measure L.e L.β) v := by
  obtain ⟨χ,u,hχ,hu,rfl⟩ := hv
  exact boundedTwistRestriction_of_memLp _ _ _ (hL.2 _ hu) hχ

end Langlands.KazhdanPatterson.RankTwoMoments
