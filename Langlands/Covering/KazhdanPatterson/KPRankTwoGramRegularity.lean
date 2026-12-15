import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncatedWeyl
import Langlands.Analysis.Meromorphic.ScalarIdentity

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology

/-- Restrict a coefficient to a real line contained in its domain of holomorphy. -/
theorem smoothOnLine {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    {f : X → ℂ} {D : Set X} (hf : IsMeromorphicInCoordinatesOn f D)
    (L : ℝ →ₗ[ℝ] X) (hL : ∀ t, L t ∈ D) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t => f (L t)) := by
  obtain ⟨hfin, hmer⟩ := hf
  let e := (Module.finBasis ℂ X).equivFun.symm
  obtain ⟨ho, -, hh, -⟩ := hmer _ e
  let g := fun z : ℂ => z • e.symm (L 1)
  have hg : Differentiable ℂ g := differentiable_id.smul_const _
  have he (t : ℝ) : e (g t) = L t := by
    unfold g
    rw [map_smul, LinearEquiv.apply_symm_apply]
    change algebraMap ℝ ℂ t • L 1 = L t
    rw [IsScalarTower.algebraMap_smul, ← map_smul, smul_eq_mul, mul_one]
  have hdiff : DifferentiableOn ℂ ((f ∘ e) ∘ g) (g ⁻¹' (e ⁻¹' D)) :=
    (isHolomorphicOn_iff_differentiableOn_scalar.mp hh).comp hg.differentiableOn (mapsTo_preimage _ _)
  rw [show (fun t => f (L t)) = ((f ∘ e) ∘ g) ∘ Complex.ofRealCLM by
    funext t; exact congrArg f (he t).symm]
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  have ha : AnalyticAt ℂ ((f ∘ e) ∘ g) (t : ℂ) := hdiff.analyticAt
    ((ho.preimage hg.continuous).mem_nhds (show e (g t) ∈ D by rw [he]; exact hL t))
  exact (ha.contDiffAt.restrict_scalars ℝ).comp t Complex.ofRealCLM.contDiff.contDiffAt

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
variable (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (μM : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))) (n : ArthurTruncation.StandardIndex hG hi ν → ℕ)
  (e : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
  (β : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) → ℝ)
  {m : ℕ} (c : Fin m → V T) (μ₁ : Measure (normOneSubgroup F G))
  {v v' : AdelicGroupPoints F G → ℂ} {f f' : C_c(AdelicGroupPoints F G, ℂ)} {B B' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
  (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B')
  (x : ℝ → Fin (n J) → ℝ) (Y : V T)

/-- Every scattering coefficient in a standard expansion is smooth on a real spectral line. -/
theorem StandardExpansion.smooth (t : Fin (A.size J)) (j : Fin A.k)
    (path : ℝ →ₗ[ℝ] (Fin (n J) → ℝ)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun s => A.a J t j (imaginaryParameter F P[J] (e J (path s)))) := by
  exact smoothOnLine (A.ha J t j) ((imaginaryParameter F P[J]).comp ((e J).toLinearMap.comp path))
    (fun s => A.him' ⟨e J (path s), rfl⟩)

/-- Joint real smoothness of a Weyl Gram coefficient, including the conjugated argument. -/
theorem weylGram_smooth (t : Fin (A.size J)) (t' : Fin (A'.size J))
    (path : ℝ →ₗ[ℝ] (Fin (n J) → ℝ)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ => weylGram hG hi D J hK rho hs hc proj μM n e β c A A' path t t' p.1 p.2) := by
  unfold weylGram
  refine contDiff_const.mul (ContDiff.sum fun j _ => ContDiff.sum fun l _ => ?_)
  have hj := StandardExpansion.smooth hG hi D J hK rho hs hc proj n e A t j path (k := k)
  have hl := StandardExpansion.smooth hG hi D J hK rho hs hc proj n e A' t' l path (k := k)
  exact ((hj.comp contDiff_fst).mul (Complex.conjCLE.contDiff.comp (hl.comp contDiff_snd))).mul contDiff_const

section Diagonal
open scoped Real

/-- The diagonal expansion with exponential error on every compact interval away from
its possible exceptional point at zero, and cancellation identities including zero. -/
def CompactDiagonal (P : ℝ → ℝ → ℝ → ℂ) (a b c d : ℝ → ℝ → ℂ) : Prop :=
  (∀ s, a s s = b s s) ∧ c 0 0 = d 0 0 ∧
    ∀ L : ℝ, ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ s, |s| ≤ L → s ≠ 0 →
      ‖P R s s - (2 * R * a s s + (deriv (fun x => a x s) s - deriv (fun x => b x s) s) / Complex.I +
        π * pairedPole (fun x => c x x) (fun x => d x x) (R / π) s)‖ ≤ C * Real.exp (-(δ * R))

/-- Pass from off-wall estimates to the diagonal by enlarging the parameter square. -/
theorem compactDiagonal_of_weyl (P : ℝ → ℝ → ℝ → ℂ) (W : Bool → Bool → ℝ → ℝ → ℂ)
    (hP : ∀ L : ℝ, ∀ᶠ R : ℝ in atTop, ContinuousOn (fun p : ℝ × ℝ => P R p.1 p.2)
      (Icc (-L) L ×ˢ Icc (-L) L))
    (hW : ∀ b b', ContDiff ℝ 1 (fun p : ℝ × ℝ => W b b' p.1 p.2))
    (h : ∀ L : ℝ, ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop,
      WeylEstimate L R (C * Real.exp (-(δ * R))) (P R)
        (W false false) (W true true) (W false true) (W true false)) :
    CompactDiagonal P (W false false) (W true true) (W false true) (W true false) := by
  have hdiff (b b' : Bool) (s : ℝ) : DifferentiableAt ℝ (fun x => W b b' x s) s :=
    ((hW b b').differentiable one_ne_zero (s, s)).comp (f := fun x : ℝ => (x, s)) s (differentiableAt_id.prodMk (differentiableAt_const s))
  have haxis (b b' : Bool) : ContinuousAt (fun x => W b b' x 0) 0 ∧ ContinuousAt (W b b' 0) 0 :=
    ⟨(hdiff b b' 0).continuousAt, (hW b b').continuous.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)⟩
  have hc {R L s : ℝ} (hp : ContinuousOn (fun p : ℝ × ℝ => P R p.1 p.2) (Icc (-L) L ×ˢ Icc (-L) L))
      (hs : |s| < L) : ContinuousAt (fun p : ℝ × ℝ => P R p.1 p.2) (s, s) := by
    have hm := Icc_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2
    exact hp.continuousAt (prod_mem_nhds hm hm)
  obtain ⟨δ, C, -, he⟩ := h 1
  obtain ⟨R, hR, hp⟩ := (he.and (hP 1)).exists
  have hcont := hc hp (s := 0) (by simp)
  have hz := hR.origin one_pos
    ⟨hcont.comp (f := fun x : ℝ => (x, (0 : ℝ))) (continuousAt_id.prodMk continuousAt_const),
      hcont.comp (continuousAt_const.prodMk continuousAt_id)⟩
    (haxis _ _) (haxis _ _) (haxis _ _) (haxis _ _)
  have hdiag (L : ℝ) : ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ s, |s| ≤ L → s ≠ 0 →
      W false false s s = W true true s s ∧
      ‖P R s s - (2 * R * W false false s s + (deriv (fun x => W false false x s) s -
        deriv (fun x => W true true x s) s) / Complex.I + π * pairedPole (fun x => W false true x x)
          (fun x => W true false x x) (R / π) s)‖ ≤ C * Real.exp (-(δ * R)) := by
    obtain ⟨δ, C, hδ, he⟩ := h (L + 1)
    refine ⟨δ, C, hδ, ?_⟩
    filter_upwards [he, hP (L + 1)] with r hr hp
    intro s hs hs0
    have ht : |s| < L + 1 := hs.trans_lt (lt_add_one _)
    exact hr.diagonal ht hs0 ((hc hp ht).comp (f := fun x : ℝ => (x, s)) (continuousAt_id.prodMk continuousAt_const))
      (hdiff _ _ _) (hdiff _ _ _) (hdiff _ _ _).continuousAt (hdiff _ _ _).continuousAt
  refine ⟨fun s => ?_, hz.2, fun L => ?_⟩
  · by_cases hs : s = 0
    · subst s; exact hz.1
    obtain ⟨_, _, _, ht⟩ := hdiag |s|
    obtain ⟨r, hr⟩ := ht.exists
    exact (hr s le_rfl hs).1
  · obtain ⟨δ, C, hδ, ht⟩ := hdiag L
    exact ⟨δ, C, hδ, ht.mono fun r hr s hs hs0 => (hr s hs hs0).2⟩

end Diagonal
end Langlands.KazhdanPatterson.RankTwoMoments
