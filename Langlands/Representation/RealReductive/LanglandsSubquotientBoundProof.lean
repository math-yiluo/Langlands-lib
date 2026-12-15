import Langlands.Representation.RealReductive.LanglandsSubquotientBoundStatement
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientInjectiveProof

/-! # The real parameter of a subquotient of a standard module -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean Filter _root_.Topology
open scoped InnerProductSpace
open private isUnitary_of_temperedInducing exists_ne_zero_harishChandra_mem
  eq_zero_of_irreducible_orbit_inner harishChandraActions_eq from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace StandardSubquotient

private theorem admissible (hR : R.IsInnerType) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hd : IsLanglandsData P σ ν) :
    IsAdmissibleLC (P.normalizedInduction σ ν).action R.maximalCompact := by
  obtain ⟨_, hA⟩ := (inductionBasicStatement 𝔸 G R P hR).2.2 σ
    (isUnitary_of_temperedInducing P σ hd.1) hd.1.1
  exact (hA ν).1

private theorem orthogonal_test (π : HilbertRepresentation.{v,w} G)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hu : ∀ (k : R.maximalCompact) (a b : π.Space),
      ⟪π.action (k : G) a, π.action (k : G) b⟫_ℂ = ⟪a,b⟫_ℂ)
    (U : (hilbertGKModule R π).StableLattice) (hU : U < ⊤)
    {E : Type*} [Zero E] (z : harishChandraSpace R π.toFrechet → E)
    (hz : ∀ y : harishChandraSpace R π.toFrechet, y.val ≠ 0 → ∃ k : R.maximalCompact,
      z (harishChandraKAction R π.toFrechet k y) ≠ 0) :
    ∃ y : harishChandraSpace R π.toFrechet, z y ≠ 0 ∧
      ∀ x : harishChandraSpace R π.toFrechet, x ∈ U.val → ∀ g : G,
        @inner ℂ π.Space _ y.val (π.action g x.val) = 0 := by
  let V := π.toFrechet
  let hHC := isHarishChandraModuleOf_harishChandra R V
  let L := hcClosure R π U.val
  have hL : IsClosed (L : Set π.Space) := isClosed_hcClosure R π U.val
  have hLG := hcClosure_invariant R π hadm hHC U.val U.prop
  have hLNe : L ≠ ⊤ := by
    intro he
    apply hU.ne
    apply top_le_iff.mp
    intro x _
    apply (mem_hcClosure_iff R π hadm hHC U.val U.prop x).mp
    change _ ∈ L
    rw [he]
    exact Submodule.mem_top
  have hOrthNe : Lᗮ ≠ ⊥ := by
    intro he
    have h := L.orthogonal_orthogonal_eq_closure
    rw [he, Submodule.bot_orthogonal_eq_top] at h
    have hClosed : L.topologicalClosure = L :=
      le_antisymm (L.topologicalClosure_minimal le_rfl hL) L.le_topologicalClosure
    exact hLNe (hClosed.symm.trans h.symm)
  have hOrthK (k : R.maximalCompact) (y : π.Space) (hy : y ∈ Lᗮ) :
      π.action (k : G) y ∈ Lᗮ := by
    apply (L.mem_orthogonal' _).mpr
    intro a ha
    have h := hu k y (π.action ((k : G)⁻¹) a)
    have hInv : π.action (k : G) (π.action ((k : G)⁻¹) a) = a := by
      change (π.action (k : G) * π.action ((k : G)⁻¹)) a = a
      rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hInv] at h
    exact h.trans (L.inner_left_of_mem_orthogonal (hLG _ _ ha) hy)
  let : NormedAddCommGroup V.Space := π.normedAddCommGroup
  let : InnerProductSpace ℂ V.Space := π.innerProductSpace
  obtain ⟨y, hy, hyNe⟩ :=
    exists_ne_zero_harishChandra_mem V hadm Lᗮ L.isClosed_orthogonal hOrthNe hOrthK
  obtain ⟨k, hk⟩ := hz y hyNe
  refine ⟨_, hk, fun x hx g => ?_⟩
  have hyk : (harishChandraKAction R V k y).val ∈ Lᗮ := by
    rw [hHC.1]
    exact hOrthK k y.val hy
  exact L.inner_left_of_mem_orthogonal
    (hLG g _ ((mem_hcClosure_iff R π hadm hHC U.val U.prop x).mpr hx)) hyk

private theorem zero_limit (hR : R.IsInnerType) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hd : IsLanglandsData P σ ν) :
    let π := P.normalizedInduction σ ν
    ∀ U : (hilbertGKModule R π).StableLattice, U < ⊤ →
    ∀ x y : harishChandraSpace R π.toFrechet, x ∈ U.val →
    ∀ (m : P.zeroLeviSubgroup) (H : P.splitPart), (∀ α ∈ P.positiveRoots, 0 < α H) →
    Tendsto (fun t : ℝ => Complex.exp ((P.rho (t • H) : ℂ) - ν (t • H)) *
      @inner ℂ π.Space _ y.val (π.action ((P.splitPartExp (t • H) : G) * (m : G)) x.val))
      atTop (𝓝 0) := by
  intro π U hU x y hx m H hH
  obtain ⟨b, z, _, hTest, hRay⟩ := inducedLeadingCoefficients
    (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit hR P σ ν hd
  obtain ⟨v, hv, hzero⟩ := orthogonal_test π (admissible hR P σ ν hd)
    (normalizedInductionCompactUnitary (R := R) P σ ν) U hU z hTest
  have hb : b x = 0 := by
    by_contra hb
    apply hv
    apply eq_zero_of_irreducible_orbit_inner σ hd.1.1 hb
    intro l
    refine tendsto_nhds_unique (hRay x v l H hH) (tendsto_const_nhds.congr fun t => ?_)
    rw [hzero x hx, mul_zero]
  simpa only [hb, map_zero, inner_zero_right] using hRay x y m H hH

set_option maxHeartbeats 650000 in
private theorem shared_limit (hR : R.IsInnerType)
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (Y : GKModule.{u,v,max v w} R) (hd : IsLanglandsData P σ ν) (hq : IsLanglandsQuotient P σ ν Y)
    (π : HilbertRepresentation.{v,max v w} G) (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hu : ∀ (k : R.maximalCompact) (a b : π.Space),
      ⟪π.action (k : G) a, π.action (k : G) b⟫_ℂ = ⟪a,b⟫_ℂ)
    (U : (hilbertGKModule R π).StableLattice)
    (p : ((hilbertGKModule R π).ofStable U).Space →ₗ[ℂ] Y.Space)
    (hp : ((hilbertGKModule R π).ofStable U).IsIntertwiner Y p) (hs : Function.Surjective p) :
    ∃ (x' y' : harishChandraSpace R π.toFrechet) (m : P.zeroLeviSubgroup) (c : ℂ),
      x' ∈ U.val ∧ c ≠ 0 ∧ ∀ H : P.splitPart, (∀ α ∈ P.positiveRoots, 0 < α H) →
        Tendsto (fun t : ℝ => Complex.exp ((P.rho (t • H) : ℂ) - ν (t • H)) *
          @inner ℂ π.Space _ y'.val (π.action ((P.splitPartExp (t • H) : G) * (m : G)) x'.val))
          atTop (𝓝 c) := by
  let I := P.normalizedInduction σ ν
  obtain ⟨hirr, ρ, d, hHC, q, hq, hsurj⟩ := hq
  obtain ⟨rfl, rfl⟩ := harishChandraActions_eq I.toFrechet hHC
  change (hilbertGKModule R I).IsIntertwiner Y q at hq
  have hqNe : q ≠ 0 := by
    let : Nontrivial Y.Space := hirr.1
    obtain ⟨a, ha⟩ := exists_ne (0 : Y.Space)
    obtain ⟨x₀, rfl⟩ := hsurj a
    exact fun he => ha (he ▸ LinearMap.zero_apply x₀)
  obtain ⟨b, z, ⟨x, hx⟩, hTest, hRay⟩ := inducedLeadingCoefficients
    (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit hR P σ ν hd
  have ha := admissible hR P σ ν hd
  have hi := normalizedInductionCompactUnitary (R := R) P σ ν
  obtain ⟨y, hy, hy0⟩ := orthogonal_test I ha hi hq.stableKernel
    (hq.stableKernel_lt_top hqNe) z hTest
  obtain ⟨m, hm⟩ : ∃ m : P.zeroLeviSubgroup, ⟪z y, σ.action m (b x)⟫_ℂ ≠ 0 := by
    by_contra! h
    exact hy (eq_zero_of_irreducible_orbit_inner σ hd.1.1 hx h)
  have hann (a : harishChandraSpace R I.toFrechet) (h : q a = 0) :
      @inner ℂ I.Space _ y.val a.val = 0 := by
    have ho := hy0 a h 1
    rw [map_one] at ho
    exact ho
  let h := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let V := subRep R π hadm h U.val U.prop
  have hV := isAdmissibleLC_subRep R π hadm h U.val U.prop
  obtain ⟨F, hF, _, hr⟩ := exists_intertwiner_subRep R π hadm h U.val U.prop
  let T := F.codRestrict U.val fun x => hr.le (LinearMap.mem_range_self F x)
  let r := p.comp T
  have hrint : (hilbertGKModule R V).IsIntertwiner Y r := by
    constructor
    · intro k a
      refine Eq.trans (congrArg p ?_) (hp.1 k (T a))
      exact Subtype.ext (hF.1 k a)
    · intro Z a
      refine Eq.trans (congrArg p ?_) (hp.2 Z (T a))
      exact Subtype.ext (hF.2 Z a)
  obtain ⟨y', he⟩ := hilbertQuotientCoefficientTransfer (R := R) I V _ _ hHC _ _
    (isHarishChandraModuleOf_harishChandra R V.toFrechet) Y q r hq hrint hsurj ha hV hi
    (fun k a b => hu k a.val b.val) y hann
  obtain ⟨a, ha⟩ := hs (q x)
  obtain ⟨x', hx'⟩ : a.val ∈ LinearMap.range F := hr.symm ▸ a.prop
  have htx : T x' = a := Subtype.ext hx'
  have hEq := he x x' (show q x = p (T x') by rw [htx, ha])
  let j := π.restrictSubIncl (hcClosure R π U.val) (isClosed_hcClosure R π U.val)
    (hcClosure_invariant R π hadm h U.val U.prop)
  let J := harishChandraSpaceMap R (π₁ := V) (π₂ := π) j (fun _ _ => rfl)
  refine ⟨J x', J y', m, _, ?_, hm, fun H hH => ?_⟩
  · exact (mem_hcClosure_iff R π hadm h U.val U.prop (J x')).mp x'.val.prop
  · exact (hRay x y m H hH).congr fun t => congrArg (_ * ·) (hEq _)

end StandardSubquotient

open StandardSubquotient

private theorem dual_open (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hd : IsLanglandsData P σ ν) (a : P.splitPart)
    (ha : ∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re) :
    ∀ α ∈ P.positiveRoots, 0 < α a := by
  intro α hα
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  have hPos := hd.2 α hα H hH
  rw [← ha H, traceForm_comm (a : 𝔸) (H : 𝔸), hH a] at hPos
  exact hPos

set_option maxHeartbeats 850000 in
/-- The nonzero leading term of a quotient cannot occur at the original
parameter norm on a proper submodule. -/
theorem langlandsSubquotientBound (R : RealReductiveGroup 𝔸 G) :
    LanglandsSubquotientBoundStatement.{u,v,w} R := by
  intro hR P₀ hMin P σ ν P' σ' ν' Y hStd hStd' hd hd' hq X U hU r hr hs a a' ha ha'
  have hOpen := dual_open P σ ν hd a ha
  have hOpen' := dual_open P' σ' ν' hd' a' ha'
  obtain ⟨hClosed, hRho⟩ := standardParabolicClosedChamber P P₀ hStd a hOpen
  obtain ⟨_, hRho'⟩ := standardParabolicClosedChamber P' P₀ hStd' a' hOpen'
  let a₀ : P₀.splitPart := ⟨a, hStd.1 a.2⟩
  let π := P'.normalizedInduction σ' ν'
  obtain ⟨x, y, m, c, hx, hc, hRay⟩ := shared_limit hR P σ ν Y hd hq π
    (admissible hR P' σ' ν' hd') (normalizedInductionCompactUnitary (R := R) P' σ' ν') U r hr hs
  let f : ℝ → ℂ := fun t =>
    @inner ℂ π.Space _ y.val (π.action ((P.splitPartExp (t • a) : G) * (m : G)) x.val)
  let p : ℂ := ν a - (P.rho a : ℂ)
  have hLim : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ) * p) * f t) atTop (𝓝 c) := by
    simpa only [f, p, normalizedRayExponent_eq] using hRay a hOpen
  have hCross : traceForm (a : 𝔸) (a : 𝔸) ≤ traceForm (a' : 𝔸) (a : 𝔸) := by
    have hExp (t : ℝ) : (P₀.splitPartExp (t • a₀) : G) = (P.splitPartExp (t • a) : G) := by
      rw [P₀.coe_splitPartExp, P.coe_splitPartExp]
      rfl
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let q : ℂ := ((traceForm (a' : 𝔸) (a₀ : 𝔸) - P₀.rho a₀ + ε : ℝ) : ℂ)
    obtain ⟨C, hC⟩ := inducedClosedChamberGrowth hR P₀ hMin P' σ' ν' hStd' hd'
      a' ha' x y (m : G) a₀ hClosed ε hε
    have hBound : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ‖Complex.exp (-(t : ℂ) * q) * f t‖ ≤ C :=
      ⟨C, by simpa only [q, f, hExp] using hC⟩
    have hLe := (rayExponentialNormalization f p q _ hc hLim).1 hBound
    change P.rho a = P₀.rho a₀ at hRho
    simp only [p, q, Complex.sub_re, Complex.ofReal_re, ← ha a, hRho] at hLe
    change traceForm (a : 𝔸) (a : 𝔸) - P₀.rho a₀ ≤
      traceForm (a' : 𝔸) (a : 𝔸) - P₀.rho a₀ + ε at hLe
    linarith
  by_contra! hNorm
  have he : (a : 𝔸) = (a' : 𝔸) := by
    by_contra hNe
    have hDiff : (a : 𝔸) - (a' : 𝔸) ∈ P₀.splitPart :=
      P₀.splitPart.sub_mem (hStd.1 a.2) (hStd'.1 a'.2)
    have hPos := P₀.traceForm_self_pos_of_mem hDiff (sub_ne_zero.mpr hNe)
    rw [traceForm_sub_left, traceForm_sub_right, traceForm_sub_right,
      traceForm_comm (a : 𝔸) (a' : 𝔸)] at hPos
    linarith
  obtain ⟨_, _, hLevi⟩ := parabolicOpenChamberDeterminesSubgroups P P' a a' hOpen hOpen' he
  let m' : P'.zeroLeviSubgroup := ⟨(m : G), by rw [← hLevi]; exact m.property⟩
  have hExp (t : ℝ) : (P.splitPartExp (t • a) : G) = (P'.splitPartExp (t • a') : G) := by
    rw [P.coe_splitPartExp, P'.coe_splitPartExp]
    congr 1
    apply Subtype.ext
    change t • (a : 𝔸) = t • (a' : 𝔸)
    rw [he]
  let p' : ℂ := ν' a' - (P'.rho a' : ℂ)
  have hZero : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ) * p') * f t) atTop (𝓝 0) := by
    simpa only [normalizedRayExponent_eq, p', f, hExp, m'] using
      zero_limit hR P' σ' ν' hd' U hU x y hx m' a' hOpen'
  have hRhoEq : P.rho a = P'.rho a' := by
    rw [hRho, hRho']
    exact congrArg P₀.rho (Subtype.ext he)
  have hRe : p.re = p'.re := by
    simp only [p, p', Complex.sub_re, Complex.ofReal_re, hRhoEq, ← ha a, ← ha' a', he]
  have hEq := (rayExponentialNormalization f p p' _ hc hLim).2 hRe _ hZero
  rw [← hEq] at hZero
  exact hc (tendsto_nhds_unique hLim hZero)

end Langlands.RealReductive
