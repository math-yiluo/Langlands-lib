import Langlands.Stabilization.Geometric.LocalFullEpsilon
import Langlands.Stabilization.Geometric.LocalAuxiliaryCuspidal
import Langlands.Stabilization.Geometric.LocalInducedTransfer
import Langlands.Stabilization.Geometric.LocalMatchingGerms

/-! The auxiliary cuspidal map for a single weighted difference. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open AlgebraicGeometry.PointTopology
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain}
  {V Y : StableSpace F}

/-- Data at one semisimple parameter for the expansions (3.5) and (3.6)
    in the case without a principal intermediate row. -/
structure IndividualGermAt (P : ComparisonDomain) (C : ComparisonInputs t L) (i : C.E.Idx)
    (A : TargetLevi V (C.E.levi i).Y) (S : Submodule ℂ X.tests.Q)
    (U : AuxiliaryCentre (C.E.levi i).Y) where
  K : Type
  [finiteK : Fintype K]
  a : K → IndividualGermTerm P t L (C.E.levi i).Y
  J : Type
  [finiteJ : Fintype J]
  b : J → Dist X.tests
  g : (C.E.levi i).Y.tests.Index → J → ℂ
  expansion : IndividualExpansion C i A U a b g
  top : ∀ f : S, IndividualTopTerms A U b g f.val

/-- Alternative local data for the transfer argument, using ordinary
    and endoscopic expansions on the source at a norm parameter. -/
structure MatchingGermAt (P : ComparisonDomain) (Q : GermPairDomain)
    (C : ComparisonInputs t L) (i : C.E.Idx) (S : Submodule ℂ X.tests.Q)
    (D : AuxiliaryCentre (C.E.levi i).Y) where
  U : GermCentre M
  W : GermCentre X
  n : TransferParameters (C.E.levi i) U.param D.fibres
  norm : n.norm D.c = U.c
  J : Type
  [finiteJ : Fintype J]
  middle : J → GermPairTerm P Q t L U
  gE : Dist M.tests →ₗ[ℂ] Dist X.tests
  g : Dist M.tests →ₗ[ℂ] Dist X.tests
  tends : Tendsto M.tests.eval (sourceRegularNear L U) (U.near (equisingularSupport L))
  paired : PairedGermExpansion C W middle gE g
  top : ∀ f : S, SourceTopTerms Q t L U W gE g f.val

/-- Descent from one proper Levi of the auxiliary group, including
    parameter compatibility and the two descent identities on the source. -/
structure IndividualDescent (laws : DescentLaws.{0}) (P : ComparisonDomain)
    (C : ComparisonInputs t L) (i : C.E.Idx) (U : StableFibres (C.E.levi i).Y) where
  R : SourceSpace F
  e : LocalWeightedDatum R (WeilAt F)
  levi : TargetLevi (C.E.levi i).Y e.Y
  Q : StableFibres e.Y
  G : StableClassParameter R
  N : RestrictionParameters levi U Q
  n : TransferParameters e G Q
  reps : ∀ c, OrbitRepresentatives R.α (G.fibre (n.norm c))
  W : Type
  [normW : NormedAddCommGroup W]
  [innerW : InnerProductSpace ℝ W]
  [finiteW : FiniteDimensional ℝ W]
  J : Type
  [finiteJ : Fintype J]
  D : InducedDiagram t L R W J
  matchReg : ∀ x (p : levi.W.up.regular),
    (C.E.levi i).Y.tests.eval (levi.W.up.ambient p) ((C.E.levi i).transfer x) =
      e.Y.tests.eval p.val (e.transfer (D.inner.constant laws x))
  lower : ∀ j, ComparisonInputs (D.s j) (D.lower j)
  selected : ∀ j, D.d j ≠ 0 → P (lower j)
  ord : ∀ δ ∈ stableGeom e.Y,
    C.invariant.integral ((D.inner.constant laws).dualMap (e.transfer.dualMap δ)) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap
        ((lower j).invariant.integral (e.transfer.dualMap δ))
  endo : ∀ δ ∈ stableGeom e.Y,
    C.E.integral C.stable ((D.inner.constant laws).dualMap (e.transfer.dualMap δ)) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap
        ((lower j).E.integral (lower j).stable (e.transfer.dualMap δ))

variable {B R : Type} [AddCommGroup B] [AddCommGroup R]

namespace AuxiliaryHeight.FullCentre

variable {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) R}
  (Z : FullCentre Y) (h : H.HeightComparison D) (Ω : Set (Regular Y.φ))
  (S : Submodule ℂ X.tests.Q) (I : Dist Y.tests →ₗ[ℂ] Dist X.tests)
  (m : StableCompactModification Ω S H.orbital (fun p => H.eval p.val))
  [TotallyDisconnectedSpace (rationalPoints Y.J)]

omit [TotallyDisconnectedSpace (rationalPoints Y.J)] in
theorem equivariant_of_separates (sep : Separates Y Ω) {u : H.orbital}
    (he : ∀ (z : Z.lifts) (p : Ω),
      H.eval (Z.shift z p.val) u = (Z.ζ z : ℂ)⁻¹ * H.eval p.val u) :
    Z.Equivariant u := by
  intro z p
  let d := H.chart.linear (Additive.ofMul z.val)
  let w : centralPoints Y.J := ⟨z.val, Z.central z.property⟩
  have ht (q : Regular Y.φ) :
      H.height (H.parameter.index (Z.shift z q)) = H.height (H.parameter.index q) + d := by
    change H.height (H.fibres.Q.value (Y.E.project (z.val * q.val))) =
      H.height (H.fibres.Q.value (Y.E.project q.val)) + d
    rw [← H.factors, ← H.factors, height_mul_left]
  let b := H.height (H.parameter.index p)
  have eq : CentralTranslation.stableMap Y w (u.val (b + d)) = (Z.ζ z : ℂ)⁻¹ • u.val b := by
    apply sep
    intro q hq
    erw [CentralTranslation.stable_eval Y w q, map_smul (Y.tests.eval q),
      H.eval_slice u (b + d) (Z.shift z q), H.eval_slice u b q, ht, he z ⟨q, hq⟩]
    simp only [add_left_inj, smul_eq_mul, mul_ite, mul_zero]
  have ev := congrArg (Y.tests.eval p) eq
  erw [CentralTranslation.stable_eval Y w p, map_smul (Y.tests.eval p),
    H.eval_slice u _ (Z.shift z p), ht] at ev
  simp only [b, ite_true, smul_eq_mul] at ev
  exact ev

/-- The correction has the full central character if both regular rows do. -/
theorem theta_mem (sep : Separates Y Ω) (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : Ω), m.Sr f p = I (Y.tests.eval p.val) f.val)
    (adm : ∀ f, m.Admissible f)
    (reg : ∀ f : S, Z.RegularData Ω (fun p => I (Y.tests.eval p) f.val))
    (hat : ∀ (f : S) (z : Z.lifts) (p : Ω),
      m.Shat f ⟨Z.shift z p.val, (reg f).shift_mem z p.val p.property⟩ =
        (Z.ζ z : ℂ)⁻¹ * m.Shat f p)
    (f : S) : m.θM f ∈ Z.orbital h := by
  apply (Z.mem_orbital_iff h smooth (Z.compact_zero hc) _).mpr
  apply Z.equivariant_of_separates Ω sep
  intro z p
  have eval (q : Ω) :
      H.eval q.val (m.θM f) = m.Shat f q - I (Y.tests.eval q.val) f.val := by
    rw [← m.add_eval_θM (adm f) q, row, add_sub_cancel_left]
  let q : Ω := ⟨Z.shift z p.val, (reg f).shift_mem z p.val p.property⟩
  exact (eval q).trans (by
    dsimp only [q]
    rw [hat, (reg f).law z p.val p.property, eval p, mul_sub])

end AuxiliaryHeight.FullCentre

variable {C : ComparisonInputs t L} {i : C.E.Idx} {U : StableFibres (C.E.levi i).Y}
  {laws : DescentLaws.{0}}

theorem IndividualDescent.vanish (d : IndividualDescent laws P C i U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (δ : Dist d.e.Y.tests) (hd : δ ∈ stableGeom d.e.Y) :
    individualDifference C i ((d.levi.restrict laws).dualMap δ) = 0 := by
  let := d.normW
  let := d.innerW
  let := d.finiteW
  let := d.finiteJ
  exact d.D.induced_individual laws C i d.e d.levi d.N d.n d.reps d.matchReg ih
    d.lower d.selected δ hd (d.ord δ hd) (d.endo δ hd)

variable {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  (Z : FullCentre (C.E.levi i).Y) (h : H.HeightComparison D)
  {K : Type*} (d : K → IndividualDescent laws P C i H.fibres)

/-- The full central image with zero constant terms for the indicated Levis. -/
def individualTarget : Submodule ℂ H.orbital :=
  Z.orbital h ⊓ H.cuspidal laws (fun k => (d k).levi)

theorem mem_individualTarget (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (u : Z.orbital h) (f : X.tests.Q)
    (val : ∀ δ ∈ stableGeom (C.E.levi i).Y, H.value δ u.val = individualDifference C i δ f) :
    u.val ∈ individualTarget Z h d := by
  refine ⟨u.property, (H.mem_cuspidal_iff_induced laws (fun k => (d k).levi)
    (fun k => (d k).Q) _).mpr ?_⟩
  intro k δ hd
  exact (val _ ((d k).N.geometric laws hd)).trans (by rw [(d k).vanish ih δ hd]; rfl)

variable (A : TargetLevi V (C.E.levi i).Y)
  (fin : ∀ c, FiniteDimensional ℂ (LocalTests (C.E.levi i).Y.tests
    (regularNear (C.E.levi i).Y.tests H.parameter.index {c})))
  (S : Submodule ℂ X.tests.Q)

omit [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)] in
theorem expansion_of_individual (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (g : ∀ c, IndividualGermAt P C i A S (H.centre fin c)) :
    H.Expansion A fin S (individualDifference C i) := by
  intro f c
  let := (g c).finiteK
  let := (g c).finiteJ
  exact (g c).expansion.regular ih ((g c).top f)

omit [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)] in
theorem germsOn_of_individual (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (g : ∀ c, IndividualGermAt P C i A S (H.centre fin c)) :
    H.GermsOn S (individualDifference C i) A.W.up.regular :=
  H.germsOn_of_expansion S (individualDifference C i) A fin
    (expansion_of_individual (H := H) A fin S ih g)

omit [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)] in
theorem germsOn_of_matching {Q : GermPairDomain} (N : MatchingLevi L (C.E.levi i) A)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (g : ∀ c, MatchingGermAt P Q C i S (H.centre fin c)) :
    H.GermsOn S (individualDifference C i) N.points := by
  intro f c
  let := (g c).finiteJ
  obtain ⟨u, hs, hr⟩ := N.exists_individual_germ (H.centre fin c) (g c).U (g c).n
    (g c).norm ih ig (g c).tends (g c).paired
  refine ⟨u f.val, fun δ hd => hs _ δ ?_, ?_⟩
  · rwa [AuxiliaryCentre.distributions_eq, regularNear_singleton]
  · have e := eventually_inf_principal.mp (hr f.val ((g c).top f))
    rw [regularNear_singleton] at e
    exact e

variable (Ω : Set (Regular (C.E.levi i).Y.φ))
  (m : StableCompactModification Ω S H.orbital (fun p => H.eval p.val))

/-- The auxiliary map together with its compact modification, with
    the singular formula on the entire geometric space. -/
theorem exists_individual_epsilon {T : Set B}
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (sep : Separates (C.E.levi i).Y Ω) (g : H.GermsOn S (individualDifference C i) Ω)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (sec : HeightSection H.chart Z.lifts T)
    (row : ∀ f (p : Ω),
      m.Sr f p = individualDifference C i ((C.E.levi i).Y.tests.eval p.val) f.val)
    (adm : ∀ f, m.Admissible f) (bound : FullCentre.SectionBound Ω S m T)
    (reg : ∀ f : S, Z.RegularData Ω
      (fun p => individualDifference C i ((C.E.levi i).Y.tests.eval p) f.val))
    (hat : ∀ (f : S) (z : Z.lifts) (p : Ω),
      m.Shat f ⟨Z.shift z p.val, (reg f).shift_mem z p.val p.property⟩ =
        (Z.ζ z : ℂ)⁻¹ * m.Shat f p) :
    ∃ (e : S →ₗ[ℂ] Z.compactOrbital h) (ε : S →ₗ[ℂ] individualTarget Z h d),
      (∀ f, (e f).val = (ε f).val + m.θM f) ∧
      (∀ f (p : Ω), H.eval p.val (e f).val = m.Shat f p) ∧
      (∀ f (p : Ω), H.eval p.val (ε f).val =
        individualDifference C i ((C.E.levi i).Y.tests.eval p.val) f.val) ∧
      ∀ f (δ : Dist (C.E.levi i).Y.tests), δ ∈ stableGeom (C.E.levi i).Y →
        Function.HasFiniteSupport (fun y => δ ((ε f).val.val y)) ∧
          H.value δ (ε f).val = individualDifference C i δ f.val := by
  have theta := Z.theta_mem h Ω S (individualDifference C i) m sep smooth hc row adm reg hat
  obtain ⟨e, a, he, hv, hr, hs⟩ := Z.exists_epsilon h Ω S (individualDifference C i)
    m sep smooth hc sec g row adm bound reg theta
  have hm (f : S) : (a f).val ∈ individualTarget Z h d :=
    mem_individualTarget Z h d ih (a f) f.val (fun δ hd => (hs f δ hd).2)
  exact ⟨e, ((Z.orbital h).subtype.comp a).codRestrict (individualTarget Z h d) hm,
    he, hv, hr, hs⟩

end Langlands.Stabilization.Geometric
