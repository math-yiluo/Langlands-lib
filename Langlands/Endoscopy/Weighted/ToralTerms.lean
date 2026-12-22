import Langlands.Endoscopy.Weighted.ToralClasses
import Langlands.Endoscopy.Weighted.ChartDiscriminant
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof
import Langlands.Endoscopy.Weighted.WeightedCount

/-! # Matching the weighted orbital integrals of nearby classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration ActionOrbital
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie GroupScheme.Lie.FieldLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000

private theorem conjugate_of_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type*} [MulAction G L] {z y : L} {r : G} (hr : r • z = y)
    {H : Subgroup G} (hs : H = stabilizer G z) :
    ∃ φ : H ≃ₜ* stabilizer G y, ∀ a : H, (φ a).val = r * a.val * r⁻¹ := by
  subst H
  exact ⟨stabilizerConj hr.symm, stabilizerConj_apply hr.symm⟩

/-- Compare the integrals when a simultaneous change of the vector preserves
its stabilizer, discriminant factor and orbit test before conjugation. -/
theorem weightedLieIntegral_eq_of_same_locus {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {L : Type*} [LieRing L]
    [LieAlgebra F L] {G : Type u} [Group G] [MulAction G L] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hsc : SecondCountableTopology G) (ht2 : T2Space G)
    (x z y : L) (r : G) (hr : r • z = y) (hs : stabilizer G x = stabilizer G z)
    (hd : lieDiscriminantFactor F x = lieDiscriminantFactor F y)
    (hy : IsClosed (stabilizer G y : Set G))
    [mx : MeasurableSpace (LeftQuotient (stabilizer G x))]
    [bx : BorelSpace (LeftQuotient (stabilizer G x))]
    [my : MeasurableSpace (LeftQuotient (stabilizer G y))]
    [byq : BorelSpace (LeftQuotient (stabilizer G y))]
    (dg : Measure G) [hdg : dg.IsMulLeftInvariant]
    (dt : Measure (stabilizer G x)) [hdtH : dt.IsHaarMeasure] [hdtR : dt.IsMulRightInvariant]
    (dt' : Measure (stabilizer G y)) [hdtH' : dt'.IsHaarMeasure] [hdtR' : dt'.IsMulRightInvariant]
    (hdt : ∃ H : Subgroup (stabilizer G x), IsCompact (H : Set (stabilizer G x)) ∧
      (∀ J : Subgroup (stabilizer G x), IsCompact (J : Set (stabilizer G x)) → J ≤ H) ∧
        dt (H : Set (stabilizer G x)) = 1)
    (hdt' : ∃ H : Subgroup (stabilizer G y), IsCompact (H : Set (stabilizer G y)) ∧
      (∀ J : Subgroup (stabilizer G y), IsCompact (J : Set (stabilizer G y)) → J ≤ H) ∧
        dt' (H : Set (stabilizer G y)) = 1)
    (ν : Measure (LeftQuotient (stabilizer G x))) (ν' : Measure (LeftQuotient (stabilizer G y)))
    (hν : IsCompatible (stabilizer G x) dg dt ν) (hν' : IsCompatible (stabilizer G y) dg dt' ν')
    {I I' : Type*} [Finite I] [Finite I'] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (mu : Measure V)
    [mu.IsAddHaarMeasure] (Y : LeftQuotient (stabilizer G x) → I → V)
    (Y' : LeftQuotient (stabilizer G y) → I' → V)
    (hY : ∀ g : G, arthurWeight mu (Y' (Quotient.mk _ (r * g))) =
      arthurWeight mu (Y (Quotient.mk _ g)))
    (f : L → ℂ) (hf : ∀ g : G, f (g • x) = f (g • z)) :
    weightedLieIntegral F G x ν mu Y f = weightedLieIntegral F G y ν' mu Y' f := by
  have := hsc
  have := ht2
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : LocallyCompactSpace (stabilizer G y) := hy.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨φ, hφ⟩ := conjugate_of_eq hr hs
  have hpres : MeasurePreserving φ dt dt' :=
    measurePreserving_of_largestCompact φ dt dt' hdt hdt'
  obtain ⟨q, hq, -, hall⟩ := conjugateMeasure G (stabilizer G x) (stabilizer G y) hy r φ
    hφ dg dt dt' hpres ν hν
  have hqm : MeasurePreserving q.toMeasurableEquiv ν ν' := hall ν' hν'
  unfold weightedLieIntegral
  rw [hd]
  refine congrArg ((lieDiscriminantFactor F y : ℂ) * ·) ?_
  unfold arthurIntegral
  rw [← hqm.integral_comp' (arthurIntegrand mu Y' (orbitFunction G y f))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  induction t using Quotient.inductionOn with
  | h g =>
    have hqg : q.toMeasurableEquiv (Quotient.mk _ g) = Quotient.mk _ (r * g) := hq g
    simp only [arthurIntegrand, hqg, hY g]
    refine congrArg (_ * ·) ?_
    change f (g⁻¹ • x) = f ((r * g)⁻¹ • y)
    rw [hf, ← hr, mul_inv_rev, mul_smul, inv_smul_smul]

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
    {U : LocalLieFamily C e} {b b' : RegularParameter π ρ S}
    {X Y : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- The partner in the second orbit has exactly the same integral tests
before the rational change of representative. -/
def IntegralMatch (U : LocalLieFamily C e) (b b' : RegularParameter π ρ S)
    (X Y : ToralPoint D K) (c : LeviClasses (U.y b)) (d : LeviClasses (U.y b')) : Prop :=
  ∃ z, C.JointDiagonalization X Y (U.leviPoint b c) z ∧
    (∃ n : rationalPoints C.M, U.leviPoint b' d = n • z) ∧
    ∀ g : rationalPoints C.G,
      g • Lie.targetMapLinear C.i F (U.leviPoint b c) ∈ RationalLie.lattice C.B ↔
        g • Lie.targetMapLinear C.i F z ∈ RationalLie.lattice C.B

variable {c : LeviClasses (U.y b)} {d : LeviClasses (U.y b')}

theorem IntegralMatch.classMatch (h : U.IntegralMatch b b' X Y c d) : U.ClassMatch b b' X Y c d := by
  obtain ⟨z, hz, hn, -⟩ := h
  exact ⟨z, hz, hn⟩

theorem IntegralMatch.discriminant (h : U.IntegralMatch b b' X Y c d)
    (hb : toralOrbit S X = b.val) (hb' : toralOrbit S Y = b'.val)
    (hv : ∀ i, (ν) (X (D.datum.root i)) = (ν) (Y (D.datum.root i))) :
    lieDiscriminantFactor F ((U.family.data b).point c) =
      lieDiscriminantFactor F ((U.family.data b').point d) := by
  obtain ⟨_, ⟨hr, hs, -⟩, -⟩ := h
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (weylUnitCentralizer _ _) b X hb
  obtain ⟨B⟩ := OrdinaryChart.nonempty U (weylUnitCentralizer _ _) b' Y hb'
  have hx := A.discriminant hr c
  have hy := B.discriminant hs d
  have hn := FML.ord_of_ne_zero F ((map_ne_zero (algebraMap F K)).mp
    (hx.trans_ne hr.rootProduct_ne_zero))
  have hm := FML.ord_of_ne_zero F ((map_ne_zero (algebraMap F K)).mp
    (hy.trans_ne hs.rootProduct_ne_zero))
  have hp : (ν) X.rootProduct = (ν) Y.rootProduct := by
    classical
    let := Fintype.ofFinite D.I
    suffices ∀ s : Finset D.I, (ν) (∏ i ∈ s, X (D.datum.root i)) =
        (ν) (∏ i ∈ s, Y (D.datum.root i)) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, AddValuation.map_mul,
        AddValuation.map_mul, hv i, ih]
  rw [← hx, ← hy, LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ hn,
    LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ hm, WithTop.coe_inj,
    Int.cast_inj] at hp
  unfold lieDiscriminantFactor
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hn,
    LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hm, hp]

variable {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
attribute [local instance] pointTop relativeMeasurable relativeBorel

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
local instance : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
local instance : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

local instance : MeasurableSpace (rationalPoints G) := borel _

local instance : BorelSpace (rationalPoints G) := ⟨rfl⟩

section
variable {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} {x y : RationalLie.Space M}
    (A : LocalParabolics B i) {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (pr : (rationalCharacters M →+ ℝ) →ₗ[ℝ] W) (dv : Measure W) [dv.IsAddHaarMeasure]
    (O : LocalOrbit i x) (O' : LocalOrbit i y)

private theorem weight_shift (c : LeviClasses x) (d : LeviClasses y)
    (n : rationalPoints M) (g : rationalPoints G) :
    arthurWeight dv ((O'.data A pr dv).Y d (Quotient.mk _ (rationalPoints.map i n * g))) =
      arthurWeight dv ((O.data A pr dv).Y c (Quotient.mk _ g)) := by
  refine (O'.weight A pr dv d _).trans (Eq.trans ?_ (O.weight A pr dv c g).symm)
  have hv : A.vertex pr (rationalPoints.map i n * g) =
      fun a => pr (-valuationHeight M n) + A.vertex pr g a :=
    funext (A.vertex_mul pr n g)
  rw [hv, arthurWeight_add_const]

private theorem unitTest_eq {G L : Type*} [SMul G L] {x z : L} {U : Set L}
    (h : ∀ g : G, g • x ∈ U ↔ g • z ∈ U) (g : G) :
    unitTest U (g • x) = unitTest U (g • z) := by
  classical
  unfold unitTest
  rw [Set.indicator_apply, Set.indicator_apply, h]

private theorem term_match [IsAffine M.X.left]
    (m : (O.data A pr dv).Measures) (m' : (O'.data A pr dv).Measures)
    (hm : m.Standard) (hm' : m'.Standard) (c : LeviClasses x) (d : LeviClasses y)
    (z : RationalLie.Space G) (n : rationalPoints M)
    (hr : rationalPoints.map i n • z = (show RationalLie.Space G from (O'.data A pr dv).point d))
    (hs : stabilizer (rationalPoints G) (show RationalLie.Space G from (O.data A pr dv).point c) =
      stabilizer (rationalPoints G) z)
    (hd : lieDiscriminantFactor F (show RationalLie.Space G from (O.data A pr dv).point c) =
      lieDiscriminantFactor F (show RationalLie.Space G from (O'.data A pr dv).point d))
    (hf : ∀ g : rationalPoints G,
      g • (show RationalLie.Space G from (O.data A pr dv).point c) ∈ RationalLie.lattice B ↔
        g • z ∈ RationalLie.lattice B) :
    weightedLieIntegral F (O.data A pr dv).G ((O.data A pr dv).point c) (m.ν c)
        (O.data A pr dv).μ ((O.data A pr dv).Y c) (unitTest (O.data A pr dv).U) =
      weightedLieIntegral F (O'.data A pr dv).G ((O'.data A pr dv).point d) (m'.ν d)
        (O'.data A pr dv).μ ((O'.data A pr dv).Y d) (unitTest (O'.data A pr dv).U) := by
  exact weightedLieIntegral_eq_of_same_locus (F := F) (L := RationalLie.Space G)
    (G := rationalPoints G) (mx := (O.data A pr dv).quot c) (bx := (O.data A pr dv).borelQ c)
    (my := (O'.data A pr dv).quot d) (byq := (O'.data A pr dv).borelQ d)
    (hdtH := m.haar c) (hdtR := m.right c) (hdtH' := m'.haar d) (hdtR' := m'.right d)
    (rationalPoint_secondCountableTopology F G) (rationalPoint_t2Space F G)
    ((O.data A pr dv).point c) z ((O'.data A pr dv).point d) (rationalPoints.map i n)
    hr hs hd (O'.closed d) (RationalLie.groupHaar B) (m.dt c) (m'.dt d) (hm c) (hm' d)
    (m.ν c) (m'.ν d) (m.compatible c) (m'.compatible d) dv
    ((O.data A pr dv).Y c) ((O'.data A pr dv).Y d) (weight_shift A pr dv O O' c d n)
    (unitTest (RationalLie.lattice B)) (unitTest_eq hf)
end

theorem IntegralMatch.unitTerm_eq (h : U.IntegralMatch b b' X Y c d) (hu : U.Standard)
    (hb : toralOrbit S X = b.val) (hb' : toralOrbit S Y = b'.val)
    (hv : ∀ i, (ν) (X (D.datum.root i)) = (ν) (Y (D.datum.root i))) :
    (U.family.data b).unitTerm (U.family.measures b) c =
      (U.family.data b').unitTerm (U.family.measures b') d := by
  have hd := h.discriminant hb hb' hv
  unfold LieSumData.unitTerm
  obtain ⟨z, hz, ⟨n, hn⟩, hf⟩ := h
  have hr : rationalPoints.map C.i n • Lie.targetMapLinear C.i F z =
      (show RationalLie.Space C.G from (U.family.data b').point d) := by
    change _ = Lie.targetMapLinear C.i F (U.leviPoint b' d)
    rw [hn, target_smul]
  exact term_match C.parabolics (LeviHeight.project C.P C.L ρ e U.height) volume
    (U.orbit b) (U.orbit b') (U.measures b) (U.measures b') (hu b) (hu b') c d
    (Lie.targetMapLinear C.i F z) n hr hz.stabilizer_eq hd hf

end LocalLieFamily
end Langlands.Endoscopy.Weighted
