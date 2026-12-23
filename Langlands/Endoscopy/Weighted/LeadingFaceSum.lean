import Langlands.Endoscopy.Weighted.LeadingFaceOrbit

/-! # Integrating the finite face expansion on the centralizer orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.LeadingFan

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {u : Transport T k}

/-- The common finite sum with Arthur's real descent coefficients. Only the
terms with nonzero coefficient need be given. -/
def sumFaces (f : LeadingFan t S u e)
    (B : ∀ Q ∈ faces f.r f.b, ∀ L, dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0 → ℂ) : ℂ :=
  ∑ Q ∈ (faces f.r f.b).attach, ∑ L ∈ leviSpaces (leviRoots f.RH (posSet f.RH (f.q Q))) f.aH,
    if hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L = 0 then 0
    else (dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L : ℂ) * B Q Q.property L hd

theorem integral_sumFaces (f : LeadingFan t S u e) {X : Type*} [MeasurableSpace X] (μ₀ : Measure X)
    (c : ℂ) (B : ∀ Q ∈ faces f.r f.b, ∀ L,
      dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0 → X → ℂ)
    (hB : ∀ Q hQ L hd, Integrable (B Q hQ L hd) μ₀) :
    c * (∫ x, f.sumFaces (fun Q hQ L hd => B Q hQ L hd x) ∂μ₀) =
      f.sumFaces (fun Q hQ L hd => c * ∫ x, B Q hQ L hd x ∂μ₀) := by
  let a := fun (Q : ↥(faces f.r f.b)) L (x : X) =>
    if hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L = 0 then 0
    else (dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L : ℂ) * B Q Q.property L hd x
  let b := fun (Q : ↥(faces f.r f.b)) (x : X) =>
    ∑ L ∈ leviSpaces (leviRoots f.RH (posSet f.RH (f.q Q))) f.aH, a Q L x
  have ha (Q L) : Integrable (a Q L) μ₀ := by
    unfold a
    split_ifs with hd
    · exact integrable_zero _ _ _
    · exact (hB _ _ _ hd).const_mul _
  have hb (Q) : Integrable (b Q) μ₀ := integrable_finsetSum _ fun L _ => ha Q L
  unfold sumFaces
  rw [integral_finsetSum _ (f := b) (fun Q _ => hb Q), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  unfold b
  rw [integral_finsetSum _ (f := a Q) (fun L _ => ha Q L), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  unfold a
  split_ifs with hd
  · simp
  · rw [integral_const_mul, mul_left_comm]

namespace Charts
open ActionOrbital

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {Z : ToralPoint D (AlgebraicClosure k)} {o : Y.LeadingInput d Z}
  {w₀ v w : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {f : LeadingFan t S u e} {J : Residual t v} {JH : Residual u w}
  {l : T ⊆ R} {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance qm [LocallyOfFiniteType G.X.hom] (K : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient K) := borel _
private local instance qb [LocallyOfFiniteType G.X.hom] (K : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient K) := ⟨rfl⟩
private local instance rm : MeasurableSpace (t.relative e S R) := borel _
private local instance rb : BorelSpace (t.relative e S R) := ⟨rfl⟩

variable (C : f.Charts H) (U : Y.At J) (n : rationalPoints Y.C.G)
  (l₀ : rationalPoints Y.M.G) (D₀ : H.H.At JH) (ψ : u.grade w d → ℂ)
  (hL : ∀ Q ∈ faces f.r f.b, ∀ L hd,
    (C.J Q L hd).centralizer H.y ≤ (rationalPoints.map (C.J Q L hd).j).range)
  (hΦ : ∀ Q ∈ faces f.r f.b, ∀ L hd l b g,
    C.C.offsetFactor Q U.compact.K l₀ n
      (rationalPoints.map (C.J Q L hd).l l * (C.J Q L hd).unipotent b * g) =
    C.C.offsetFactor Q U.compact.K l₀ n g)

include hL hΦ in
/-- At a representative of the orbit, place the test inside the finite sum. -/
theorem faceSum_mul (a : rationalPoints H.H.C.G) :
    C.faceSum U l₀ n a * orbitFunction (rationalPoints H.H.C.G) (Lie.targetMapLinear H.H.i F H.y)
      (H.H.f.inflate (D₀.compact.range_eq d) ψ) (Quotient.mk _ a) =
    f.sumFaces fun Q hQ L hd => (C.J Q L hd).faceIntegrand H.y H.stabilizes (hL Q hQ L hd)
      D₀ ψ (C.C.offsetFactor Q U.compact.K l₀ n) (hΦ Q hQ L hd) (Quotient.mk _ a) := by
  unfold faceSum descentFaceSum sumFaces
  rw [Finset.sum_mul, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro Q _
  unfold descentFaceWeight
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro L _
  split_ifs
  · simp
  · unfold Inherited.Parabolic.faceIntegrand Inherited.Parabolic.orbitDescend
    dsimp only
    rw [Inherited.Parabolic.orbitWeight_mk, descend_mk]
    ring

include hL hΦ in
/-- Swap the compact and orbit variables, split the compact integral and
integrate each face with the discriminant of the leading centralizer. -/
theorem positionValue_eq_sum (M : H.Aligned l s g) (hS : SplittingAtZeroStatement.{w})
    (hInv : HeightDifferenceInvariantStatement.{u}) (hi : M.PositionIntegrable U n D₀ ψ) :
    M.positionValue U n D₀ ψ = f.sumFaces fun Q hQ L hd =>
      (C.J Q L hd).orbitIntegral H.y H.stabilizes (hL Q hQ L hd) H.measure D₀ ψ
        (C.C.offsetFactor Q U.compact.K l₀ n) (hΦ Q hQ L hd) := by
  let b := Lie.targetMapLinear H.H.i F H.y
  let V₀ := Y.parabolics.vertices (Y.M.project t e Y.height R) _ o.stabilizes
  let φ := orbitFunction (rationalPoints H.H.C.G) b (H.H.f.inflate (D₀.compact.range_eq d) ψ)
  let B₀ := fun q x => (arthurWeight volume (V₀ (positionMap H.inclusion M.stabilizers n (q, x))) : ℂ) * φ q
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F H.H.C.G
  have := rationalPoint_locallyCompactSpace F H.H.C.G
  have := rationalPoint_secondCountableTopology F H.H.C.G
  have := leftQuotient_locallyCompactSpace (stabilizer (rationalPoints H.H.C.G) b)
  have := Topology.IsOpenQuotientMap.secondCountableTopology
    (leftQuotient_isOpenQuotientMap (stabilizer (rationalPoints H.H.C.G) b))
  have := H.measure.compatible.regular
  have := rationalPoint_locallyCompactSpace F Y.C.G
  have := rationalPoint_secondCountableTopology F Y.C.G
  let μ₀ := (RationalLie.groupHaar Y.base.model).restrict (U.compact.K : Set (rationalPoints Y.C.G))
  have hs := integral_integral_swap (f := B₀) («μ» := H.measure.ν) (ν := μ₀) hi
  let B₁ := fun Q hQ L hd => (C.J Q L hd).faceIntegrand H.y H.stabilizes (hL Q hQ L hd)
    D₀ ψ (C.C.offsetFactor Q U.compact.K l₀ n) (hΦ Q hQ L hd)
  have hint : ∀ Q hQ L hd, Integrable (B₁ Q hQ L hd) H.measure.ν := fun Q hQ L hd =>
    (C.face Q hQ).integrable_offset U hInv l₀ n D₀ ψ _ (hL Q hQ L hd) (hΦ Q hQ L hd)
  refine Eq.trans (congrArg (fun z => (lieDiscriminantFactor F b : ℂ) * z) hs.symm) ?_
  refine Eq.trans ?_ (f.integral_sumFaces H.measure.ν (lieDiscriminantFactor F b) B₁ hint)
  apply congrArg (fun z => (lieDiscriminantFactor F b : ℂ) * z)
  apply integral_congr_ae
  filter_upwards with q
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  refine Eq.trans ?_ (C.faceSum_mul U n l₀ D₀ ψ hL hΦ a)
  dsimp only [B₀]
  rw [integral_mul_const, ← C.integral_eq_faceSum U hS]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg Complex.ofReal (Y.parabolics.weight_vertices _ _ o.stabilizes volume
    (rationalPoints.map H.j a * (n * x)))

end Charts
end Langlands.Endoscopy.Weighted.Facet.LeadingFan
