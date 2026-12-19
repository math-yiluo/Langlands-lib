import Langlands.Endoscopy.Weighted.LieClassConjugation
import Langlands.Endoscopy.Weighted.LieIntegralPinning
import Langlands.Endoscopy.Weighted.WeightTransportProof

/-! # Change of variables in a weighted Lie class term -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open ActionOrbital MulAction MeasureTheory QuotientIntegration

section
variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- The reduced adjoint determinant is invariant under Lie equivalences. -/
theorem lieDiscriminant_equiv (e : L ≃ₗ⁅F⁆ L) (x : L) :
    lieDiscriminant F (e x) = lieDiscriminant F x := by
  let A := LieAlgebra.ad F L x
  let B := LieAlgebra.ad F L (e x)
  have hi (y : L) : e (A y) = B (e y) := e.map_lie x y
  have h : (LinearMap.ker A).map e.toLinearEquiv.toLinearMap = LinearMap.ker B := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact LinearMap.mem_ker.mpr ((hi z).symm.trans (by rw [LinearMap.mem_ker.mp hz, map_zero]))
    · intro hy
      refine ⟨e.symm y, LinearMap.mem_ker.mpr (e.injective ?_), e.apply_symm_apply _⟩
      change e (A (e.symm y)) = e 0
      rw [hi, e.apply_symm_apply, LinearMap.mem_ker.mp hy, map_zero]
  let E := Submodule.Quotient.equiv (LinearMap.ker A) (LinearMap.ker B) e.toLinearEquiv h
  unfold lieDiscriminant
  dsimp only
  rw [← LinearMap.det_conj _ E]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := E.surjective y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    E.symm_apply_apply]
  induction z using Submodule.Quotient.induction_on with
  | _ z => exact congrArg (Submodule.Quotient.mk (p := LinearMap.ker B)) (hi z).symm

namespace LieSumData
variable (D : LieSumData F) (m : D.Measures) (i j : D.C)

/-- An automorphism preserving the test lattice may be followed by a
rational conjugation `r` to reach the chosen representative. -/
structure TermTransport where
  α : D.G ≃* D.G
  e : D.L ≃ₗ⁅F⁆ D.L
  equivariant : ∀ g : D.G, ∀ y : D.L, e (g • y) = α g • e y
  lattice : ∀ y, e y ∈ D.U ↔ y ∈ D.U
  r : D.G
  rational : ∃ a : D.L ≃ₗ⁅F⁆ D.L, ∀ y : D.L, a y = r • y
  point : r • e (D.point i) = D.point j
  E : LeftQuotient (stabilizer D.G (D.point i)) ≃ᵐ LeftQuotient (stabilizer D.G (D.point j))
  quotient : ∀ g : D.G, E (Quotient.mk _ g) = Quotient.mk _ (r * α g)
  measure : MeasurePreserving E (m.ν i) (m.ν j)
  vertices : ∀ q, ∃ t, ∀ a, D.Y j (E q) a = t + D.Y i q a

namespace TermTransport
variable {D m i j} (T : D.TermTransport m i j)

theorem test (q : LeftQuotient (stabilizer D.G (D.point i))) :
    orbitFunction D.G (D.point j) (unitTest D.U) (T.E q) =
      orbitFunction D.G (D.point i) (unitTest D.U) q := by
  induction q using Quotient.inductionOn with
  | _ g =>
    rw [T.quotient]
    change unitTest D.U ((T.r * T.α g)⁻¹ • D.point j) = unitTest D.U (g⁻¹ • D.point i)
    rw [← T.point, mul_inv_rev, mul_smul, inv_smul_smul, ← map_inv, ← T.equivariant]
    by_cases h : g⁻¹ • D.point i ∈ D.U
    · simp only [unitTest, Set.indicator_of_mem h, Set.indicator_of_mem ((T.lattice _).mpr h)]
    · simp only [unitTest, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt (T.lattice _).mp h)]

theorem weight (q : LeftQuotient (stabilizer D.G (D.point i))) :
    arthurWeight D.μ (D.Y j (T.E q)) = arthurWeight D.μ (D.Y i q) := by
  obtain ⟨t, ht⟩ := T.vertices q
  rw [show D.Y j (T.E q) = fun a => t + D.Y i q a from funext ht]
  simpa using weightTransport D.μ D.μ (LinearEquiv.refl ℝ D.V) 1 one_pos
    (by rw [one_smul]; exact (Measure.map_id (μ := D.μ)).symm)
    1 one_pos t (D.Y i q)

include T in
/-- A simultaneous change of representative and conjugation preserves
both the reduced discriminant and the weighted quotient integral. -/
theorem term_eq [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    D.term m j = D.term m i := by
  obtain ⟨a, ha⟩ := T.rational
  have hd : lieDiscriminant F (D.point j) = lieDiscriminant F (D.point i) := by
    rw [← T.point, ← ha, lieDiscriminant_equiv, lieDiscriminant_equiv]
  unfold term weightedLieIntegral lieDiscriminantFactor arthurIntegral
  rw [hd, ← T.measure.integral_comp']
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by simp only [arthurIntegrand, T.test, T.weight]

end TermTransport
end LieSumData
end

namespace LieIntegralPinning

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality TwistedConjugacy ClassFieldTheory.Local GaloisCohomology.Local
open StableOrbit LieOrbitFactor Ramification.Local Nonstandard ConnectedCentreDatum
open GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u v w r s t l m i j

variable {F E K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] [Field K] [Algebra F K] [IsSepClosure F K] [Algebra E K]
  [IsScalarTower F E K] (O : LocalField.TopologicalData F E)
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (D : BasedDatum.{i,j,j})

variable {S : Type v} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type w} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  {P₀ : Type r} {P : Type s} {B : Type t} {Z : Type l} {C : Type m}
  [CommGroup P₀] [CommGroup P] [CommGroup B] [CommGroup Z] [CommGroup C]
  [MulDistribMulAction (K ≃ₐ[F] K) P₀] [MulDistribMulAction (K ≃ₐ[F] K) P]
  [MulDistribMulAction (K ≃ₐ[F] K) B] [MulDistribMulAction (K ≃ₐ[F] K) Z]
  (L : LieAuxiliaryTori d hc P₀ P B Z C)
  (I : LieInertiaData O T D L)
  (M Q J : Type*) [AddCommGroup M] [CommGroup Q] [Group J]
  [MulDistribMulAction (K ≃ₐ[F] K) Q]
  (A : LieAmbientPinning O T D L I M Q J)
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (H : LocalFieldIntegralModel F G)

variable {O T D L I M Q J A H} {N : Type u} [Finite N]
  (U : LieIntegralPinning O T D L I M Q J A H N)
  [IsAffine G.X.left] [MulAction Q V]

/-- The weighted contribution of the specified matching class is zero in the
presence of ramified inertia and transport of the quotient integration data. -/
theorem ramified_value_zero
    (act : ∀ (q : Q) (t : S), A.project q = A.adjoint t → ∀ y : V, q • y = t • y)
    (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (TorusPointsTensorGalois.baseChanged F E T).toGrp)
    (s : fixedDual (torusAction F K T))
    (hχ : d.χ = lieTorusCharacter F K T hT s⁻¹)
    (σ : E ≃ₐ[F] E) (hσ : σ ∈ inertia O F) (w : D.datum.weylGroup)
    (hw : ∀ b, I.twisted σ⁻¹ b = (weylEquiv D w).val.coweightMap b)
    (hr : w ∉ dualRootWeyl D (I.dualPoint s))
    (W : LieSumData F) (meas : W.Measures) (f : W.L → V)
    (P : LieOrbitRepresentatives (fixedGroup (K ≃ₐ[F] K) S)
      (orbit S x.val ∩ fixedPoints (K ≃ₐ[F] K) V) (fun c => f (W.point c)))
    (change : ∀ g ∈ H.integralPoints, ∀ q ∈ A.fixedUnits,
      GaloisPoint.extend F K G (rationalCoeffEquiv F G g) = U.incl q →
      ∀ i j, q • f (W.point i) ∈ orbit (fixedGroup (K ≃ₐ[F] K) S) (f (W.point j)) →
        Nonempty (W.TermTransport meas i j)) :
    W.value meas (fun c => d.factor (f (W.point c))) = 0 := by
  obtain ⟨q, hq, t, ht, hn⟩ := A.exists_nontrivial hT hE s hχ σ hσ w hw hr
  obtain ⟨g, hg, he⟩ := U.integral hq
  apply W.value_zero meas d hc t hn f P
  intro i j hij
  rw [← act q t.val ht] at hij
  obtain ⟨e⟩ := change g hg q hq he i j hij
  exact e.term_eq

end LieIntegralPinning
end Langlands.Endoscopy.Weighted
