import Langlands.Endoscopy.Weighted.ShiftedPinnedCharacter

/-! # The character comparison before choosing a group pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open CentralProjection LocalDuality TwistedConjugacy Multiplicative TorusAbelianization
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
open GeometricIntegralForms LatticeExponential CocharacterComplex TorusLogCup Tate
open groupCohomology ClassFieldTheory.Local GaloisCohomology.Local

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {G C H : GroupScheme (Spec (CommRingCat.of F))}
  {i : B.n.group ⟶ G} (P : B.TorusPlacement i)

namespace AmbientCoordinates

variable {L P} (a : L.AmbientCoordinates P)
  {δ : H ⟶ G} {q : C ⟶ H} {h : IsSimplyConnectedDerivedCover δ q} (f : M.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)
  {R : P.Twist} {W J₁ J₂ : Type} [Group W] [TopologicalSpace W] [Group J₁] [Group J₂]
  [MulDistribMulAction W J₁] [MulDistribMulAction W J₂]
  {ρ' : J₁ →* J₂} {π : W →* (SeparableClosure F ≃ₐ[F] SeparableClosure F)}
  {Z : WeilTorus ((lattices π (R.twisted h)).dual continuousDual) ρ'}
  (e : R.Relation h Z) (param : ∀ y, e.s (ofAdd (a.l y)) = (L.target.q.s y).toMul)

variable {N : Type} [CommGroup N] [MulDistribMulAction W N]
  (c : Coefficients π N) (phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)
  (onto : Function.Surjective ((AlgEquiv.restrictNormalHom L.target.L).comp π))
  (I : InflationInvariant ((AlgEquiv.restrictNormalHom L.target.L).comp π) (c.finite L.target.L)
    (finiteInvariant F L.target.L (SeparableClosure F)) phase)

/-- The twisted pairing uses the torus of the full simply connected cover. -/
def twistedForm (R : P.Twist) (h : IsSimplyConnectedDerivedCover δ q) :=
  pairing c phase (R.twisted h) (P.choice h).scPreimage_isTorus R.torus continuousDual

include param onto I in
/-- The character on the stabilizer is computed using just the kernel map. -/
theorem kernel_character :
    (kernelPoints (SeparableClosure F) (R.killed a.A h f hsq)).character
      (twistedForm c phase R h) Z.cycle = L.target.orbit.χ := by
  refine (descendedTate_restrict F (SeparableClosure F) T₀ a.A.torus _ _
    (KernelMap.action π T₀) (KernelMap.fixed L.target.Z.coord.split onto)
    (dualMap (post F (SeparableClosure F) (P.intoPreimage a.A h f hsq)))
    ((kernelLattice π (R.killed a.A h f hsq)).eqv continuousDual)
    ((kernelLattice π (R.killed a.A h f hsq)).trivial_d continuousDual)
    (pairing_kernel c phase (P.choice h).scPreimage_isTorus R.torus
      (R.killed a.A h f hsq) continuousDual L.target.Z.coord.split onto I a.A.torus)
    Z.cycle L.target.dual (a.projected f hsq e param)).trans ?_
  exact L.target.character.symm

include a hsq param onto I in
/-- The inverse-transporter weight is the restriction from the full ambient group.
    The embedding of the orbit into a pinned group is not needed. -/
theorem weight_restrict : L.weight = (e.omega c phase).comp (rationalPoints.map i) := by
  have hp := (hasParameter_iff (SeparableClosure F) (P.choice h)
    (P.ambientPairing c phase h (regA := continuousDual) (identityMap _)) e.hy
    (e.omega c phase)).mpr rfl
  let r := TorusPlacement.Twist.restriction (P := P) a.A h f hsq π
  exact (P.inclusion L.target.orbit h f hsq).val.weight_eq_restrict hp r
    (P.ambient_natural a.A c phase h f hsq (identityMap _) (continuousDual_map _))
    (twistedForm c phase R h) (kernelPoints (SeparableClosure F) (R.killed a.A h f hsq))
    (fun _ hz => hz) (dualMap (post F (SeparableClosure F) (P.intoPreimage a.A h f hsq)))
    ((kernelLattice π (R.killed a.A h f hsq)).eqv continuousDual)
    ((kernelLattice π (R.killed a.A h f hsq)).trivial_d continuousDual) continuousDual_one
    (P.twisted_natural a.A c phase (P.choice h).scPreimage_isTorus R.torus
      (R.killed a.A h f hsq) continuousDual continuousDual_one)
    Z.cycle (a.kernel_character f hsq e param c phase onto I)
    (dualTwist (SeparableClosure F) R.θ) (R.invariant a.A h f hsq π) e.s e.t
    (fun w => KernelMap.action π P.T w e.s)
    ((r.comm e.s).symm.trans (congrArg
      (dualMap (post F (SeparableClosure F) (P.intoPreimage a.A h f hsq))) e.adjoint))
    e.relation (fun w => r.eq₀ w e.s)

end AmbientCoordinates
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
