import Langlands.Endoscopy.Weighted.RootOrbitProjection

/-! # Change of the splitting factor on a symmetric root orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits.Coroot
open RootCharacter Principal LocalDuality
open _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  [FiniteDimensional F L] {τ : Gal(L/F)} (hτ : Function.Involutive τ) (g : Gauge τ K)
  {U V : Type*} [CommGroup U] [CommGroup V] {C : TorusComplex Gal(K/F) U V}
  (r : Coroot τ C) (reg : ∀ f : Gal(K/F) → U, IsLocallyConstant f → C.regular f)

/-- Send cocycles on the orbit torus through the product of the signed coroots. -/
def classMap (S : OrbitTorus τ K) (hτ : Function.Involutive τ) (g : Gauge τ K)
    (reg : ∀ f : Gal(K/F) → U, IsLocallyConstant f → C.regular f) :=
  ((r.kernelMap hτ g reg).precomp (S.points hτ) (S.points_action hτ)).classMap

variable [Algebra L K] [IsScalarTower F L K] [IsGalois L K] [IsSepClosure F K]

include hτ reg in
theorem inversion_cycle (x : fixedUnits τ.toRingEquiv) : C.IsCycle (r.inversionProduct g x, 1) := by
  rw [← r.push_eq hτ g reg]
  exact (r.kernelMap hτ g reg).cycle _ ((sequence τ hτ g).delta_lc _)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U'] [CommGroup V']
  {D : TorusComplex W U' V'} {p : W →* Gal(K/F)}

/-- If the dual cycle is nontrivial on one signed coroot, the change of
splitting factor is the quadratic character of the fixed scalar. -/
theorem pair_change (S : OrbitTorus τ K) (d : DualCoroot τ p D) (hp : DenseRange p)
    (P : TorusComplex.Pairing C D)
    (hn : TorusComplex.Natural (r.classMap S hτ g reg) (d.projection S hτ g)
      (tateClassPairing F K S.torus S.isTorus (S.weilAction p) (S.fixed_of_dense hτ g p hp)) P)
    {z : (W → U') × V'} (hz : D.IsCycle z) (i : L →ₐ[F] K) (hne : d.eval i z.2 ≠ 1)
    (χ : fixedUnits τ.toRingEquiv →* ℂˣ)
    (hk : ∀ x, χ x = 1 ↔ x ∈ (relativeNorm τ.toRingEquiv hτ).range) (x : fixedUnits τ.toRingEquiv) :
    P.pair (r.inversionProduct g x, 1) z = χ x := by
  obtain ⟨σ, hσ⟩ := S.exists_reversal i
  exact r.pair_product_of_reversed hτ g reg S.torus S.isTorus (S.points hτ) (S.points_action hτ)
    P (S.weilAction p) (S.fixed_of_dense hτ g p hp) (d.restrict S hτ g)
    (d.restrict_equivariant hτ g S) (d.restrict_killed hτ g S) hn hz (d.fixedPoint S hτ g hp hz)
    rfl (S.axis i) σ hσ (by rw [d.fixedPoint_axis hτ g S hp hz i]; exact hne) χ hk x

end Langlands.Endoscopy.Weighted.RootOrbitUnits.Coroot
