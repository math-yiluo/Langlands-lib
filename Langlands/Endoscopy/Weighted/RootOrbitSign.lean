import Langlands.Endoscopy.Weighted.RootOrbitEquivalence
import Langlands.Endoscopy.Weighted.SplittingChanges

/-! # The two possible dual signs on a symmetric orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits
open RootCharacter Principal LocalDuality TwistedConjugacy StableOrbit
open _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  [FiniteDimensional F L] [IsSepClosure F K] {τ : Gal(L/F)}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {C : TorusComplex Gal(K/F) U V} {D : TorusComplex W U' V'}
  {p : W →* Gal(K/F)} {reg : ∀ f : Gal(K/F) → U, IsLocallyConstant f → C.regular f}
  {P : TorusComplex.Pairing C D} {hp : DenseRange p} {hτ : Function.Involutive τ}

/-- A signed coroot and its dual with the adjointness required on the orbit torus. -/
structure SymmetricPair (hτ : Function.Involutive τ) (hp : DenseRange p)
    (reg : ∀ f : Gal(K/F) → U, IsLocallyConstant f → C.regular f) (P : TorusComplex.Pairing C D) where
  S : OrbitTorus τ K
  g : Gauge τ K
  r : Coroot τ C
  d : DualCoroot τ p D
  natural : TorusComplex.Natural (r.classMap S hτ g reg) (d.projection S hτ g)
    (tateClassPairing F K S.torus S.isTorus (S.weilAction p) (S.fixed_of_dense hτ g p hp)) P

namespace SymmetricPair
variable (b : SymmetricPair hτ hp reg P) {z : (W → U') × V'} (hz : D.IsCycle z)

include hz in
theorem eval_eq (i j : L →ₐ[F] K) : b.d.eval i z.2 = b.d.eval j z.2 := by
  obtain ⟨σ, h⟩ := WeilGm.embeddingActionTransitive F L K j i
  change σ.toAlgHom.comp j = i at h
  have he := (b.d.fixedPoint b.S hτ b.g hp hz).property σ (b.S.axis j)
  rw [b.S.axis_action, h, b.d.fixedPoint_axis, b.d.fixedPoint_axis] at he
  exact he

include hz in
theorem eval_neg (i : L →ₐ[F] K) (hi : b.d.eval i z.2 ≠ 1) : b.d.eval i z.2 = -1 := by
  have h := b.eval_eq hz (i.comp τ.toAlgHom) i
  rw [b.d.neg] at h
  have hs : (b.d.eval i z.2 : ℂ) ^ 2 = 1 := by
    have he := inv_mul_cancel (b.d.eval i z.2)
    rw [h] at he
    rw [pow_two, ← Units.val_mul, he, Units.val_one]
  exact Units.val_eq_neg_one.mp ((sq_eq_one_iff.mp hs).resolve_left (fun e => hi (Units.ext e)))

include hz in
theorem fixedPoint_one (i : L →ₐ[F] K) (hi : b.d.eval i z.2 = 1) :
    b.d.fixedPoint b.S hτ b.g hp hz = 1 := by
  apply Subtype.ext
  apply b.S.dual_ext hτ b.g
  intro j
  rw [b.d.fixedPoint_axis, b.eval_eq hz j i, hi]
  rfl

variable [Algebra L K] [IsScalarTower F L K] [IsGalois L K]

/-- The locally constant change contributed by this pair. -/
def change (x : fixedUnits τ.toRingEquiv) : splittingChanges C := b.r.change hτ b.g reg x

theorem pair_trivial (i : L →ₐ[F] K) (hi : b.d.eval i z.2 = 1) (x : fixedUnits τ.toRingEquiv) :
    pairChange reg P hz (b.change x) = 1 := by
  let j := b.r.kernelMap hτ b.g reg
  let f := b.S.pointEquiv hτ b.g
  let j' := j.precomp (b.S.points hτ) (b.S.points_action hτ)
  have hj : j'.character P hz = 1 := by
    have ht := descendedTate_restrict F K b.S.torus b.S.isTorus j' P (b.S.weilAction p)
      (b.S.fixed_of_dense hτ b.g p hp) (b.d.restrict b.S hτ b.g)
      (b.d.restrict_equivariant hτ b.g b.S) (b.d.restrict_killed hτ b.g b.S) b.natural hz
      (b.d.fixedPoint b.S hτ b.g hp hz) rfl
    rw [b.fixedPoint_one hz i hi, map_one] at ht
    exact ht
  let δ := (sequence τ hτ b.g).delta x⁻¹
  let c := mapCocycle f.symm.toMonoidHom (b.S.pointEquiv_symm_action hτ b.g) δ
  have hc : IsLocallyConstant c.val := ((sequence τ hτ b.g).delta_lc x⁻¹).comp f.symm
  have he : j'.push c = j.push δ := by
    refine Prod.ext (funext fun σ => ?_) rfl
    exact congrArg j.incl (f.apply_symm_apply (δ.val σ))
  have h := j'.character_class P hz c hc
  rw [hj, he] at h
  change P.pair (b.r.inversionProduct b.g x, 1) z = 1
  rw [← b.r.push_eq hτ b.g reg]
  exact h.symm

/-- The sign formula includes the case of a trivial dual coordinate. -/
theorem pair (i : L →ₐ[F] K) (χ : fixedUnits τ.toRingEquiv →* ℂˣ)
    (hk : ∀ x, χ x = 1 ↔ x ∈ (relativeNorm τ.toRingEquiv hτ).range) (x : fixedUnits τ.toRingEquiv) :
    pairChange reg P hz (b.change x) = if b.d.eval i z.2 = 1 then 1 else χ x := by
  split
  · exact b.pair_trivial hz i ‹_› x
  · exact b.r.pair_change hτ b.g reg b.S b.d hp P b.natural hz i ‹_› χ hk x

end SymmetricPair
end Langlands.Endoscopy.Weighted.RootOrbitUnits
