import Langlands.GroupScheme.JordanComponentsProof
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Langlands.Endoscopy.Global.DerivedDimensionReductionProof
import Langlands.Endoscopy.TwistedTransferFactor.ZCentreExactProof

/-! # The old dual torus in the ambient dual group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Polynomial
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.JordanComponents
open Langlands.Stabilization.StandardModel Langlands.Stabilization.StandardModel.MatrixClosure
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.DualRealization

namespace Langlands.Endoscopy.TwistedTransferFactor.ZPair

open Parameter CentreLattice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The powers of a semisimple matrix come from an invertible matrix over the
exponential polynomials independent of the polynomial variable. -/
private theorem spectralPowers (s : ComplexGL n) (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ Φ : Matrix (Fin n) (Fin n) (ExpPolyAlgebra ℂ), IsUnit Φ ∧
      ∀ (a : ℕ) (b : ℂ), (expEval ℂ a b).mapMatrix Φ = s.val ^ a := by
  classical
  obtain ⟨Λ, he⟩ := exists_finset_units_eigenvalues s.isUnit
  have hΛ : ∀ q : ℂ[X], (∀ w ∈ Λ, q.eval (w : ℂ) = 0) → aeval s.val q = 0 := fun q hq =>
    aeval_eq_zero_of_isSemisimple hs fun v hv => by
      obtain ⟨w, hw, rfl⟩ := he v hv
      exact hq w hw
  let A := ExpPolyAlgebra ℂ
  let Φ := spectralSum s.val Λ A fun w => MonoidAlgebra.single w 1
  let Ψ := spectralSum s.val Λ A fun w => MonoidAlgebra.single w⁻¹ 1
  have h : Φ * Ψ = 1 := by
    unfold Φ Ψ
    rw [spectralSum_mul hΛ, ← spectralSum_one hΛ A]
    congr 1
    funext w
    rw [Pi.mul_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]
    rfl
  refine ⟨Φ, ⟨⟨Φ, Ψ, h, mul_eq_one_comm.1 h⟩, rfl⟩, fun a b => ?_⟩
  unfold Φ
  rw [map_spectralSum, ← spectralSum_pow hΛ a]
  simp only [expEval_single, eval_one, one_mul]

/-- Test semisimplicity in a single closed embedding. -/
private theorem semisimpleInAll {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffine G.X.left]
    (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ) (x : rationalPoints G)
    (hx : Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix x).val))
    (m : ℕ) (τ : MatrixRepresentation G (Fin m)) :
    Module.End.IsSemisimple (Matrix.toLin' (τ.rationalMatrix x).val) := by
  have : Mono ρ.hom.hom := hρ.mono_overHom
  obtain ⟨Φ, hΦ, hev⟩ := spectralPowers (ρ.rationalMatrix x) hx
  obtain ⟨y, hy⟩ := exists_expPoly_point ρ hρ x Φ hΦ (fun a => hev a a)
  refine isSemisimple_of_expEval_pow
    (τ.affineMatrix (CommAlgCat.of ℂ (ExpPolyAlgebra ℂ)) y).val _ fun a => ?_
  have he : specialize (expEval ℂ a 0) y = x ^ a := by
    apply ρ.rationalMatrix_injective
    apply Units.ext
    rw [rationalMatrix_specialize, hy, hev, map_pow, Units.val_pow_eq_pow_val]
  have h := rationalMatrix_specialize τ (expEval ℂ a 0) y
  rw [he, map_pow, Units.val_pow_eq_pow_val] at h
  exact h.symm

/-- Conjugate a semisimple matrix into a given maximal torus by comparing the
maximal tori of the closure scheme on complex points. -/
private theorem intoTorus {G T : Subgroup (ComplexGL n)} (hG : Algebraic G)
    (hc : IsConnected (G : Set (ComplexGL n))) (ht : IsMaximalMatrixTorus G T)
    {s : ComplexGL n} (hs : s ∈ G) (hss : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ g ∈ G, g * s * g⁻¹ ∈ T := by
  have : ConnectedSpace (scheme G).X.left := connectedSpace_scheme hc
  let ρ : MatrixRepresentation (scheme G) (Fin n) := incl G
  obtain ⟨x, rfl⟩ := exists_pointMap_eq hG hs
  have he : pointMap G x = ρ.rationalMatrix x := by
    rw [pointMap_apply, ratMat, MatrixRepresentation.rationalMatrix_apply,
      MatrixRepresentation.standard, Grp.id_hom_hom, Category.comp_id,
      MatrixRepresentation.rationalMatrix_apply]
  rw [he] at hss
  obtain ⟨U, j, u, hj, hu⟩ := semisimplePointMaximalTorus ℂ (scheme G) x
    (semisimpleInAll ρ (isClosedSubgroup_incl G) x hss)
  obtain ⟨V, i, hi, hV⟩ := MatrixClosure.exists_isMaximalTorus hG ht
  obtain ⟨-, g, -, hg⟩ := maximalTorusPointsConjugacy ℂ (scheme G) V U i j hi hj
  refine ⟨pointMap G g, pointMap_mem hG g, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, ← hV, ← hg]
  exact SubgroupFunctor.mem_range.mpr ⟨u, hu⟩

private theorem inner_mem_iff {G : Subgroup (ComplexGL n)} {x : ComplexGL n} (hx : x ∈ G)
    (g : ComplexGL n) : g ∈ G ↔ x * g * x⁻¹ ∈ G := by
  refine ⟨fun h => G.mul_mem (G.mul_mem hx h) (G.inv_mem hx), fun h => ?_⟩
  simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem hx) h) hx

/-- In ordinary endoscopy the torus of the connected centralizer is
self-centralizing even in the ambient dual group. -/
theorem fullRank {F : Type} [Field F] [NumberField F] {S : Global.Setting F} {D : S.Datum}
    (R : Global.Realization D) (b : AlgebraicFundamentalGroup.Choice F R.group.G) :
    S.dual ⊓ Subgroup.centralizer ((R.dualModel.embed b).range : Set (ComplexGL S.L.n)) =
      (R.dualModel.embed b).range := by
  let G := S.galoisL.dual
  let H := R.galoisL.dual
  obtain ⟨a⟩ := AlgebraicFundamentalGroup.nonempty_choice F S.twist.star.G S.twist.star.reductive
  have := (Global.Realization.choice_lattice_free_finite a).1
  have := (Global.Realization.choice_lattice_free_finite a).2
  have := (Global.Realization.choice_lattice_free_finite b).1
  have := (Global.Realization.choice_lattice_free_finite b).2
  let j := S.dualModel.embed a
  let k := R.dualModel.embed b
  obtain ⟨-, -, ⟨p, w, hp⟩, hc, -, -⟩ := S.dualModel.isDual a
  obtain ⟨-, -, ⟨q, v, hq⟩, hd, -, -⟩ := R.dualModel.isDual b
  have hj : IsMaximalMatrixTorus G j.range := isMaximalMatrixTorus_of_centralizer
    (isMatrixTorus_range (Module.finBasis ℤ _) j p w hp) hc
  have hk : IsMaximalMatrixTorus H k.range := isMaximalMatrixTorus_of_centralizer
    (isMatrixTorus_range (Module.finBasis ℤ _) k q v hq) hd
  let s : ComplexGL S.galoisL.n := D.datum.s
  have hs : s ∈ G := by
    have h : s * (1 : ComplexGL S.galoisL.n)⁻¹ ∈ S.dual := D.datum.s_mem
    rw [S.dual_eq_galois] at h
    simpa using h
  obtain ⟨x, hx, hxj⟩ := intoTorus S.dualModel.algebraic S.galoisL.connected hj hs D.datum.semisimple
  let t := conjEmbed x⁻¹ j
  have ht : IsMatrixTorus t.range := isMatrixTorus_range (Module.finBasis ℤ _) t (p * (x⁻¹)⁻¹) w
    (conjEmbed_diag x⁻¹ j p w hp)
  have hct := conjEmbed_centralizer x⁻¹ j (inner_mem_iff (G.inv_mem hx)) hc
  have hmt : IsMaximalMatrixTorus G t.range := isMaximalMatrixTorus_of_centralizer ht hct
  have hst : s ∈ t.range := by
    obtain ⟨z, hz⟩ := hxj
    refine ⟨z, ?_⟩
    rw [show t = conjEmbed x⁻¹ j from rfl, conjEmbed_apply, hz]
    group
  have hHG : H ≤ G := by
    rw [show G = S.galoisL.dual from rfl, ← S.dual_eq_galois]
    exact R.dual_le
  have hth : t.range ≤ H := by
    have he : (H : Set (ComplexGL S.galoisL.n)) =
        connectedComponentIn {g | g ∈ G ∧ s * g = g * s} 1 := by
      unfold H G
      rw [R.dual_eq, ← S.dual_eq_galois]
      exact D.datum.dual_eq
    intro u hu
    change u ∈ (H : Set (ComplexGL S.galoisL.n))
    rw [he]
    refine (isConnected_of_isMatrixTorus ht).isPreconnected.subset_connectedComponentIn
      t.range.one_mem ?_ hu
    intro g hg
    exact ⟨hmt.2.1 hg, IsMatrixTorus.mul_comm ht hst hg⟩
  have hmt' : IsMaximalMatrixTorus H t.range :=
    ⟨ht, hth, fun U hU htU hUH => hmt.2.2 U hU htU (hUH.trans hHG)⟩
  obtain ⟨y, hy, he⟩ := matrixMaximalTorusConjugacy H R.dualModel.algebraic R.connected
    t.range k.range hmt' hk
  have hr : (conjEmbed y t).range = k.range := by
    ext u
    constructor
    · rintro ⟨z, rfl⟩
      exact (he (t z)).mp ⟨z, rfl⟩
    · intro hu
      obtain ⟨z, hz⟩ := (he (y⁻¹ * u * y)).mpr (by simpa [mul_assoc] using hu)
      refine ⟨z, ?_⟩
      rw [conjEmbed_apply, hz]
      group
  have h := conjEmbed_centralizer y t (inner_mem_iff (hHG hy)) hct
  rw [hr] at h
  rw [S.dual_eq_galois]
  exact h

end Langlands.Endoscopy.TwistedTransferFactor.ZPair
