import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaStatement
import Langlands.Group.GL.DivisionMatrixParabolicIwasawa
import Langlands.Shimura.Unitary.LocalDivisionLevels
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Compact factorization for semisimple local algebras

This module proves `IdempotentParabolicIwasawaStatement` (`idempotentParabolicIwasawa`). By the
Wedderburn–Artin theorem a finite-dimensional semisimple algebra `A` over a nonarchimedean local
field `F` is a finite product of matrix algebras `M_{d_i}(D_i)` over finite-dimensional division
algebras; the algebra isomorphism is a homeomorphism for the module topologies. In each matrix
factor `divisionMatrixParabolicIwasawa`, applied to the compact open integer ring of `D_i`, gives
a compact open subgroup completing the parabolic of the image of the idempotent. The product of
these subgroups, pulled back to `Aˣ`, is the required compact open subgroup.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis

open UnitConjugation.IdempotentCentralizer Set

universe u v

/-- The idempotent parabolic and a compact open subgroup multiply onto the unit group. -/
theorem idempotentParabolicIwasawa : IdempotentParabolicIwasawaStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ e he
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  obtain ⟨n, D, d, hRing, hAlg, hFinite, _, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F A
  let _ (i : Fin n) : TopologicalSpace (D i) := moduleTopology F (D i)
  let _ (i : Fin n) : IsModuleTopology F (D i) := ⟨rfl⟩
  have (i : Fin n) : IsTopologicalRing (D i) := IsModuleTopology.isTopologicalRing F (D i)
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let B (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  have (i : Fin n) : IsModuleTopology F (B i) :=
    inferInstanceAs (IsModuleTopology F (Fin (d i) → Fin (d i) → D i))
  let φTop : A ≃ₜ* (∀ i, B i) :=
    { φ.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap }
  let E := (Units.mapContinuousMulEquiv φTop).trans ContinuousMulEquiv.piUnits
  have hE (g : Aˣ) (i : Fin n) : (E g i).val = φ g.val i := rfl
  have hfactor (i : Fin n) : ∃ K : OpenSubgroup (B i)ˣ, IsCompact (K : Set (B i)ˣ) ∧
      ∀ g : (B i)ˣ, ∃ p : (B i)ˣ, (1 - φ e i) * p.val * φ e i = 0 ∧
        ∃ k ∈ K, g = p * k := by
    have : T2Space (D i) := Shimura.LocalDivision.t2Space_of_isModuleTopology F (D i)
    have hei : IsIdempotentElem (φ e i) := by
      change φ e i * φ e i = φ e i
      have h := congrFun (congrArg (fun a => φ a) he.eq) i
      simpa only [map_mul, Pi.mul_apply] using h
    exact GeneralLinearGroup.divisionMatrixParabolicIwasawa
      (Shimura.LocalDivision.integerRing F (D i)) (CentralDivision.regularAbsoluteValue F (D i))
      (Shimura.LocalDivision.isCompact_integerRing F (D i))
      (Shimura.LocalDivision.isOpen_integerRing F (D i))
      (Shimura.LocalDivision.mem_integerRing F (D i)) (d i) (φ e i) hei
  choose K hK hfac using hfactor
  let L : OpenSubgroup (∀ i, (B i)ˣ) :=
    ⟨Subgroup.pi univ (fun i => (K i).toSubgroup),
      isOpen_set_pi finite_univ (fun i _ => (K i).isOpen)⟩
  have hL : IsCompact (L : Set (∀ i, (B i)ˣ)) := isCompact_univ_pi hK
  let C := L.comap E.toMonoidHom E.continuous
  refine ⟨C, E.toHomeomorph.isCompact_preimage.mpr hL, ?_⟩
  intro g
  choose p hp k hk hg using fun i => hfac i (E g i)
  have hp' : E.symm p ∈ parabolicUnits F he := by
    apply (mem_parabolicUnits_iff_of_finite F he _).mpr
    apply φ.injective
    simp only [map_mul, map_sub, map_one, map_zero]
    funext i
    change (1 - φ e i) * φ (E.symm p).val i * φ e i = 0
    rw [← hE, E.apply_symm_apply]
    exact hp i
  have hk' : E.symm k ∈ C := by
    change E (E.symm k) ∈ L
    rw [E.apply_symm_apply]
    exact fun i _ => hk i
  refine ⟨E.symm p, hp', E.symm k, hk', E.injective ?_⟩
  rw [map_mul, E.apply_symm_apply, E.apply_symm_apply]
  exact funext hg

end Langlands.HarmonicAnalysis
