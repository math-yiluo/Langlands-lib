import Langlands.Stabilization.Local.TwistedTerms
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Power maps on the two quotients of the dual torus -/

namespace Langlands.Stabilization.Local.EllipticFiniteness

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted DualTwist TwistedTerms Multiplicative

variable (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)

theorem first_root (n : ℕ) (hn : 0 < n) (a : First D θ) :
    ∃ t : First D θ, t ^ n = a := by
  obtain ⟨χ, rfl⟩ := QuotientGroup.mk'_surjective (neutral D θ) a
  let E := (powMonoidHom n : ℂˣ →* ℂˣ).toAdditive.toIntLinearMap
  have he : Function.Surjective E := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : ℂ) hn
    have h : y ≠ 0 := fun hz => x.toMul.ne_zero (by rw [← hy, hz, zero_pow hn.ne'])
    exact ⟨Additive.ofMul (Units.mk0 y h), congrArg Additive.ofMul (Units.ext hy)⟩
  obtain ⟨f, hf⟩ := Module.projective_lifting_property E χ.toAdditiveRight.toIntLinearMap he
  refine ⟨project D θ f.toAddMonoidHom.toMultiplicativeLeft, ?_⟩
  rw [← map_pow]
  apply congrArg (project D θ)
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.pow_apply]
  exact congrArg Additive.toMul (LinearMap.congr_fun hf x.toAdd)

private theorem finite_torsion (N : Subgroup (DualTorus D)) [N.Normal]
    (L : AddSubgroup D.Y) (hN : N = latticeAnnihilator L)
    (n : ℕ) (hn : 0 < n) : Finite {t : DualTorus D ⧸ N // t ^ n = 1} := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hf : Module.Finite ℤ L :=
    Module.Finite.of_injective L.subtype.toIntLinearMap Subtype.val_injective
  obtain ⟨s, hs⟩ := Module.finite_def.mp hf
  let X := {t : DualTorus D ⧸ N // t ^ n = 1}
  choose r hr using fun t : X => QuotientGroup.mk'_surjective N t.val
  have he (t : X) : r t ^ n ∈ latticeAnnihilator L := by
    rw [← hN]
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (r t ^ n) = 1
    exact (map_pow (QuotientGroup.mk' N) (r t) n).trans
      ((congrArg (fun z : DualTorus D ⧸ N => z ^ n) (hr t)).trans t.property)
  let e (t : X) (i : s) : rootsOfUnity n ℂ :=
    ⟨r t (ofAdd i.val.val), (mem_rootsOfUnity _ _).mpr (by
      rw [← MonoidHom.pow_apply]
      exact he t _ i.val.property)⟩
  apply Finite.of_injective e
  intro t u htu
  let χ := r t / r u
  let f := χ.toAdditiveRight.toIntLinearMap.comp L.subtype.toIntLinearMap
  have hk : ⊤ ≤ LinearMap.ker f := by
    rw [← hs, Submodule.span_le]
    intro i hi
    apply LinearMap.mem_ker.mpr
    apply Additive.toMul.injective
    change r t (ofAdd i.val) / r u (ofAdd i.val) = 1
    exact div_eq_one.mpr (congrArg Subtype.val (congrFun htu ⟨i, hi⟩))
  have hχ : χ ∈ N := by
    rw [hN]
    intro y hy
    exact congrArg Additive.toMul (LinearMap.mem_ker.mp
      (hk (show (⟨y.toAdd, hy⟩ : L) ∈ (⊤ : Submodule ℤ L) from Submodule.mem_top)))
  apply Subtype.ext
  rw [← hr, ← hr]
  apply div_eq_one.mp
  rw [← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr hχ

theorem first_torsion (n : ℕ) (hn : 0 < n) :
    Finite {a : First D θ // a ^ n = 1} := by
  let L := (Submodule.span ℤ (Set.range fun y : D.Y => y - θ.val.coweightEquiv.symm y)).toAddSubgroup
  have he : (difference D θ).ker = latticeAnnihilator L := by
    apply Subgroup.ext
    intro t
    change t / dualAction D θ.val t = 1 ↔ _
    refine ((div_eq_one (a := t) (b := dualAction D θ.val t)).trans eq_comm).trans ?_
    rw [dualAction_eq_self_iff, mem_latticeAnnihilator_span]
    simp
  refine finite_torsion D (neutral D θ) (latticeSaturation L) ?_ n hn
  unfold neutral
  rw [he, (dualNeutralAnnihilator D L).1]

theorem second_torsion (n : ℕ) (hn : 0 < n) :
    Finite {b : Second D // b ^ n = 1} :=
  finite_torsion D (dualCentre D) _ (dualCentre_eq_latticeAnnihilator D) n hn

end Langlands.Stabilization.Local.EllipticFiniteness
