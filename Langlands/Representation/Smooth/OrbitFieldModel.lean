import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RepresentationTheory.Irreducible

/-! # Reconstructing a ground-field representation from a projected orbit -/

noncomputable section

open scoped TensorProduct

namespace Langlands

section TensorTests

variable {k C M N I : Type*} [Field k] [Field C] [Algebra k C]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A separating family of linear maps still separates after scalar extension. -/
theorem injective_pi_baseChange (q : I → M →ₗ[k] N)
    (hq : Function.Injective (LinearMap.pi q)) :
    Function.Injective (LinearMap.pi fun i => (q i).baseChange C) := by
  classical
  let b := Module.Free.chooseBasis k C
  let eM := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
  let eN := TensorProduct.equivFinsuppOfBasisLeft (N := N) b
  have hcoord (i : I) (a : Module.Free.ChooseBasisIndex k C) (z : C ⊗[k] M) :
      q i (eM z a) = eN ((q i).baseChange C z) a := by
    induction z using TensorProduct.induction_on with
    | zero => simp [eM, eN]
    | tmul c v =>
        simp only [eM, eN, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
          LinearMap.baseChange_tmul, map_smul]
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  apply eM.injective
  rw [map_zero]
  apply Finsupp.ext
  intro a
  rw [Finsupp.zero_apply]
  apply (injective_iff_map_eq_zero _).mp hq
  funext i
  change q i (eM z a) = 0
  rw [hcoord, show (q i).baseChange C z = 0 from congrFun hz i, map_zero, Finsupp.zero_apply]

end TensorTests

section Orbit

variable {k C G V : Type*} [Field k] [Field C] [Algebra k C] [Monoid G]
  [AddCommGroup V] [Module k V] [Module C V] [IsScalarTower k C V]
  (ρ : Representation C G V) (W : Submodule k V)

private def restrictRepresentationScalars : Representation k G V where
  toFun g := (ρ g).restrictScalars k
  map_one' := LinearMap.ext fun v => congrArg (fun f : Module.End C V => f v) (map_one ρ)
  map_mul' g h := LinearMap.ext fun v => congrArg (fun f : Module.End C V => f v) (map_mul ρ g h)

/-- The ground-field span of the translates of a given ground-field subspace. -/
def orbitGroundModel : Subrepresentation (restrictRepresentationScalars (k := k) ρ) where
  toSubmodule := Submodule.span k (Set.range fun p : G × W => ρ p.1 p.2.val)
  apply_mem_toSubmodule g v hv := by
    change ρ g v ∈ Submodule.span k (Set.range fun p : G × W => ρ p.1 p.2.val)
    refine Submodule.span_induction (fun x hx => ?_) ?_ ?_ ?_ hv
    · obtain ⟨⟨h, w⟩, rfl⟩ := hx
      apply Submodule.subset_span
      exact ⟨(g * h, w), congrArg (fun f : Module.End C V => f w.val) (map_mul ρ g h)⟩
    · simpa only [map_zero] using Submodule.zero_mem
        (Submodule.span k (Set.range fun p : G × W => ρ p.1 p.2.val))
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      change (ρ g).restrictScalars k (a • x) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ a hx

private abbrev Orbit := (orbitGroundModel ρ W).toSubmodule

private theorem groundSubmodule_le_orbit : W ≤ Orbit ρ W := by
  intro w hw
  apply Submodule.subset_span
  refine ⟨(1, ⟨w, hw⟩), ?_⟩
  simp

variable (P : V →ₗ[C] V)
  (hP : ∀ (g : G) (w : W), P (ρ g w.val) ∈ W)

private def projectedOrbitTest (g : G) : Orbit ρ W →ₗ[k] W :=
  (((P.comp (ρ g)).restrictScalars k).comp (Orbit ρ W).subtype).codRestrict W (fun v => by
    change P (ρ g v.val) ∈ W
    refine Submodule.span_induction (fun x hx => ?_) ?_ ?_ ?_ v.property
    · obtain ⟨⟨a, w⟩, rfl⟩ := hx
      simpa only [map_mul, Module.End.mul_apply] using hP (g * a) w
    · simp
    · intro x y _ _ hx hy
      simp only [map_add]
      exact W.add_mem hx hy
    · intro a x _ hx
      change (P.comp (ρ g)).restrictScalars k (a • x) ∈ W
      rw [map_smul]
      exact W.smul_mem a hx)

private theorem eq_zero_of_all_projected_translates_zero [hρ : ρ.IsIrreducible]
    (hne : P ≠ 0) (v : V) (hv : ∀ g, P (ρ g v) = 0) :
    v = 0 := by
  let U : Subrepresentation ρ :=
    { toSubmodule := ⨅ g : G, LinearMap.ker (P.comp (ρ g))
      apply_mem_toSubmodule g v hv := by
        refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
        have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv (a * g))
        simpa only [LinearMap.comp_apply, map_mul, Module.End.mul_apply] using h }
  have hvU : v ∈ U.toSubmodule :=
    (Submodule.mem_iInf _).mpr fun g => LinearMap.mem_ker.mpr (hv g)
  rcases hρ.eq_bot_or_eq_top U with hu | hu
  · rw [hu] at hvU
    exact (Submodule.mem_bot (R := C)).mp hvU
  · exfalso
    apply hne
    ext w
    have hw : w ∈ U.toSubmodule := by
      rw [hu]
      exact (Submodule.mem_top : w ∈ (⊤ : Submodule C V))
    have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw (1 : G))
    simpa only [LinearMap.comp_apply, map_one, Module.End.one_apply, LinearMap.zero_apply] using h

private theorem projectedOrbitTests_injective [ρ.IsIrreducible] (hne : P ≠ 0) :
    Function.Injective (LinearMap.pi (projectedOrbitTest ρ W P hP)) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => Subtype.ext ?_
  exact eq_zero_of_all_projected_translates_zero ρ P hne v.val
    (fun g => congrArg Subtype.val (congrFun hv g))

private abbrev orbitRepresentation := (orbitGroundModel ρ W).toRepresentation
private abbrev orbitComplexRepresentation : Representation C G (C ⊗[k] Orbit ρ W) :=
  (Module.End.baseChangeHom k C (Orbit ρ W)).toMonoidHom.comp (orbitRepresentation ρ W)

private def orbitModelIntertwining : (orbitComplexRepresentation ρ W).IntertwiningMap ρ :=
  ((Orbit ρ W).subtype.liftBaseChange C).intertwiningMap_of_isIntertwiningMap
    (orbitComplexRepresentation ρ W) ρ (fun g z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c v =>
        change (Orbit ρ W).subtype.liftBaseChange C (c ⊗ₜ[k] (orbitRepresentation ρ W g v)) =
          ρ g ((Orbit ρ W).subtype.liftBaseChange C (c ⊗ₜ[k] v))
        rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, map_smul]
        rfl
    | add z w hz hw => simp only [map_add, hz, hw])

/-- When a nonzero projection has its matrix coefficients on the seed subspace
over the ground field, the orbit span base changes to the given irreducible
representation, provided the seed subspace embeds after base change. -/
def orbitGroundModel_equiv [ρ.IsIrreducible] (hW : W ≠ ⊥) (hne : P ≠ 0)
    (hseed : Function.Injective (W.subtype.liftBaseChange C)) :
    (orbitComplexRepresentation ρ W).Equiv ρ := by
  let j := orbitModelIntertwining ρ W
  let q := projectedOrbitTest ρ W P hP
  let Q : (C ⊗[k] Orbit ρ W) →ₗ[C] (G → C ⊗[k] W) :=
    LinearMap.pi fun g => (q g).baseChange C
  have hQ : Function.Injective Q :=
    injective_pi_baseChange (C := C) q (projectedOrbitTests_injective ρ W P hP hne)
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j.toLinearMap).mpr fun z hz => ?_
    apply (injective_iff_map_eq_zero Q).mp hQ
    funext g
    apply (injective_iff_map_eq_zero (W.subtype.liftBaseChange C)).mp hseed
    have he (z : C ⊗[k] Orbit ρ W) :
        W.subtype.liftBaseChange C ((q g).baseChange C z) = P (ρ g (j z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c v =>
          rw [LinearMap.baseChange_tmul]
          change W.subtype.liftBaseChange C (c ⊗ₜ[k] (q g v)) =
            P (ρ g ((Orbit ρ W).subtype.liftBaseChange C (c ⊗ₜ[k] v)))
          simp only [LinearMap.liftBaseChange_tmul, map_smul]
          rfl
      | add z w hz hw => simp only [map_add, hz, hw]
    change W.subtype.liftBaseChange C ((q g).baseChange C z) = 0
    rw [he, show j z = 0 from hz, map_zero, map_zero]
  have hj : j ≠ 0 := by
    obtain ⟨v, hv, hvne⟩ := (Submodule.ne_bot_iff W).mp hW
    intro he
    have h := congrArg (fun f : (orbitComplexRepresentation ρ W).IntertwiningMap ρ =>
      f (1 ⊗ₜ[k] (⟨v, groundSubmodule_le_orbit ρ W hv⟩ : Orbit ρ W))) he
    apply hvne
    change (Orbit ρ W).subtype.liftBaseChange C (1 ⊗ₜ[k] _) = 0 at h
    simpa only [LinearMap.liftBaseChange_one_tmul, Submodule.subtype_apply] using h
  have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj
  exact j.ofBijective ⟨hinj, hsurj⟩

end Orbit

end Langlands
