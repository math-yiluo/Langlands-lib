import Langlands.GroupScheme.KottwitzInvolutionNorm
import Langlands.Algebra.LocalDivisionTraceComparison

/-! # Trace-zero pairs in a trace decomposition -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert
open CentralSimple

section Kernel
variable {K X Y L : Type u} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup L] [Module K L]
  {f : X →ₗ[K] K} {g : Y →ₗ[K] K}

private def onKer (i : X ≃ₗ[K] Y) (hi : ∀ x, f x = g (i x)) :
    LinearMap.ker f ≃ₗ[K] LinearMap.ker g where
  toFun x := ⟨i x, (hi x).symm.trans x.property⟩
  invFun y := ⟨i.symm y, by
    change f (i.symm y) = 0
    rw [hi, i.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (i.symm_apply_apply _)
  right_inv y := Subtype.ext (i.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add i x.val y.val)
  map_smul' r x := Subtype.ext (map_smul i r x.val)

private def onKerProd (i : (X × L) ≃ₗ[K] (Y × L)) (hi : ∀ x, f x.1 = g (i x).1) :
    (LinearMap.ker f × L) ≃ₗ[K] (LinearMap.ker g × L) where
  toFun z := (⟨(i (z.1, z.2)).1, (hi (z.1, z.2)).symm.trans z.1.property⟩, (i (z.1, z.2)).2)
  invFun z := (⟨(i.symm (z.1, z.2)).1, by
    change f (i.symm (z.1, z.2)).1 = 0
    rw [hi, i.apply_symm_apply]
    exact z.1.property⟩, (i.symm (z.1, z.2)).2)
  left_inv z := by
    have h := i.symm_apply_apply (z.1.val, z.2)
    have hs := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) hs
  right_inv z := by
    have h := i.apply_symm_apply (z.1.val, z.2)
    have hs := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) hs
  map_add' z w := by
    have h := map_add i (z.1.val, z.2) (w.1.val, w.2)
    have hs := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) hs
  map_smul' r z := by
    have h := map_smul i r (z.1.val, z.2)
    have hs := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) hs

end Kernel

/-- One division block contributes the reduced degree minus one modulo two. -/
theorem traceZeroStabilization (K D V : Type u) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] [Algebra.IsCentral K D] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hd : Module.finrank K V = reducedDegree K D) :
    ∃ k : ℕ, (∃ z : ℤ, ((reducedDegree K D - 1 : ℕ) : ℤ) = k + 2 * z) ∧
      LinearStabilization k
        (fun x : LinearMap.ker (LinearMap.trace K V) => LinearMap.trace K V (x.val ^ 2))
        (fun x : LinearMap.ker (reducedTraceLinear K D) => reducedTraceLinear K D (x.val ^ 2)) := by
  obtain ⟨L, _, _, _, _, hl, ho, he⟩ := CentralDivision.localDivisionTraceComparison K D
  have aux :
    ∃ k : ℕ, (∃ z : ℤ, ((reducedDegree K D - 1 : ℕ) : ℤ) = k + 2 * z) ∧
      LinearStabilization k
        (fun x : LinearMap.ker (LinearMap.trace K L) => LinearMap.trace K L (x.val ^ 2))
        (fun x : LinearMap.ker (reducedTraceLinear K D) => reducedTraceLinear K D (x.val ^ 2)) := by
    have hd := reducedDegree_pos K D
    by_cases h : Even (reducedDegree K D)
    · obtain ⟨τ, c, hn, ht, hc, e, hq⟩ := he h
      obtain ⟨m, hm⟩ := h
      refine ⟨1, ⟨(m : ℤ) - 1, by omega⟩, ?_⟩
      let a := onKerProd (f := reducedTraceLinear K D) (g := LinearMap.trace K L)
        e (fun p => (hq p).1)
      apply LinearStabilization.of_involution τ c hn ht hc a.symm
      intro y
      obtain ⟨x, rfl⟩ := a.surjective y
      rw [a.symm_apply_apply]
      exact (hq (x.1.val, x.2)).2.symm
    · obtain ⟨e, hq⟩ := ho h
      rw [Nat.even_iff] at h
      refine ⟨0, ⟨↑(reducedDegree K D / 2), by omega⟩, ?_⟩
      let a := onKer (f := reducedTraceLinear K D) (g := LinearMap.trace K L)
        e (fun p => (hq p).1)
      apply LinearStabilization.isometry a.symm
      intro y
      obtain ⟨x, rfl⟩ := a.surjective y
      rw [a.symm_apply_apply]
      exact (hq x.val).2.symm
  obtain ⟨k, hk, h⟩ := aux
  let a : V ≃ₗ[K] L := LinearEquiv.ofFinrankEq _ _ (hd.trans hl.symm)
  let b := a.conjAlgEquiv K
  have hb (x : Module.End K V) : LinearMap.trace K V x = LinearMap.trace K L (b x) :=
    (LinearMap.trace_conj' x a).symm
  let i := onKer b.toLinearEquiv hb
  refine ⟨k, hk, ?_⟩
  have hq : (fun x : LinearMap.ker (LinearMap.trace K V) => LinearMap.trace K V (x.val ^ 2)) =
      (fun x : LinearMap.ker (LinearMap.trace K L) => LinearMap.trace K L (x.val ^ 2)) ∘ i := by
    funext x
    change LinearMap.trace K V (x.val ^ 2) = LinearMap.trace K L (b x.val ^ 2)
    rw [hb, map_pow]
  rw [hq]
  exact h.reparam i (.refl K _)

end Langlands.GroupScheme.KottwitzHilbert
