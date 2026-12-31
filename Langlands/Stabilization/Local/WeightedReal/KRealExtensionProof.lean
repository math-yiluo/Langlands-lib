import Langlands.Stabilization.Local.WeightedReal.KRealExtension
import Langlands.Stabilization.Local.WeightedReal.KRealGermsProof
import Langlands.Stabilization.Local.WeightedReal.KRealRegularProof
import Langlands.Stabilization.Local.WeightedReal.KRealAssemblyProof

/-! # Regular determination and classwise extension on a real K-space -/

noncomputable section

open Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

variable {ι : Type} {K : MW.KSpace} (C : KOrbital.Data K) (O : ι → Set K.points)
  {v w : (Σ i, Regular (K.θ i)) → ℂ}
  {F G : Module.Dual ℂ (kGeomFamily C O ⊗[ℂ] DualMes C)}

private theorem agree_of_germs (hF : kRepresents C O v F) (hG : kRepresents C O w G)
    (h : ∀ j, v - w ∈ kRegularNull C (O j)) : F = G := by
  apply TensorProduct.ext'
  rintro ⟨x, hx⟩ m
  refine Submodule.iSup_induction' (fun j => geomOver C (O j))
    (motive := fun y hy =>
      F ((⟨y, hy⟩ : kGeomFamily C O) ⊗ₜ[ℂ] m) = G ((⟨y, hy⟩ : kGeomFamily C O) ⊗ₜ[ℂ] m))
    ?_ ?_ ?_ hx
  · intro j y hy
    obtain ⟨f, hf, h₁⟩ := hF j
    obtain ⟨g, hg, h₂⟩ := hG j
    let D := kRegularNull C (O j)
    have hfg : kRegularValues C f - kRegularValues C g ∈ D := by
      convert D.add_mem (D.sub_mem (h j) hf) hg using 1
      abel
    let d := (⟨y, hy⟩ : geomOver C (O j)) ⊗ₜ[ℂ] m
    exact (h₁ d).trans (((kRealGerms K C (O j)).1 f g hfg d).trans (h₂ d).symm)
  · change F ((0 : kGeomFamily C O) ⊗ₜ[ℂ] m) = G ((0 : kGeomFamily C O) ⊗ₜ[ℂ] m)
    simp
  · intro a b ha hb h₁ h₂
    let u : kGeomFamily C O := ⟨a, ha⟩
    let z : kGeomFamily C O := ⟨b, hb⟩
    change F ((u + z) ⊗ₜ[ℂ] m) = G ((u + z) ⊗ₜ[ℂ] m)
    rw [TensorProduct.add_tmul, map_add, map_add]
    exact congrArg₂ (· + ·) h₁ h₂

private theorem read_regular (S : Set K.points) (p : Σ i, Regular (K.θ i))
    (hs : S = geometricSemisimpleClass K ⟨p.1, p.2.val⟩)
    (hp : (⟨p.1, p.2.val⟩ : K.points) ∈ locus S)
    (δ : geomOver C S) (he : δ.val.toLinearMap = (invariant C).tests.eval p)
    (f : KOrbital.I C ⊗[ℂ] Mes C) (hf : v - kRegularValues C f ∈ kRegularNull C S) :
    kLocalPairing C S (δ ⊗ₜ[ℂ] (coord C).toLinearMap) f = v p := by
  subst S
  obtain ⟨q, -, -, -, hq, hv⟩ := hf p.1
  have hz : v p - kRegularValues C f p = 0 :=
    hv p.2 (by rw [hq _ hp]; exact zero_lt_one)
  rw [(kRealRegular K C).1 p.1 p.2 |>.2.2 δ he (coord C).toLinearMap f, sub_eq_zero.mp hz]
  simp [vector]

private theorem regular_determination {R : Set (Σ i, Regular (K.θ i))}
    (hR : kRegularCover C O R) (hF : kRepresents C O v F) (hG : kRepresents C O w G)
    (h : ∀ d : kGeomFamily C O, d.val ∈ kRegularSpan C R →
      ∀ m : DualMes C, F (d ⊗ₜ[ℂ] m) = G (d ⊗ₜ[ℂ] m)) : F = G := by
  apply agree_of_germs C O hF hG
  intro j
  apply hR.2 j
  intro p hp
  obtain ⟨i, hi, hl⟩ := hR.1 p hp
  obtain ⟨δ, he, -⟩ := ((kRealRegular K C).1 p.1 p.2).1
  have hδ : δ ∈ geomOver C (O i) := by
    rw [hi]
    exact (((kRealRegular K C).1 p.1 p.2).2.1 δ he).2
  let d : geomOver C (O i) := ⟨δ, hδ⟩
  let y := d ⊗ₜ[ℂ] (coord C).toLinearMap
  have hs : δ ∈ kRegularSpan C R := Submodule.subset_span ⟨p, hp, he⟩
  have hy : F (kGeomInclude C O i y) = G (kGeomInclude C O i y) :=
    h ⟨δ, Submodule.mem_iSup_of_mem i hδ⟩ hs (coord C).toLinearMap
  obtain ⟨f, hf, h₁⟩ := hF i
  obtain ⟨g, hg, h₂⟩ := hG i
  rw [h₁, h₂] at hy
  exact sub_eq_zero.mpr ((read_regular C _ p hi hl d he f hf).symm.trans
    (hy.trans (read_regular C _ p hi hl d he g hg)))

private theorem represented_add (hF : kRepresents C O v F) (hG : kRepresents C O w G) :
    kRepresents C O (v + w) (F + G) := by
  intro i
  obtain ⟨f, hf, h₁⟩ := hF i
  obtain ⟨g, hg, h₂⟩ := hG i
  refine ⟨f + g, ?_, ?_⟩
  · rw [map_add, add_sub_add_comm]
    exact (kRegularNull C (O i)).add_mem hf hg
  · intro d
    rw [LinearMap.add_apply, h₁, h₂, map_add]

private theorem represented_smul (a : ℂ) (hF : kRepresents C O v F) :
    kRepresents C O (a • v) (a • F) := by
  intro i
  obtain ⟨f, hf, h₁⟩ := hF i
  refine ⟨a • f, ?_, ?_⟩
  · rw [map_smul, ← smul_sub]
    exact (kRegularNull C (O i)).smul_mem a hf
  · intro d
    rw [LinearMap.smul_apply, h₁, map_smul]

private theorem represented_exists (h : kClosedFibres C O) (u : kLocalValues C O) :
    ∃ A, kRepresents C O u.val A := by
  have ht : ∀ j, ∃ f, u.val - kRegularValues C f ∈ kRegularNull C (O j) := by
    intro j
    have hu := (Submodule.mem_iInf (fun i =>
      LinearMap.range (kRegularValues C) ⊔ kRegularNull C (O i))).mp u.property j
    obtain ⟨_, ⟨f, rfl⟩, g, hg, he⟩ := Submodule.mem_sup.mp hu
    exact ⟨f, by rw [← he, add_sub_cancel_left]; exact hg⟩
  choose f hf using ht
  obtain ⟨A, hA⟩ := (kRealAssembly ι K C O h).2.2.surjective
    (fun j => (kLocalPairing C (O j)).flip (f j))
  exact ⟨A, fun j => ⟨f j, hf j, fun d => LinearMap.congr_fun (congrFun hA j) d⟩⟩

private theorem represented_unique (hF : kRepresents C O v F) (hG : kRepresents C O v G) :
    F = G :=
  agree_of_germs C O hF hG fun j => by rw [sub_self]; exact (kRegularNull C (O j)).zero_mem

/-- Regular determination and the linear extension of locally represented values. -/
theorem kRealExtension : KRealExtensionStatement := by
  intro ι K C O
  constructor
  · intro R hR
    refine ⟨((kRealRegular K C).2 R).trans ?_, fun _ _ _ _ =>
      regular_determination C O hR⟩
    refine iSup_le fun p => iSup_le fun hp => ?_
    obtain ⟨i, hi, -⟩ := hR.1 p hp
    change geomOver C (geometricSemisimpleClass K ⟨p.1, p.2.val⟩) ≤ kGeomFamily C O
    rw [← hi]
    exact le_iSup (fun j => geomOver C (O j)) i
  · intro h
    choose A hA using represented_exists C O h
    let E : kLocalValues C O →ₗ[ℂ] Module.Dual ℂ (kGeomFamily C O ⊗[ℂ] DualMes C) :=
      { toFun := A
        map_add' := fun v w =>
          represented_unique C O (hA (v + w)) (represented_add C O (hA v) (hA w))
        map_smul' := fun a v =>
          represented_unique C O (hA (a • v)) (represented_smul C O a (hA v)) }
    refine ⟨E, hA, fun T hT => LinearMap.ext fun v => ?_⟩
    exact represented_unique C O (hT v) (hA v)

end Langlands.Stabilization.Local.WeightedReal
