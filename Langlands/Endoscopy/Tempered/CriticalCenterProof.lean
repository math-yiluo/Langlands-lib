import Langlands.Endoscopy.Tempered.CriticalCenterStatement
import Langlands.Endoscopy.Tempered.StandardRowProof
import Langlands.Stabilization.StandardModel.PlaneBlocksProof
import Langlands.Stabilization.StandardModel.RankOneCoverProof
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Reflection and the centre of the multiplicity group -/

noncomputable section
set_option autoImplicit false
open scoped Classical commutatorElement
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Coefficient

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n U₁ V₁
namespace CriticalCenter

private theorem finiteOfKernel {H K A : Type*} [Group H] [Group K] [Finite K] [Finite A]
    (d : H →* K) (p : A → H)
    (lift : ∀ z ∈ Subgroup.center H, d z = 1 → ∃ a, p a = z) :
    Finite (Subgroup.center H) := by
  let e := d.comp (Subgroup.center H).subtype
  refine e.finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
  have pre (z : e.ker) : ∃ a, p a = z.val.val := lift _ z.val.property z.property
  choose q hq using pre
  exact Finite.of_injective q fun z z' he =>
    Subtype.ext (Subtype.ext ((hq z).symm.trans ((congrArg p he).trans (hq z'))))

variable {W₀ : Type U₁} [Group W₀] {L : MatrixLGroup W₀} {R₀ : Type V₁} [Group R₀]
  {ψ : ParameterImage L R₀} {ι : Type I} [Fintype ι] {D : Signs ι}

private theorem planes (d : Determinants D ψ) (A : Rotations d)
    (a : D.raw) (flips : ∀ i, D.mult i = 2 → a.val i = 1) :
    Finite (Subgroup.center ψ.centralizer) := by
  let p : ({i // D.mult i = 2} → rootsOfUnity 2 ℂ) → ψ.centralizer :=
    fun t => A.rot (fun i => (t i).val)
  apply finiteOfKernel d.det p
  intro z hz hd
  obtain ⟨t, rfl⟩ := show z ∈ A.rot.range by rw [A.image]; exact hd
  obtain ⟨g, hg⟩ := d.onto (Multiplicative.ofAdd a)
  have he := A.injective (mul_right_cancel
    ((Subgroup.mem_center_iff.mp hz g).symm.trans (A.action g t)))
  have sq (i : {i // D.mult i = 2}) : t i ∈ rootsOfUnity 2 ℂ := by
    have hi : t i = (t i)⁻¹ := by
      simpa [hg, flips i.val i.property] using congrFun he i
    rw [mem_rootsOfUnity, pow_two]
    exact (congrArg (t i * ·) hi).trans (mul_inv_cancel _)
  exact ⟨fun i => ⟨t i, sq i⟩, rfl⟩

/-- Perfection forces elements central modulo a central kernel to be central. -/
private theorem centralLift {H : Type*} [Group H] (q : SL₂ →* H)
    (ker : q.ker ≤ Subgroup.center SL₂) (x : SL₂) (hx : q x ∈ Subgroup.center H) :
    x ∈ Subgroup.center SL₂ := by
  have comm (y : SL₂) : ⁅x, y⁆ ∈ Subgroup.center SL₂ := by
    apply ker
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hx (q y)).symm
  let δ : SL₂ →* Subgroup.center SL₂ :=
    { toFun := fun y => ⟨⁅x, y⁆, comm y⟩
      map_one' := Subtype.ext (commutatorElement_one_right x)
      map_mul' := by
        intro y z
        apply Subtype.ext
        change ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆
        rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆ y,
          Subgroup.mem_center_iff.mp (comm z) y, ← mul_assoc, mul_inv_cancel_right] }
  have hδ := Abelianization.commutator_subset_ker δ
  rw [Matrix.SL2.commutator_eq_top (by norm_num : (2 : ℂ) ≠ 0) (by norm_num)] at hδ
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hu : δ y = 1 := hδ (Subgroup.mem_top y)
  exact (commutatorElement_eq_one_iff_mul_comm.mp
    (show ⁅x, y⁆ = 1 from congrArg Subtype.val hu)).symm

private theorem exceptional (d : Determinants D ψ) (A : RankOneCover ψ.centralizer) :
    Finite (Subgroup.center ψ.centralizer) := by
  let e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := ℂ) (0 : Fin 2)
  have : Finite (Subgroup.center SL₂) := Finite.of_injective e e.injective
  apply finiteOfKernel d.det (fun x : Subgroup.center SL₂ => A.map x.val)
  intro z hz hd
  obtain ⟨x, rfl⟩ := show z ∈ A.map.range by rw [A.image, ← d.kernel]; exact hd
  exact ⟨⟨x, centralLift A.map A.central x hz⟩, rfl⟩

end CriticalCenter

theorem criticalCenter :
    CriticalCenterStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁} := by
  intro P E pres W₀ _ L R₀ _ ψ C
  refine ⟨?_, fun h₀ A => rankOneCover (C.cover h₀) A⟩
  by_cases hr : E.regime = .regular
  · obtain ⟨_, _, _, _, t, _, mem, _⟩ :=
      standardRow P pres E.L E.row E.A E.regime E.pattern E.plus E.reflects
    rw [hr] at mem
    obtain ⟨a, _, flips⟩ := mem
    obtain ⟨_, d, rot, _⟩ := planeBlocks ψ (C.regular hr)
    exact CriticalCenter.planes d rot a flips
  · exact CriticalCenter.exceptional (C.exceptional hr) (C.cover hr)

end Langlands.Endoscopy.Tempered
