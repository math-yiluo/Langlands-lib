import Langlands.Endoscopy.CoTempered.ComponentOrbitInduction
import Langlands.Endoscopy.CoTempered.ComponentSplit

/-! # Split comparison for an orbit with a fixed left coset -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe g i r u

section Auxiliary
variable {A L : Type g} [Group A] [TopologicalSpace A] [NonarchimedeanGroup A]
    [T2Space A] [LocallyCompactSpace A] [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L]
    {V : Type r} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 600000 in
private theorem comparisonAtOne (d : SplitOrbit A L) (ρ : Representation ℂ d.H V)
    (a : d.Symmetry) (T : ρ.IntertwiningMap (automorphismInducing d.H a.α a.hH ρ))
    (hρ : IsSmooth ρ) (hU : IsLimitOfCompactSubgroups d.r.ker)
    (ha : Function.Involutive a.α) :
    ∃ E : Representation.Equiv (((compactInduced d.H ρ).toCoinvariants d.r.ker).comp d.s)
        (compactInduced d.J (d.coefficient ρ)),
    ∀ f f' : CompactFunctions d.H ρ,
      (∀ x, eval d.H ρ f'.val x = T (eval d.H ρ f.val (a.α x))) →
      eval d.J _ (E (Representation.Coinvariants.mk _ f')).val 1 =
        d.value ρ a T (eval d.J _ (E (Representation.Coinvariants.mk _ f)).val 1) := by
  obtain ⟨E, hE⟩ := d.comparison ρ a T hρ hU (show 2 ≠ 0 by decide) (fun x => ha x)
  refine ⟨E, fun f f' hf => ?_⟩
  have ht : ∀ x, eval d.H ρ f'.val (a.α x) = T (eval d.H ρ f.val x) := by
    intro x
    rw [hf, ha x]
  have h := hE f f' ht 1
  rw [map_one] at h
  exact h
end Auxiliary

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι) (s : Finset ι) (Q : Subgroup H) (w : H)

/-- A stable face with a representative whose inverse left coset is fixed,
and whose stabilizer projects into the corresponding Levi stabilizer. -/
structure StableCell where
  hs : s.map C.action.a.toEmbedding = s
  hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q
  hcQ : IsClosed (Q : Set H)
  hcP : IsClosed (C.P s : Set H)
  hc : Continuous (C.dec s).projection
  proj : ∀ x : orbitStabilizer Q (C.P s) w,
    (C.dec s).projection x.val ∈ orbitStabilizer Q (C.M s) w
  y : Q
  hy : C.action.θ w⁻¹ = y.val * w⁻¹

namespace StableCell
variable {C s Q w} (c : StableCell C s Q w)
local notation "π" => IsSemidirectDecomposition.projection (C.dec s)
local notation "ι₀" => Subgroup.inclusion (IsSemidirectDecomposition.levi_le (C.dec s))
local notation "J₀" => orbitStabilizer Q (C.M s) w
local notation "S" => orbitStabilizer Q (C.P s) w

/-- The intermediate subgroup is the preimage of the Levi stabilizer. -/
def diagram : SplitOrbit (C.P s) (C.M s) where
  r := π
  s := ι₀
  rs := (C.dec s).projection_levi
  hr := c.hc
  hs := continuous_subtype_val.subtype_mk _
  P := (J₀).comap π
  H := S
  hker := fun _ hx => by
    change π _ ∈ J₀
    rw [show π _ = 1 from hx]
    exact (J₀).one_mem
  hHP := fun x hx => c.proj ⟨x, hx⟩
  hP := (isClosed_orbitStabilizer Q (C.M s) w c.hcQ).preimage c.hc
  hH := isClosed_orbitStabilizer Q (C.P s) w c.hcQ
  hsH := fun l => by
    have h : π (ι₀ l.val) ∈ J₀ := l.property
    rw [show π (ι₀ l.val) = l.val from (C.dec s).projection_levi _] at h
    exact h

theorem mem_J (l : C.M s) : l ∈ c.diagram.J ↔ l ∈ J₀ := by
  change π (ι₀ l) ∈ J₀ ↔ _
  rw [show π (ι₀ l) = l from (C.dec s).projection_levi _]

abbrev onP := GroupTransport.subgroupEquiv C.action.θ (C.action.parabolic_of_eq c.hs)
abbrev onM := GroupTransport.subgroupEquiv C.action.θ (C.action.levi_of_eq c.hs)

theorem projection_transport (x : C.P s) : π (c.onP x) = c.onM (π x) :=
  (GroupTransport.projection_transport (C.dec s) (C.dec s) C.action.θ
    (C.action.parabolic_of_eq c.hs) (C.action.levi_of_eq c.hs)
    (C.action.radical_of_eq c.hs) x).symm

theorem conjugate (x : H) :
    C.action.θ (w⁻¹ * x * w) = c.y.val * (w⁻¹ * C.action.θ x * w) * c.y.val⁻¹ := by
  have hw : C.action.θ w = w * c.y.val⁻¹ := by
    simpa only [map_inv, inv_inv, mul_inv_rev] using congrArg Inv.inv c.hy
  rw [map_mul, map_mul, c.hy, hw]
  simp only [mul_assoc]

include c in
private theorem stable (x : H) : w⁻¹ * C.action.θ x * w ∈ Q ↔ w⁻¹ * x * w ∈ Q := by
  rw [← c.hQ (w⁻¹ * x * w), c.conjugate]
  simp only [Q.mul_mem_cancel_right (Q.inv_mem c.y.property), Q.mul_mem_cancel_left c.y.property]

def symmetry : c.diagram.Symmetry where
  α := c.onP
  β := c.onM
  hP x := by
    change π (c.onP x) ∈ J₀ ↔ π x ∈ J₀
    rw [c.projection_transport]
    simpa only [orbitStabilizer, Subgroup.mem_comap, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Subgroup.coe_subtype,
      onM, GroupTransport.subgroupEquiv_apply] using c.stable (π x).val
  hH x := by
    change c.onP x ∈ S ↔ x ∈ S
    simpa only [orbitStabilizer, Subgroup.mem_comap, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Subgroup.coe_subtype,
      onP, GroupTransport.subgroupEquiv_apply] using c.stable x.val
  hr := c.projection_transport
  hs _ := rfl

theorem onP_sq (x : C.P s) : c.onP (c.onP x) = x := Subtype.ext (involutive C x.val)

variable (σ : Induction.SmoothRep.{0,g,r} ℂ Q) (B : Module.End ℂ σ.obj)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (c.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))

abbrev restricted : Representation ℂ c.diagram.H σ.obj :=
  σ.obj.ρ.comp (stabilizerToInducing Q (C.P s) w)

theorem smooth : IsSmooth (c.restricted σ) := by
  refine isSmooth_comp (stabilizerToInducing Q (C.P s) w) ?_ σ.property
  apply Continuous.subtype_mk
  change Continuous (fun x : S => (MulAut.conj w⁻¹) x.val.val)
  simp only [MulAut.conj_apply]
  fun_prop

include hB in
/-- The factor `y` is applied to the inducing coefficient before the outside operator. -/
def intertwiner : (c.restricted σ).IntertwiningMap
    (automorphismInducing c.diagram.H c.symmetry.α c.symmetry.hH (c.restricted σ)) where
  toLinearMap := B.comp (σ.obj.ρ c.y)
  isIntertwining' x := by
    apply LinearMap.ext
    intro v
    let z := stabilizerToInducing Q (C.P s) w x
    let x' : S := ⟨c.onP x.val, (c.symmetry.hH _).mpr x.property⟩
    let z' := stabilizerToInducing Q (C.P s) w x'
    let t : Q := ⟨C.action.θ z'.val, (c.hQ _).mpr z'.property⟩
    have eq : c.y * z = t * c.y := by
      apply Subtype.ext
      change c.y.val * z.val = C.action.θ z'.val * c.y.val
      rw [show z.val = w⁻¹ * x.val.val * w from stabilizerToInducing_apply Q (C.P s) w x,
        show z'.val = w⁻¹ * x'.val.val * w from stabilizerToInducing_apply Q (C.P s) w x',
        c.conjugate]
      change _ = c.y.val * (w⁻¹ * C.action.θ (C.action.θ x.val.val) * w) * _ * _
      rw [involutive C x.val.val, inv_mul_cancel_right]
    change B (σ.obj.ρ c.y (σ.obj.ρ z v)) = σ.obj.ρ z' (B (σ.obj.ρ c.y v))
    rw [← Module.End.mul_apply (σ.obj.ρ c.y), ← map_mul, eq, map_mul, Module.End.mul_apply]
    exact hB z' (σ.obj.ρ c.y v)

abbrev operator : Module.End ℂ (c.diagram.fibre (c.restricted σ)) :=
  c.diagram.value (c.restricted σ) c.symmetry (c.intertwiner σ B hB)

abbrev classOf : σ.obj →ₗ[ℂ] c.diagram.fibre (c.restricted σ) :=
  Representation.Coinvariants.mk ((c.restricted σ).comp c.diagram.onIntersection)

theorem operator_mk (v : σ.obj) :
    c.operator σ B hB (c.classOf σ v) = c.classOf σ (B (σ.obj.ρ c.y v)) := rfl

variable [T2Space H]

abbrev coefficient : Representation ℂ c.diagram.J (c.diagram.fibre (c.restricted σ)) := by
  letI : LocallyCompactSpace (C.P s) := c.hcP.locallyCompactSpace
  exact c.diagram.coefficient (c.restricted σ)

local notation "Y" => compactInduced c.diagram.H (c.restricted σ)

set_option maxHeartbeats 900000 in
/-- Evaluation at the identity of the compact comparison carries the outside
action to the coefficient action with correction `y`. -/
theorem comparison (hU : IsLimitOfCompactSubgroups (C.U s)) :
    ∃ E : Representation.Equiv (((Y).toCoinvariants c.diagram.r.ker).comp c.diagram.s)
        (compactInduced c.diagram.J (c.coefficient σ)),
    ∀ f f' : CompactFunctions c.diagram.H (c.restricted σ),
      (∀ x, eval c.diagram.H (c.restricted σ) f'.val x = B (σ.obj.ρ c.y (eval c.diagram.H (c.restricted σ) f.val (c.onP x)))) →
      eval c.diagram.J (c.coefficient σ) (E (Representation.Coinvariants.mk _ f')).val 1 =
        c.operator σ B hB (eval c.diagram.J (c.coefficient σ) (E (Representation.Coinvariants.mk _ f)).val 1) := by
  let : LocallyCompactSpace (C.P s) := c.hcP.locallyCompactSpace
  have hker : IsLimitOfCompactSubgroups c.diagram.r.ker := by
    have he : c.diagram.r.ker = (C.U s).subgroupOf (C.P s) :=
      Subgroup.ext fun x => (C.dec s).projection_eq_one_iff x
    rw [he]
    exact isLimitOfCompactSubgroups_subgroupOf (C.U s) (C.P s) c.hcP hU
  exact comparisonAtOne c.diagram (c.restricted σ) c.symmetry (c.intertwiner σ B hB)
    (c.smooth σ) hker c.onP_sq

end StableCell
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
