import Langlands.Representation.RealReductive.VoganDerivedAdjoint
import Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter

/-! # Exact coinduction commutes with cohomology -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep
universe u v u' v' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : P.RelativePairHom Q}

/-- Every lift of a surjective intertwiner through a pair of adjunctions is surjective. -/
def RelativePairHom.CoinductionPreservesSurjections (i : P.RelativePairHom Q) : Prop :=
  ∀ {X Y : ModuleRep.{u,v,w} P} {U V : ModuleRep.{u',v',w} Q}
    {c : U.Space →ₗ[ℂ] X.Space} {d : V.Space →ₗ[ℂ] Y.Space},
    IsRightAdjointValue i X U c → IsRightAdjointValue i Y V d →
    ∀ {f : X.Space →ₗ[ℂ] Y.Space} {g : U.Space →ₗ[ℂ] V.Space},
    X.Intertwines Y f → U.Intertwines V g → d.comp g = f.comp c →
    Function.Surjective f → Function.Surjective g

namespace RelativePairHom.CoinductionPreservesSurjections
variable (h : CoinductionPreservesSurjections.{u,v,u',v',w} i)

include h in
/-- A right adjoint preserving surjections preserves the image-kernel equality. -/
theorem range_eq_ker {X Y Z : ModuleRep.{u,v,w} P} {U V W : ModuleRep.{u',v',w} Q}
    {c : U.Space →ₗ[ℂ] X.Space} {d : V.Space →ₗ[ℂ] Y.Space} {e : W.Space →ₗ[ℂ] Z.Space}
    (hc : IsRightAdjointValue i X U c) (hd : IsRightAdjointValue i Y V d)
    (he : IsRightAdjointValue i Z W e)
    {f : X.Space →ₗ[ℂ] Y.Space} {g : Y.Space →ₗ[ℂ] Z.Space}
    {a : U.Space →ₗ[ℂ] V.Space} {b : V.Space →ₗ[ℂ] W.Space}
    (hf : X.Intertwines Y f) (hg : Y.Intertwines Z g)
    (ha : U.Intertwines V a) (hb : V.Intertwines W b)
    (h₁ : d.comp a = f.comp c) (h₂ : e.comp b = g.comp d)
    (hex : LinearMap.range f = LinearMap.ker g) : LinearMap.range a = LinearMap.ker b := by
  have hz : g.comp f = 0 := LinearMap.ext fun x => LinearMap.mem_ker.mp
    (show f x ∈ LinearMap.ker g from hex ▸ LinearMap.mem_range_self f x)
  have hw : b.comp a = 0 := by
    apply he.intertwiner_ext (hb.comp ha) (intertwines_zero _ _)
    rw [← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc, h₁, ← LinearMap.comp_assoc,
      hz, LinearMap.zero_comp, LinearMap.comp_zero]
  let p := f.codRestrict (LinearMap.ker g) (fun x => LinearMap.mem_ker.mpr (LinearMap.congr_fun hz x))
  let q := a.codRestrict (LinearMap.ker b) (fun x => LinearMap.mem_ker.mpr (LinearMap.congr_fun hw x))
  have hp : X.Intertwines (kerModule hg) p :=
    ⟨fun k x => Subtype.ext (hf.1 k x), fun t x => Subtype.ext (hf.2 t x)⟩
  have hq : U.Intertwines (kerModule hb) q :=
    ⟨fun k x => Subtype.ext (ha.1 k x), fun t x => Subtype.ext (ha.2 t x)⟩
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := (show y.val ∈ LinearMap.range f by rw [hex]; exact y.prop)
    exact ⟨x,Subtype.ext hx⟩
  have hk := coinductionKernels K L K' L' P Q i Y Z V W g b d e hg hb h₂ hd he
  have ht : Function.Surjective q := h hc hk hp hq
    (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h₁ x)) hs
  refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨x,rfl⟩ := hy
    exact (q x).prop
  · obtain ⟨x,hx⟩ := ht ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩

end RelativePairHom.CoinductionPreservesSurjections

namespace ModuleCochainComplex
variable (I : ModuleCochainComplex.{u,v,w} P)

/-- Differential into cycles, using the zero map in degree zero. -/
def toCycles : (n : ℕ) → (I.term (n-1)).Space →ₗ[ℂ] LinearMap.ker (I.d n)
  | 0 => 0
  | n+1 => (I.d n).codRestrict _ fun x => LinearMap.mem_ker.mpr (LinearMap.congr_fun (I.d_comp_d n) x)

theorem toCycles_intertwines (n : ℕ) :
    (I.term (n-1)).Intertwines (kerModule (I.d_intertwines n)) (I.toCycles n) := by
  cases n with
  | zero => exact intertwines_zero _ _
  | succ n => exact ⟨fun k x => Subtype.ext ((I.d_intertwines n).1 k x),
      fun t x => Subtype.ext ((I.d_intertwines n).2 t x)⟩

theorem range_toCycles (n : ℕ) : LinearMap.range (I.toCycles n) = I.cycleBoundaries n := by
  ext x
  cases n with
  | zero =>
    change x ∈ LinearMap.range (0 : (I.term 0).Space →ₗ[ℂ] LinearMap.ker (I.d 0)) ↔ x.val = 0
    rw [LinearMap.range_zero,Submodule.mem_bot]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  | succ n =>
    change _ ↔ x.val ∈ LinearMap.range (I.d n)
    exact ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩,fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩⟩

variable {I} {J : ModuleCochainComplex.{u',v',w} Q}

/-- For a right adjoint preserving surjections, coinduction of a cohomology module
realizes cohomology of any termwise coinduced complex. -/
theorem IsRightAdjointComplex.cohomology (h : I.IsRightAdjointComplex i J)
    (hs : RelativePairHom.CoinductionPreservesSurjections.{u,v,u',v',w} i)
    {n : ℕ} {X : ModuleRep.{u,v,w} P} {V : ModuleRep.{u',v',w} Q}
    {e : V.Space →ₗ[ℂ] X.Space} (hc : I.IsCohomology n X) (he : IsRightAdjointValue i X V e) :
    J.IsCohomology n V := by
  obtain ⟨c,hc',hd⟩ := h
  have hk := coinductionKernels K L K' L' P Q i _ _ _ _ _ _ _ _
    (I.d_intertwines n) (J.d_intertwines n) (hd n) (hc' n) (hc' (n+1))
  obtain ⟨p,hps,hpk,hpg,hpl⟩ := hc
  have hp : (kerModule (I.d_intertwines n)).Intertwines X p :=
    ⟨fun k x => (hpg k x).choose_spec,fun t x => (hpl t x).choose_spec⟩
  obtain ⟨q,hq,hqe⟩ := hk.lift_intertwiner he hp
  refine ⟨q,hs hk he hp hq hqe hps,?_,fun k x => ⟨_,hq.1 k x⟩,fun t x => ⟨_,hq.2 t x⟩⟩
  change LinearMap.ker q = J.cycleBoundaries n
  rw [← J.range_toCycles]
  symm
  refine hs.range_eq_ker (hc' (n-1)) hk he (I.toCycles_intertwines n) hp
    (J.toCycles_intertwines n) hq ?_ hqe ((I.range_toCycles n).trans hpk.symm)
  cases n with
  | zero => simp [toCycles]
  | succ n => exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hd n) x)

end ModuleCochainComplex
end Langlands.Archimedean.HarishChandraPair
