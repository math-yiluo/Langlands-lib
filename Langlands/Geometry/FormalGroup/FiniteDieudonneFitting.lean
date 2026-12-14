import Langlands.Geometry.FormalGroup.FiniteDieudonnePointFinite
import Langlands.Geometry.FormalGroup.DieudonneCovectorFiniteLength
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Length

/-! # Fitting decomposition for finite Dieudonné modules -/

noncomputable section

namespace Langlands.FiniteDieudonneModule

open WittSemilinear DieudonneCovectors Function

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (M : FiniteDieudonneModule p k)

local instance fittingInvSurjective : RingHomSurjective (WittVector.frobeniusEquiv p k).symm.toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).symm.surjective⟩

/-- The two inclusions in a splitting into an F-nilpotent and a V-nilpotent summand. -/
structure OperatorSplit (P Q : FiniteDieudonneModule p k) where
  left : P.Hom M
  right : Q.Hom M
  bij : Bijective (left.val.coprod right.val)
  nilF : ∃ n : ℕ, ∀ x : P.X, P.F^[n] x = 0
  nilV : ∃ n : ℕ, ∀ x : Q.X, Q.V^[n] x = 0

private theorem fitting_index : ∃ n : ℕ, IsCompl (M.vImage n) (kernelFiltration M.V n) ∧
    ∀ x : M.X, p^n • x = 0 := by
  obtain ⟨hN,hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp M.finiteLength
  obtain ⟨a,ha⟩ := M.killed
  obtain ⟨b,hb : ∀ m ≥ b, M.vImage b = M.vImage m⟩ :=
    IsArtinian.monotone_stabilizes (images M.V)
  have mono : Monotone (kernelFiltration M.V) := by
    apply monotone_nat_of_le_succ
    intro i x hx
    rw [mem_kernelFiltration_iff,iterate_succ_apply', (mem_kernelFiltration_iff _ _ _).mp hx,
      map_zero]
  obtain ⟨c,hc : ∀ m ≥ c, kernelFiltration M.V c = kernelFiltration M.V m⟩ :=
    monotone_stabilizes_iff_noetherian.mpr hN ⟨_,mono⟩
  let n := b+c+a
  have him : M.vImage n = M.vImage (n+n) :=
    (hb n (by omega)).symm.trans (hb _ (by omega))
  have hker : kernelFiltration M.V n = kernelFiltration M.V (n+n) :=
    (hc n (by omega)).symm.trans (hc _ (by omega))
  refine ⟨n,⟨?_,?_⟩,fun x => by rw [show n = b+c+a from rfl,pow_add,mul_smul,ha,smul_zero]⟩
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    obtain ⟨y,rfl⟩ := (mem_vImage _ _).mp hx
    apply (mem_kernelFiltration_iff _ _ _).mp
    rw [hker,mem_kernelFiltration_iff,iterate_add_apply]
    exact (mem_kernelFiltration_iff _ _ _).mp hy
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx : M.V^[n] x ∈ M.vImage (n+n) := by
      rw [← him]
      exact (mem_vImage _ _).mpr ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := (mem_vImage _ _).mp hx
    rw [iterate_add_apply] at hy
    refine Submodule.mem_sup.mpr ⟨M.V^[n] y,(mem_vImage _ _).mpr ⟨y,rfl⟩,
      x - M.V^[n] y,?_,add_sub_cancel _ _⟩
    have hsub (m : ℕ) (u v : M.X) : M.V^[m] (u-v) = M.V^[m] u - M.V^[m] v := by
      induction m with
      | zero => rfl
      | succ m ih => rw [iterate_succ_apply',ih,map_sub,iterate_succ_apply',iterate_succ_apply']
    rw [mem_kernelFiltration_iff,hsub,hy,sub_self]

theorem fitting : ∃ P Q : FiniteDieudonneModule p k, Nonempty (M.OperatorSplit P Q) := by
  obtain ⟨n,hc,hn⟩ := M.fitting_index
  let I := M.vImage n
  let K := kernelFiltration M.V n
  have hF (x : M.X) (hx : x ∈ K) : M.F x ∈ K := by
    have h : Function.Commute M.V M.F := fun z => (M.VF z).trans (M.FV z).symm
    rw [show K = kernelFiltration M.V n from rfl,mem_kernelFiltration_iff,h.iterate_left n x,
      (mem_kernelFiltration_iff _ _ _).mp hx,map_zero]
  have hV (x : M.X) (hx : x ∈ K) : M.V x ∈ K := by
    apply (mem_kernelFiltration_iff _ _ _).mpr
    rw [← iterate_succ_apply,iterate_succ_apply',(mem_kernelFiltration_iff _ _ _).mp hx,map_zero]
  let P : FiniteDieudonneModule p k :=
    { X := I
      finiteLength := M.finiteLength.of_injective (f := I.subtype) Subtype.val_injective
      F := M.F.restrict fun _ hx => vImage_F hx
      V := M.V.restrict fun _ hx => vImage_V hx
      FV := fun y => Subtype.ext (M.FV y.val)
      VF := fun y => Subtype.ext (M.VF y.val) }
  let Q : FiniteDieudonneModule p k :=
    { X := K
      finiteLength := M.finiteLength.of_injective (f := K.subtype) Subtype.val_injective
      F := M.F.restrict hF
      V := M.V.restrict hV
      FV := fun y => Subtype.ext (M.FV y.val)
      VF := fun y => Subtype.ext (M.VF y.val) }
  let i : P.Hom M := ⟨I.subtype,fun _ => rfl,fun _ => rfl⟩
  let j : Q.Hom M := ⟨K.subtype,fun _ => rfl,fun _ => rfl⟩
  refine ⟨P,Q,⟨i,j,(Submodule.prodEquivOfIsCompl I K hc).bijective,⟨n,?_⟩,⟨n,?_⟩⟩⟩
  · intro x
    have hi : Semiconj i.val P.F M.F := i.property.1
    apply I.subtype_injective
    change i.val (P.F^[n] x) = i.val 0
    rw [hi.iterate_right n x,map_zero]
    obtain ⟨y,hy⟩ := (mem_vImage n (i.val x)).mp (show (x : I).val ∈ I from x.property)
    rw [← hy,iterate_F_V,hn]
  · intro x
    have hj : Semiconj j.val Q.V M.V := j.property.2
    apply K.subtype_injective
    change j.val (Q.V^[n] x) = j.val 0
    rw [hj.iterate_right n x,map_zero]
    exact (mem_kernelFiltration_iff _ _ _).mp (show (x : K).val ∈ K from x.property)

namespace OperatorSplit

variable {M} {P Q P' Q' : FiniteDieudonneModule p k} (s : M.OperatorSplit P Q)
local notation "W" => WittVector p k
include s

theorem transport (hP : P'.Isomorphic P) (hQ : Q'.Isomorphic Q) :
    Nonempty (M.OperatorSplit P' Q') := by
  obtain ⟨e,he⟩ := hP
  obtain ⟨f,hf⟩ := hQ
  let i : P'.Hom M := ⟨s.left.val.comp e.toLinearMap,
    fun x => by rw [LinearMap.comp_apply,he.1,s.left.property.1,LinearMap.comp_apply],
    fun x => by rw [LinearMap.comp_apply,he.2,s.left.property.2,LinearMap.comp_apply]⟩
  let j : Q'.Hom M := ⟨s.right.val.comp f.toLinearMap,
    fun x => by rw [LinearMap.comp_apply,hf.1,s.right.property.1,LinearMap.comp_apply],
    fun x => by rw [LinearMap.comp_apply,hf.2,s.right.property.2,LinearMap.comp_apply]⟩
  refine ⟨i,j,s.bij.comp (e.prodCongr f).bijective,?_,?_⟩
  · obtain ⟨n,hn⟩ := s.nilF
    have h : Semiconj e P'.F P.F := he.1
    exact ⟨n,fun x => e.injective (by rw [h.iterate_right n x,hn,map_zero])⟩
  · obtain ⟨n,hn⟩ := s.nilV
    have h : Semiconj f Q'.V Q.V := hf.2
    exact ⟨n,fun x => f.injective (by rw [h.iterate_right n x,hn,map_zero])⟩

theorem length_eq : (Module.length W M.X).toNat =
    (Module.length W P.X).toNat + (Module.length W Q.X).toNat := by
  rw [← (LinearEquiv.ofBijective _ s.bij).length_eq,Module.length_prod,
    ENat.toNat_add (Module.length_ne_top_iff.mpr P.finiteLength)
      (Module.length_ne_top_iff.mpr Q.finiteLength)]

variable (B : Type u) [CommRing B] [Algebra k B] [CharP B p]

theorem points_bijective : Bijective (fun g : M.points B =>
    (precompose s.left g, precompose s.right g)) := by
  let e := LinearEquiv.ofBijective _ s.bij
  have he (x : P.X) (y : Q.X) : e (x,y) = s.left.val x + s.right.val y := rfl
  constructor
  · intro g g' h
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    have hx : g.val (s.left.val x) = g'.val (s.left.val x) :=
      congrArg (fun t : P.points B × Q.points B => t.1.val x) h
    have hy : g.val (s.right.val y) = g'.val (s.right.val y) :=
      congrArg (fun t : P.points B × Q.points B => t.2.val y) h
    rw [he,map_add,map_add,hx,hy]
  · rintro ⟨u,v⟩
    let g := (u.val.coprod v.val).comp e.symm.toLinearMap
    have hg (x : P.X) (y : Q.X) : g (s.left.val x + s.right.val y) = u.val x + v.val y := by
      rw [← he,show g (e (x,y)) = (u.val.coprod v.val) (e.symm (e (x,y))) from rfl,
        e.symm_apply_apply]; rfl
    have hmem : g ∈ M.points B := by
      constructor <;> intro z <;> obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
      · rw [he,map_add,← s.left.property.1,← s.right.property.1,hg,hg,u.property.1,v.property.1,map_add]
      · rw [he,map_add,← s.left.property.2,← s.right.property.2,hg,hg,u.property.2,v.property.2,map_add]
    refine ⟨⟨g,hmem⟩,Prod.ext (Subtype.ext (LinearMap.ext fun x => ?_))
      (Subtype.ext (LinearMap.ext fun y => ?_))⟩
    · change g (s.left.val x) = u.val x
      simpa only [map_zero,add_zero] using hg x 0
    · change g (s.right.val y) = v.val y
      simpa only [map_zero,zero_add] using hg 0 y

end OperatorSplit
end Langlands.FiniteDieudonneModule
