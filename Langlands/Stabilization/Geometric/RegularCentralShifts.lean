import Langlands.Stabilization.Geometric.Descent.SemisimpleBlocks
import Langlands.Stabilization.Geometric.RegularOrbitFactors

/-! Coherent central translations of regular lifts. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj Classical

universe u
namespace Langlands.Stabilization.Geometric.StableShift

section Local
variable {k : Type u} [Field k] [CharZero k] {M : MultipleGroup k} (Z : CentralTorus M)

/-- Geometric conjugacy after a specified central translation of the second lift. -/
def Rel (t : rationalPoints Z.Z.toGrp) (x y : M.points) : Prop :=
  M.GeometricallyConjugate (i := x.1) (j := y.1) x.2
    (rationalPoints.map (Z.embed y.1) t * y.2)

variable {Z} {s t : rationalPoints Z.Z.toGrp} {x y z : M.points}

theorem Rel.one (h : M.GeometricallyConjugate (i := x.1) (j := y.1) x.2 y.2) :
    Rel Z 1 x y := by
  simpa only [Rel,map_one,one_mul] using h

theorem Rel.refl (Z : CentralTorus M) (x : M.points) : Rel Z 1 x x :=
  Rel.one (MultipleGroup.GeometricallyConjugate.refl _)

theorem Rel.trans (h : Rel Z s x y) (g : Rel Z t y z) : Rel Z (s * t) x z := by
  unfold Rel at *
  have hh := g.central_conj Z s 1
  rw [map_mul,mul_assoc]
  exact h.trans (by simpa only [MulAut.conj_apply, one_mul, inv_one, mul_one] using hh)

theorem Rel.symm (h : Rel Z s x y) : Rel Z s⁻¹ y x := by
  unfold Rel at *
  have hh := h.symm.central_conj Z s⁻¹ 1
  simpa only [MulAut.conj_apply,one_mul,inv_one,mul_one,map_inv,inv_mul_cancel_left] using hh

/-- The central stabilizer of the geometric class of the lift is trivial. -/
def Free (Z : CentralTorus M) (x : M.points) : Prop :=
  ∀ t, Rel Z t x x → t = 1

theorem Rel.unique (h : Rel Z s x y) (g : Rel Z t x y) (hx : Free Z x) : s = t :=
  mul_inv_eq_one.mp (hx _ (h.trans g.symm))

def fibre (Z : CentralTorus M) (x : M.points) : Set M.points := {y | ∃ t, Rel Z t x y}

theorem Rel.fibre_eq (h : Rel Z t x y) : fibre Z x = fibre Z y := by
  ext w
  exact ⟨fun ⟨_,g⟩ => ⟨_,h.symm.trans g⟩,fun ⟨_,g⟩ => ⟨_,h.trans g⟩⟩

theorem fibre_nonempty (Z : CentralTorus M) (x : M.points) : (fibre Z x).Nonempty :=
  ⟨x,1,Rel.refl Z x⟩

/-- One reference point for a fibre, chosen without a distinguished lift. -/
def reference (Z : CentralTorus M) (x : M.points) : M.points := (fibre_nonempty Z x).some

theorem Rel.reference_eq (h : Rel Z t x y) : reference Z x = reference Z y := by
  let pick : {S : Set M.points // S.Nonempty} → M.points := fun S => S.property.some
  exact congrArg pick (show (⟨fibre Z x,fibre_nonempty Z x⟩ : {S : Set M.points // S.Nonempty}) =
    ⟨fibre Z y,fibre_nonempty Z y⟩ from Subtype.ext h.fibre_eq)

theorem reference_spec (Z : CentralTorus M) (x : M.points) :
    ∃ t, Rel Z t x (reference Z x) := (fibre_nonempty Z x).some_mem

/-- The shift from the reference geometric orbit to the given lift. -/
def offset (Z : CentralTorus M) (x : M.points) : rationalPoints Z.Z.toGrp :=
  (reference_spec Z x).choose

theorem Rel.offset_eq (h : Rel Z t x y) (hx : Free Z x) :
    offset Z x = t * offset Z y := by
  have hy : Rel Z (offset Z y) y (reference Z y) := (reference_spec Z y).choose_spec
  rw [← h.reference_eq] at hy
  exact Rel.unique (reference_spec Z x).choose_spec (h.trans hy) hx

theorem Rel.of_conj (Z : CentralTorus M) (i : M.Index) (a g : (M.component i).points)
    (z : rationalPoints Z.Z.toGrp) :
    Rel Z z ⟨i,rationalPoints.map (Z.embed i) z * MulAut.conj g a⟩ ⟨i,a⟩ := by
  exact ((MultipleGroup.GeometricallyConjugate.refl (M := M) (i := i) a).central_conj Z z g).symm

end Local

open RegularOrbit
variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {x : G.Points V}

/-- The geometric stabilizer condition on a regular class implies
freeness for the rational central translations at every place. -/
theorem free_at (hx : W.RegularModTorus x) (v : V) :
    Free (W.localTorus v.val) (atPlace v x) := by
  intro z hz
  let k := AtPlace F v.val
  let a : barSpec k ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (barSpec k).hom
  have hfpqc := fieldExtension_fpqc k (AlgebraicClosure k)
  have : Surjective (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.1
  have : Flat (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.2.1
  have : Epi a.left := Flat.epi_of_flat_of_surjective (algebraBaseMap k (AlgebraicClosure k))
  have : Epi a := Over.epi_of_epi_left _
  apply (cancel_epi a).mp
  rw [MonObj.comp_one]
  apply (hx v).2 (a ≫ z)
  let M := (G.localGroup v.val).toMultipleGroup
  let i := x.1 v
  let b := rationalPoints.map ((W.localTorus v.val).embed i) z * x.2 v
  obtain ⟨f,hf,_⟩ := M.isClass
  have hs : (f.ψ i i).toFun (𝟙 _) (a ≫ b) = a ≫ b :=
    ((f.ψ i i).toFun (𝟙 _)).injective (f.comp i i i (𝟙 _) (a ≫ b)).symm
  have hg : IsConj (a ≫ x.2 v) (a ≫ b) := hs ▸ hz f hf
  unfold b at hg
  rw [MonObj.comp_mul,rationalPoints.map_apply,← Category.assoc] at hg
  exact hg

def offsets (W : GlobalCentralTorus G) (x : G.Points V) : W.Points V :=
  fun v => offset (W.localTorus v.val) (atPlace v x)

theorem offsets_stable (hx : W.RegularModTorus x) {y : G.Points V}
    (h : ∀ v : V, (G.localGroup v.val).toMultipleGroup.GeometricallyConjugate
      (i := x.1 v) (j := y.1 v) (x.2 v) (y.2 v)) : offsets W x = offsets W y := by
  funext v
  have hr : Rel (W.localTorus v.val) 1 (atPlace v x) (atPlace v y) := Rel.one (h v)
  exact (hr.offset_eq (free_at hx v)).trans (one_mul _)

theorem offsets_translate (z : W.Points V) (g : G.ComponentPoints V x.1)
    {y : G.Points V} (hy : W.RegularModTorus y)
    (he : y = ⟨x.1,W.embedAt V x.1 z * MulAut.conj g x.2⟩) :
    offsets W y = z * offsets W x := by
  subst y
  funext v
  exact (Rel.of_conj (W.localTorus v.val) _ (x.2 v) (g v) (z v)).offset_eq (free_at hy v)

end Langlands.Stabilization.Geometric.StableShift
