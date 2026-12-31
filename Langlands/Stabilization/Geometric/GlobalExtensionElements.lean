import Langlands.Stabilization.Geometric.ArithmeticFlagProjection
import Langlands.Stabilization.Coefficient.DeltaProof

/-! # Recovering global extensions from their semisimple cosets -/

noncomputable section
open Langlands.Global
open scoped Classical Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {q : FinitePlace F}
    {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {J : ArithmeticRow A B q U a m}

namespace ArithmeticRow.Inclusion

variable (ι : J.Inclusion)

private theorem elements_at (d : J.AmbientDatum) {x : ComplexGL J.ambientL.n}
    (hx : x ∈ (J.ambientMark d).elements) :
    (J.ambientMark d).elements = (fun z => x * z) '' (center J.ambientL : Set _) := by
  obtain ⟨u,hu,rfl⟩ := hx
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(center J.ambientL).mul_mem ((center J.ambientL).inv_mem hu) hz,
      by simp only [← mul_assoc,mul_inv_cancel_right]⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(center J.ambientL).mul_mem hu hz,(mul_assoc _ _ _).symm⟩

private theorem dual_at (d : J.AmbientDatum) {x : ComplexGL J.ambientL.n}
    (hx : x ∈ (J.ambientMark d).elements) :
    ((show Subgroup (ComplexGL J.ambientL.n) from d.datum.dual) : Set _) =
      connectedComponentIn {g | g ∈ J.ambientL.dual ∧ x * g = g * x} 1 := by
  obtain ⟨u,hu,rfl⟩ := hx
  let s : ComplexGL J.ambientL.n := d.datum.s
  have hd : ((show Subgroup (ComplexGL J.ambientL.n) from d.datum.dual) : Set _) =
      connectedComponentIn {g | g ∈ J.ambientL.dual ∧ s * g = g * s} 1 := d.datum.dual_eq
  refine hd.trans (congrArg (fun S => connectedComponentIn S 1) ?_)
  ext g
  apply and_congr_right
  intro hg
  change s * g = g * s ↔ s * u * g = g * (s * u)
  rw [mul_assoc,← Subgroup.mem_centralizer_iff.mp hu.2 g hg,← mul_assoc,← mul_assoc,
    mul_left_inj]

/-- For a fixed Levi inclusion the two groups are forced by the common
semisimple element and the product condition on the Weil lifts. -/
theorem eq_of_mem {d e : J.AmbientDatum} (hd : ι.IsExtension d) (he : ι.IsExtension e)
    {x : ComplexGL J.ambientL.n} (hx : x ∈ (J.ambientMark d).elements)
    (hy : x ∈ (J.ambientMark e).elements) : J.ambientMark d = J.ambientMark e := by
  have hg : d.datum.group = e.datum.group := by
    apply SetLike.coe_injective
    exact hd.2.2.trans ((congrArg (fun S =>
      (MonoidHom.inl (ComplexGL J.ambientL.n) J.M.W '' S) * (ι.embedded : Set _))
      ((dual_at d hx).trans (dual_at e hy).symm)).trans he.2.2.symm)
  have hs := (elements_at d hx).trans (elements_at e hy).symm
  exact congrArg₂ ExtensionMark.mk hg hs

theorem elements_injective : Function.Injective (fun e : ι.Extension => e.val.elements) := by
  rintro ⟨_,d,hd,rfl⟩ ⟨_,e,he,rfl⟩ h
  have hx : (show ComplexGL J.ambientL.n from d.datum.s) ∈ (J.ambientMark d).elements :=
    ⟨1,(center J.ambientL).one_mem,mul_one _⟩
  change (J.ambientMark d).elements = (J.ambientMark e).elements at h
  exact Subtype.ext (ι.eq_of_mem hd he hx (h ▸ hx))

/-- To enumerate the extensions it suffices that the semisimple cosets
are disjoint for distinct indices and meet every eligible coset. -/
def enumerate {E : Type} (d : E → J.AmbientDatum) (hd : ∀ e, ι.IsExtension (d e))
    (separate : ∀ i j x, x ∈ (J.ambientMark (d i)).elements →
      x ∈ (J.ambientMark (d j)).elements → i = j)
    (cover : ∀ t, ι.IsExtension t → ∃ i x, x ∈ (J.ambientMark (d i)).elements ∧
      x ∈ (J.ambientMark t).elements) : ι.Enumeration E where
  datum := d
  incidence := hd
  unique := by
    intro i j h
    change J.ambientMark (d i) = J.ambientMark (d j) at h
    have hx : (show ComplexGL J.ambientL.n from (d i).datum.s) ∈ (J.ambientMark (d i)).elements :=
      ⟨1,(center J.ambientL).one_mem,mul_one _⟩
    exact separate i j _ hx (by rw [← h]; exact hx)
  complete t ht := by
    obtain ⟨i,_,hx,hy⟩ := cover t ht
    exact ⟨i,ι.eq_of_mem (hd i) ht hx hy⟩

private theorem dual_lands (s : J.M.L.dual) : ι.dual s ∈ J.ambientL.dual := by
  let t : J.M.L.group := ⟨MonoidHom.inl _ J.M.W s.val,s.property⟩
  have he : MonoidHom.inl _ J.M.W (ι.dual s) = (ι.map t).val :=
    Prod.ext rfl (ι.projection t).symm
  change MonoidHom.inl _ J.M.W (ι.dual s) ∈ J.ambientL.group
  rw [he]
  exact (ι.map t).property

/-- The condition on the dual inclusion only concerns the central torus
appearing in the mark. -/
def CentralImage : Prop :=
  ∀ t : J.M.L.dual, t.val ∈ neutral (fixedH J.D.datum) → ι.dual t ∈ center J.ambientL

theorem centralImage_of_onto (h : Function.Surjective ι.map) : ι.CentralImage := by
  have hsub : (neutral (fixedH J.D.datum) : Set (ComplexGL J.M.L.untwisted.n)) ⊆
      (center J.M.L.untwisted.toMatrixLGroup : Set (ComplexGL J.M.L.untwisted.n)) := by
    rw [Coefficient.Delta.neutral_eq]
    apply Set.Subset.trans _ J.model.elliptic.2
    apply connectedComponentIn_mono
    intro z hz
    exact ⟨hz.1,fun x hx => (Subgroup.mem_centralizer_iff.mp hz.2 x hx).symm⟩
  intro t ht
  refine ⟨ι.dual_lands t,Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := h ⟨MonoidHom.inl _ J.M.W x,hx⟩
  have hy' : MonoidHom.inl _ J.M.W y.val.1 = y.val :=
    Prod.ext rfl ((ι.projection y).symm.trans (by rw [hy]; rfl)).symm
  let s : J.M.L.dual := ⟨y.val.1,show MonoidHom.inl _ J.M.W y.val.1 ∈ J.M.L.group by
    rw [hy']; exact y.property⟩
  have he : ι.dual s = x := by
    change (ι.map ⟨MonoidHom.inl _ J.M.W y.val.1,_⟩).val.1 = _
    rw [show (⟨MonoidHom.inl _ J.M.W y.val.1,_⟩ : J.M.L.group) = y from Subtype.ext hy',hy]
    rfl
  rw [← he,← map_mul,← map_mul]
  exact congrArg ι.dual (Subtype.ext (Subgroup.mem_centralizer_iff.mp (hsub ht).2 _ s.property))

/-- When the connected central torus maps into the ambient centre,
the only possible semisimple coset is the one through the embedded element. -/
theorem subsingleton_of_centralImage (h : ι.CentralImage) : Subsingleton ι.Extension := by
  let s : J.M.L.dual := ⟨J.D.datum.s, by simpa [MatrixLGroup.untwisted] using J.D.datum.s_mem⟩
  have mem (d : J.AmbientDatum) (hd : ι.IsExtension d) : ι.dual s ∈ (J.ambientMark d).elements := by
    have hx : (show ComplexGL J.ambientL.n from d.datum.s) ∈ (J.ambientMark d).elements :=
      ⟨1,(center J.ambientL).one_mem,mul_one _⟩
    obtain ⟨_,⟨z,hz,_,⟨t,ht,rfl⟩,rfl⟩,he⟩ := hd.2.1 hx
    refine ⟨_,(center J.ambientL).inv_mem ((center J.ambientL).mul_mem hz (h t ht)),?_⟩
    change ι.dual s * (z * ι.dual t) = _ at he
    rw [← he]
    exact mul_inv_cancel_right _ _
  constructor
  rintro ⟨_,d,hd,rfl⟩ ⟨_,e,he,rfl⟩
  exact Subtype.ext (ι.eq_of_mem hd he (mem d hd) (mem e he))

end ArithmeticRow.Inclusion

namespace CoefficientCase.StableLevel

variable {p : A.ζ.Part A.V} {S : Finset (Place F)} {R : StableLevel A p S}
    {b : U.StableEntry} {k : R.X.full.I.Stable}

theorem PrincipalTest.atTop (hb : U.QuasiSplit b.1 ∧ U.Unramified b.1)
    (T : R.PrincipalTest q b hb.1 ⊤ k) (ι : T.J.Inclusion) (h : Function.Surjective ι.map)
    (L : ι.Enumeration (U.Ext b.1 (U.trivial b.1 hb.1))) : R.AtAdded q b ⊤ k := by
  have := ι.subsingleton_of_centralImage (ι.centralImage_of_onto h)
  refine ⟨hb,⟨fun e => e.property (L.lookup.injective ?_)⟩,⟨T⟩⟩
  exact Subsingleton.elim _ _

end CoefficientCase.StableLevel
end Langlands.Stabilization.Geometric
