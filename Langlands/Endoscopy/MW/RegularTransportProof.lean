import Langlands.Endoscopy.MW.RegularTransport
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Transport by an intertwiner of adjoint actions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

namespace RegularTransport
variable {F : Type u} [Field F] {G H Z : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : H ≅ H} {E : G ≅ H} {x : rationalPoints G} {y : rationalPoints H}
  (e : adjointAt α x ≪≫ E = E ≪≫ adjointAt β y)

include e

theorem inverse : adjointAt β y ≪≫ E.symm = E.symm ≪≫ adjointAt α x := by
  apply Iso.ext
  have h := congrArg Iso.hom e
  simp only [Iso.trans_hom] at h ⊢
  apply (cancel_mono E.hom).mp
  rw [Category.assoc, Category.assoc, h, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

theorem semisimple (hx : TwistedSemisimple α x) : TwistedSemisimple β y := by
  let b := baseChange (toAlgebraicClosure F)
  let D := b.mapIso E
  have h : D.hom ≫ (b.mapIso (adjointAt β y)).hom = (b.mapIso (adjointAt α x)).hom ≫ D.hom := by
    have he := congrArg Iso.hom e
    simp only [Iso.trans_hom] at he
    exact (b.map_comp _ _).symm.trans ((congrArg b.map he.symm).trans (b.map_comp _ _))
  obtain ⟨B,T,i,j,⟨hi,hj,f,hf⟩,a,d,ha,hd⟩ := hx
  refine ⟨B, T, i ≫ D.hom, j ≫ D.hom, ⟨hi.comp_iso D, hj.comp_iso D, f, ?_⟩, a, d, ?_, ?_⟩
  · rw [← Category.assoc, hf]
  · rw [Category.assoc, h, ← Category.assoc, ha, Category.assoc]
  · rw [Category.assoc, h, ← Category.assoc, hd, Category.assoc]

theorem represents {i : Z ⟶ G}
    (hi : (endomorphismFixedSubgroup (adjointAt α x).hom).IsRepresentedBy i) :
    (endomorphismFixedSubgroup (adjointAt β y).hom).IsRepresentedBy (i ≫ E.hom) := by
  have he := congrArg Iso.hom e
  simp only [Iso.trans_hom] at he
  have hu := congrArg Iso.hom (inverse e)
  simp only [Iso.trans_hom, Iso.symm_hom] at hu
  have : Mono i.hom.hom := hi.1
  have : IsIso E.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso E).hom)
  refine ⟨by rw [Grp.comp_hom_hom]; infer_instance, le_antisymm ?_ ?_⟩
  · have h := (range_le_endomorphismFixedSubgroup_iff _ _).mp hi.2.le
    apply (range_le_endomorphismFixedSubgroup_iff _ _).mpr
    rw [Category.assoc, ← he, ← Category.assoc, h]
  · intro V z hz
    have h : z ≫ E.inv.hom.hom ∈ (SubgroupFunctor.range i).carrier V := by
      rw [hi.2, mem_endomorphismFixedSubgroup, Category.assoc, ← Grp.comp_hom_hom,
        ← hu, Grp.comp_hom_hom, ← Category.assoc, (mem_endomorphismFixedSubgroup _ _).mp hz]
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp h
    exact SubgroupFunctor.mem_range.mpr ⟨v, by rw [Grp.comp_hom_hom, ← Category.assoc, hv,
      Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]⟩

def model (m : SemisimpleModel α x) : SemisimpleModel β y where
  semisimple := semisimple e m.semisimple
  Z := m.Z
  i := m.i ≫ E.hom
  represents := represents e m.represents

def regular (m : RegularModel α x) : RegularModel β y where
  toSemisimpleModel := model e m.toSemisimpleModel
  commutative := m.commutative
  torus := m.torus

end RegularTransport
open RegularTransport

theorem regularTransport : RegularTransportStatement.{u} := by
  intro F _ G H α β E x y e
  have h := inverse e
  refine ⟨⟨semisimple e, semisimple h⟩, ?_,
    ⟨Nonempty.map (model e), Nonempty.map (model h)⟩,
    ⟨Nonempty.map (regular e), Nonempty.map (regular h)⟩⟩
  intro Z i
  refine ⟨represents e, fun hi => ?_⟩
  simpa only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] using represents h hi

end Langlands.Endoscopy.MW
