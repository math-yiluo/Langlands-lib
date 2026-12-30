import Langlands.Endoscopy.GeometricTransfer.KGeometricIndex
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Centralizers and rational component indices along a twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer IdentityComponent

universe u
variable {k : Type u} [Field k] {G M : GroupScheme (Spec (CommRingCat.of k))}
  {α : G ≅ G} {β : M ≅ M}

/-- A twisted inclusion with a defining cocharacter fixed in the Levi. -/
structure LeviEmbedding (α : G ≅ G) (β : M ≅ M) where
  i : M ⟶ G
  z : rationalPoints G
  square : β.hom ≫ i = i ≫ (adjointAt α z).hom
  ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M
  central : IsCentral ψ
  fixed : ψ ≫ β.hom = ψ
  defines : (Dynamic.centralizer (ψ ≫ i)).IsRepresentedBy i

namespace LeviEmbedding
variable (L : LeviEmbedding α β) (p : rationalPoints M)

/-- The twisted chart with the chosen origin. -/
def point : rationalPoints G := rationalPoints.map L.i p * L.z

theorem intertwines : (adjointAt β p).hom ≫ L.i = L.i ≫ (adjointAt α (L.point p)).hom := by
  rw [point, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, innerIso_hom_comp, ← Category.assoc, L.square, innerIso_mul_hom]
  simp only [adjointAt, Iso.trans_hom, Category.assoc]
  rfl

variable {p} {q : rationalPoints G} (R : RegularModel α q) (S : RegularModel β p)

include R in
/-- The full ambient fixed group lies in the defining cocharacter centralizer. -/
theorem fixed_le (h : L.point p = q) :
    endomorphismFixedSubgroup (adjointAt α q).hom ≤ SubgroupFunctor.range L.i := by
  subst q
  have hs : (L.ψ ≫ L.i) ≫ (adjointAt α (L.point p)).hom = L.ψ ≫ L.i := by
    have hs' : L.ψ ≫ (adjointAt β p).hom = L.ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, L.fixed, L.central.comp_innerIso_hom]
    rw [Category.assoc, ← L.intertwines p, ← Category.assoc, hs']
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hs
  have hψ : R.represents.liftOfLE _ hle ≫ R.i = L.ψ ≫ L.i :=
    R.represents.liftOfLE_comp _ hle
  rw [← R.represents.2, L.defines.2, ← torusCentralizer_gm_eq_dynamicCentralizer, ← hψ]
  intro T x hx
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  intro V b t
  let : IsCommMonObj R.Z.X := R.commutative
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  change ((b ≫ a) ≫ R.i.hom.hom) * ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫
    R.i.hom.hom) = ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫ R.i.hom.hom) *
      ((b ≫ a) ≫ R.i.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

include R S in
/-- The Levi regular model also represents the full ambient centralizer. -/
theorem represents (h : L.point p = q) :
    (endomorphismFixedSubgroup (adjointAt α q).hom).IsRepresentedBy (S.i ≫ L.i) := by
  have : Mono L.i.hom.hom := L.defines.1
  have : Mono S.i.hom.hom := S.represents.1
  refine ⟨by rw [Grp.comp_hom_hom]; infer_instance, ?_⟩
  have hf := L.fixed_le R h
  subst q
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
  have hiff (a : T ⟶ M.X) : a ≫ L.i.hom.hom ∈
      (endomorphismFixedSubgroup (adjointAt α (L.point p)).hom).carrier T ↔
      a ∈ (SubgroupFunctor.range S.i).carrier T := by
    rw [S.represents.2, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
      Category.assoc, ← Grp.comp_hom_hom, ← L.intertwines, Grp.comp_hom_hom,
      ← Category.assoc, cancel_mono]
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc, hiff]
    exact SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩
  · intro hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp (hf T hx)
    obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp ((hiff a).mp hx)
    exact SubgroupFunctor.mem_range.mpr ⟨b, (Category.assoc _ _ _).symm⟩

/-- Comparison of the rational indices, even for disconnected stabilizers. -/
theorem index_eq (h : L.point p = q) :
    componentIndex (neutralPoints R.i) ((rationalTwist α).centralizer q) =
      componentIndex (neutralPoints S.i) ((rationalTwist β).centralizer p) := by
  obtain ⟨_, _, ⟨e⟩⟩ := schemeCentralizer G α q R.Z R.i R.represents
  obtain ⟨_, _, ⟨f⟩⟩ := schemeCentralizer M β p S.Z S.i S.represents
  let g := R.represents.isoOfIsRepresentedBy (L.represents R S h)
  unfold componentIndex
  rw [Nat.card_congr e, Nat.card_congr f]
  exact Nat.card_congr (rationalComponentEquiv g).toEquiv

include R S in
theorem centralizer_map (h : L.point p = q) :
    ((rationalTwist β).centralizer p).map (rationalPoints.map L.i) =
      (rationalTwist α).centralizer q := by
  have he := (schemeCentralizer G α q S.Z (S.i ≫ L.i) (L.represents R S h)).1
  have hf := (schemeCentralizer M β p S.Z S.i S.represents).1
  have hc : rationalPoints.map (S.i ≫ L.i) =
      (rationalPoints.map L.i).comp (rationalPoints.map S.i) := by
    apply MonoidHom.ext
    intro x
    exact (Category.assoc x S.i.hom.hom L.i.hom.hom).symm
  rw [← hf, ← he, hc, MonoidHom.range_comp]

end LeviEmbedding
end Langlands.Endoscopy.GeometricTransfer
