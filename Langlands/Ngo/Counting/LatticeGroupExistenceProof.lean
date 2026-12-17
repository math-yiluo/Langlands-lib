import Langlands.Ngo.Counting.LatticeGroupExistence.Model
import Langlands.Ngo.Counting.LatticeGroupExistence.Origins
import Langlands.Ngo.Counting.LatticeGroupExistence.Lang
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.AlgebraicGeometry.PointTopology.FiniteFieldProof

/-! # The quotient of a commutative group scheme by a component lattice -/

open CategoryTheory AlgebraicGeometry Function
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory
open Langlands.AlgebraicGeometry.PointTopology LatticeQuotient

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [Finite k] {G : CommGroupScheme (Spec (.of k))}
    [LocallyOfFiniteType G.X.hom]

namespace LatticeQuotient

lemma neutralLangPower [QuasiCompact (finiteTypeIdentityComponent G.toGrp).X.hom]
    (n : ℕ) (hn : 0 < n) (x : geometricPoints k G) (hx : componentProjection k G x = 1) :
    ∃ h, componentProjection k G h = 1 ∧
      h / (geometricFrobeniusOnPoints k G.toGrp : _ → _)^[n] h = x := by
  let i := finiteTypeIdentityComponentι G.toGrp
  have hm : Mono i.hom.hom := Over.mono_of_mono_left _
  let N : CommGroupScheme (Spec (.of k)) :=
    { finiteTypeIdentityComponent G.toGrp with comm := isCommMonObj_of_mono i }
  let j := neutralInclusion k G
  have hk (a : geometricPoints k G) : componentProjection k G a = 1 ↔ ∃ y, j y = a :=
    QuotientGroup.eq_one_iff a
  obtain ⟨a, rfl⟩ := (hk x).mp hx
  have : LocallyOfFiniteType N.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (finiteTypeIdentityComponent G.toGrp).X.hom)
  have : QuasiCompact N.X.hom := ‹QuasiCompact (finiteTypeIdentityComponent G.toGrp).X.hom›
  have : GeometricallyConnected N.X.hom :=
    inferInstanceAs (GeometricallyConnected (finiteTypeIdentityComponent G.toGrp).X.hom)
  obtain ⟨y, hy⟩ := langPower N n hn a
  have hsc : Semiconj j (fun z : Test k ⟶ N.X => frobTest k ≫ z)
      (geometricFrobeniusOnPoints k G.toGrp) := fun z => Category.assoc (frobTest k) z i.hom.hom
  refine ⟨j y, (hk _).mpr ⟨_,rfl⟩, ?_⟩
  rw [← hsc.iterate_right n y, ← map_div]
  exact congrArg j hy

lemma represent (L : DiscreteSubgroup k G)
    [QuasiCompact (finiteTypeIdentityComponent G.toGrp).X.hom]
    (D : Origins (geometricFrobeniusOnPoints k G.toGrp) L.points (neutralInclusion k G)) :
    ∃ (Q : CommGroupScheme (Spec (.of k))) (π : G.toGrp ⟶ Q.toGrp),
      LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧ IsGroupQuotient L π := by
  obtain ⟨P⟩ := existsRealization k D.F D.per
  obtain ⟨C⟩ := existsRealization k D.H D.perB
  have := P.et
  have := C.et
  have := D.fin
  have := C.qc
  obtain ⟨u, hu⟩ := P.realize (X := G.X) D.u D.shift
  obtain ⟨v, hv⟩ := P.realize (X := C.obj) (fun p => C.pt (D.v p)) (by
    intro p
    rw [D.shiftB p, C.shift])
  let N := finiteTypeIdentityComponent G.toGrp
  let i := finiteTypeIdentityComponentι G.toGrp
  apply ofOrigins L i u v
  · let e := P.pt.prodCongr (Equiv.refl (Test k ⟶ N.X))
    apply (e.bijective.of_comp_iff _).mp
    have he : (fun z : D.P × (Test k ⟶ N.X) => (P.pt z.1 ≫ u) * (z.2 ≫ i.hom.hom)) =
        (fun z => D.u z.1 * neutralInclusion k G z.2) := by
      funext z
      rw [hu]; rfl
    exact (congrArg Bijective he).mpr D.decomp
  · intro z
    obtain ⟨a,rfl⟩ := C.pt.surjective z
    obtain ⟨p,rfl⟩ := D.surj a
    exact ⟨P.pt p,hv p⟩
  · intro d x
    obtain ⟨p,rfl⟩ := P.pt.surjective x
    obtain ⟨p', he, hv'⟩ := D.act (d ≫ L.incl.hom.hom) ⟨d,rfl⟩ p
    exact ⟨P.pt p', by rw [hu,hu]; exact he, by rw [hv,hv,hv']⟩
  · intro x y h
    obtain ⟨p,rfl⟩ := P.pt.surjective x
    obtain ⟨p',rfl⟩ := P.pt.surjective y
    rw [hv,hv] at h
    obtain ⟨_,⟨d,rfl⟩,hd⟩ := D.trans p p' (C.pt.injective h)
    exact ⟨d,by rw [hu,hu]; exact hd⟩

end LatticeQuotient

/-- A component lattice admits a finite type commutative group quotient. -/
theorem latticeGroupExistence : LatticeGroupExistenceStatement.{u} := by
  intro k _ _ G _ L hl
  obtain ⟨hqc, -, ht, -⟩ := neutralPoint k G
  obtain ⟨hc, -, _, ρ, -, hρ, -⟩ := pointComponents k G
  have hi : Injective (neutralInclusion k G) := by
    let i := finiteTypeIdentityComponentι G.toGrp
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    exact fun _ _ h => (cancel_mono i.hom.hom).mp h
  have hp (x : geometricPoints k G) : x ∈ periodicPts (geometricFrobeniusOnPoints k G.toGrp) := by
    obtain ⟨n,hn,he⟩ := ((finiteFieldPoint k G.X).2.1 x).2
    exact mk_mem_periodicPts hn (show IsPeriodicPt (geometricFrobeniusOnPoints k G.toGrp) n x from he)
  obtain ⟨D⟩ := existsOrigins _ _ _ _ hl ht hi (fun a => QuotientGroup.eq_one_iff a) hc hp
    (ρ (Frob k)) (hρ (Frob k)) neutralLangPower
  exact represent L D

end Langlands.Ngo.Counting
