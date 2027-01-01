import Langlands.Ngo.Counting.LatticeActionProof
import Langlands.GroupScheme.SemidirectProduct

/-! # Simultaneous lattice reduction of a local action and the gluing homomorphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type u} [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "pt" => Over.mk (𝟙 S)

/-- Represented fppf quotients of the local group and local space by the
same discrete subgroup. -/
structure LatticeReduction (G Q : CommGroupScheme (Spec (CommRingCat.of K)))
    (X Y : Over (Spec (CommRingCat.of K))) where
  lattice : DiscreteSubgroup K G
  project : G.toGrp ⟶ Q.toGrp
  groupQuotient : IsGroupQuotient lattice project
  action : SchemeAction G.toGrp X
  reduce : X ⟶ Y
  orbitQuotient : IsOrbitQuotient lattice action reduce

namespace LatticeReduction

open private descend local_ext quotient_surj quotient_ext orbit_cover factor invariant
  from Langlands.Ngo.Counting.LatticeActionProof

variable {G Q : CommGroupScheme (Spec (CommRingCat.of K))}
  {X Y : Over (Spec (CommRingCat.of K))} (D : LatticeReduction G Q X Y)

/-- Descent of the local action through the two coequalizers. -/
@[instance_reducible]
def residualAction : SchemeAction Q.toGrp Y :=
  (descend D.groupQuotient D.orbitQuotient).choose

theorem reduce_act {T : Over S} (g : T ⟶ G.X) (x : T ⟶ X) :
    D.action.act g x ≫ D.reduce = D.residualAction.act (g ≫ D.project.hom.hom) (x ≫ D.reduce) :=
  (descend D.groupQuotient D.orbitQuotient).choose_spec.1 T g x

section Descent

variable {E : GroupScheme (Spec (CommRingCat.of K))} (f : G.toGrp ⟶ E)
  (hf : D.lattice.incl.hom.hom ≫ f.hom.hom = 1)

include hf in
private theorem factor_glue : ∃! m : Q.X ⟶ E.X, D.project.hom.hom ≫ m = f.hom.hom := by
  apply factor (quotient_surj D.groupQuotient)
  intro U x y h
  apply local_ext (orbit_cover D.groupQuotient h)
  rintro V i ⟨d, hd⟩
  rw [SchemeAction.restrict_act] at hd
  change i ≫ x = (d ≫ D.lattice.incl.hom.hom) * (i ≫ y) at hd
  rw [← Category.assoc, hd, MonObj.mul_comp, Category.assoc, hf, MonObj.comp_one,
    one_mul, Category.assoc]

private theorem monoid_factor (m : Q.X ⟶ E.X) (h : D.project.hom.hom ≫ m = f.hom.hom) :
    IsMonHom m := by
  apply Semidirect.isMonHom_of_mul_comp
  intro T x y
  apply quotient_ext D.groupQuotient x
  intro V i z hz
  simp only [← Category.assoc, MonObj.comp_mul, hz]
  apply quotient_ext D.groupQuotient (i ≫ y)
  intro U j w hw
  simp only [← Category.assoc, MonObj.comp_mul]
  rw [← Category.assoc] at hw
  rw [hw, ← MonObj.mul_comp, Category.assoc, h, MonObj.mul_comp]
  simp only [Category.assoc, h]

/-- The gluing homomorphism on the quotient, assuming triviality on the lattice. -/
def glue : Q.toGrp ⟶ E :=
  let m := (D.factor_glue f hf).choose
  letI : IsMonHom m := D.monoid_factor f m (D.factor_glue f hf).choose_spec.1
  Grp.homMk m

theorem project_glue : D.project.hom.hom ≫ (D.glue f hf).hom.hom = f.hom.hom :=
  (D.factor_glue f hf).choose_spec.1

end Descent

section Points

variable [IsAlgClosed K]

private theorem split_sieve {R : Sieve pt} (hR : R ∈ fppfTopology S pt) :
    R (𝟙 pt) := by
  obtain ⟨t⟩ : Nonempty S := inferInstance
  obtain ⟨Z, g, hg, -, hlfp, z, -⟩ := Scheme.exists_flat_mem_of_mem_fppfTopology_over hR t
  have : JacobsonSpace (pt).left := inferInstanceAs (JacobsonSpace S)
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace g.left
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨z, trivial⟩
    isClosed_univ.isLocallyClosed
  change IsClosed {x} at hx
  let s : pt ⟶ Z := Over.homMk (pointOfClosedPoint g.left x hx) (by
    rw [← Over.w g, pointOfClosedPoint_comp_assoc])
  have hs : s ≫ g = 𝟙 pt := Over.OverMorphism.ext (pointOfClosedPoint_comp g.left x hx)
  exact hs ▸ R.downward_closed hg s

private theorem surj {H : GroupScheme (Spec (CommRingCat.of K))}
    {U V : Over (Spec (CommRingCat.of K))} {a : SchemeAction H U} {π : U ⟶ V}
    (hπ : IsFppfActionQuotient a ((schemeSheaf S).map π)) :
    Function.Surjective (fun x : pt ⟶ U => x ≫ π) := by
  intro y
  obtain ⟨⟨x⟩, hx⟩ := split_sieve ((quotient_surj hπ).imageSieve_mem ⟨y⟩)
  exact ⟨x, (congrArg ULift.down hx).trans (Category.id_comp y)⟩

theorem project_surjective :
    Function.Surjective (fun g : pt ⟶ G.X => g ≫ D.project.hom.hom) :=
  surj D.groupQuotient

theorem reduce_surjective :
    Function.Surjective (fun x : pt ⟶ X => x ≫ D.reduce) :=
  surj D.orbitQuotient

theorem kernel_iff (g : pt ⟶ G.X) :
    g ≫ D.project.hom.hom = 1 ↔ ∃ d : pt ⟶ D.lattice.D.X, d ≫ D.lattice.incl.hom.hom = g := by
  constructor
  · intro hg
    have h : g ≫ D.project.hom.hom = (1 : pt ⟶ G.X) ≫ D.project.hom.hom := by
      rw [hg, MonObj.one_comp]
    obtain ⟨d, hd⟩ := split_sieve (orbit_cover D.groupQuotient h)
    rw [Category.id_comp, Category.id_comp, SchemeAction.restrict_act] at hd
    change g = (d ≫ D.lattice.incl.hom.hom) * 1 at hd
    exact ⟨d, by simpa only [mul_one] using hd.symm⟩
  · rintro ⟨d, rfl⟩
    have h := invariant D.groupQuotient d (1 : pt ⟶ G.X)
    rw [SchemeAction.restrict_act] at h
    change ((d ≫ D.lattice.incl.hom.hom) * 1) ≫ D.project.hom.hom = _ at h
    simpa only [mul_one, MonObj.one_comp] using h

theorem reduce_eq (x y : pt ⟶ X) : x ≫ D.reduce = y ≫ D.reduce ↔
    ∃ d : pt ⟶ D.lattice.D.X, D.action.act (d ≫ D.lattice.incl.hom.hom) x = y := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := split_sieve (orbit_cover D.orbitQuotient h.symm)
    exact ⟨d, by simpa only [Category.id_comp, SchemeAction.restrict_act] using hd.symm⟩
  · rintro ⟨d, rfl⟩
    simpa only [SchemeAction.restrict_act] using (invariant D.orbitQuotient d x).symm

end Points

end LatticeReduction
end Langlands.Ngo.Hitchin.DiscProduct
